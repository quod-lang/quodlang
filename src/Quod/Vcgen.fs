/// Verification of Quod 0.1 functions by symbolic execution over the typed representation.
///
/// Each function is walked with a *state*: the facts known on the current path (assumptions) and
/// the current SMT term of every variable (each assignment makes a new version, x@1, x@2...).
/// Every place that can go wrong raises an *obligation*, checked on its own by asking Z3 whether
/// the assumptions together with the negated obligation are satisfiable: unsat means proved; sat
/// gives a model, turned into a counterexample on the parameters. A checked obligation is then
/// assumed, so that one failure does not cascade into others.
module Quod.Vcgen

open System
open System.Collections.Generic
open Quod.Syntax
open Quod.Typed
open Quod.Smt
open Quod.Diagnostics

// --- sorts and names ------------------------------------------------------------------

/// nat and int share the SMT sort Int: a nat is an Int with a `>= 0` fact.
let rec private tySig (t: Ty) =
    match t with
    | TyInt | TyNat | TyError -> "i"
    | TyBool -> "b"
    | TyChar -> "c"
    | TyI32 -> "w"
    | TyI64 -> "W"
    | TyData d -> "D" + d.DataName + "E"
    | TySeq e -> "S" + tySig e + "E"
    | TyMap(k, v) -> "M" + tySig k + tySig v + "E"
    | TySet e -> "Z" + tySig e + "E"
    | TyTuple ts -> "T" + (ts |> List.map tySig |> String.concat "") + "E"

let private tupleName (ts: Ty list) = "Tup_" + (ts |> List.map tySig |> String.concat "")

let rec sortOf (t: Ty) =
    match t with
    | TyInt | TyNat | TyChar | TyI32 | TyI64 | TyError -> "Int"
    | TyBool -> "Bool"
    | TySeq e -> "Seq_" + tySig e
    | TyMap _ | TySet _ -> "Col_" + tySig t
    | TyTuple ts -> tupleName ts
    | TyData d -> "D_" + d.DataName

/// A case of a data type, for the solver: its constructor, its test and its fields.
let private consName (d: DataDecl) (k: int) = "mk_D_" + d.DataName + "_" + d.DataCases.[k].CaseName
let private selName (d: DataDecl) (k: int) (i: int) = "D_" + d.DataName + "_" + d.DataCases.[k].CaseName + "_" + string i
let private isCase (d: DataDecl) (k: int) (term: string) = "((_ is " + consName d k + ") " + term + ")"

let private fnSym (name: string) = "f_" + name

/// Sequences are axiomatized, as Dafny does: uninterpreted functions, one set per element sort
/// (q.len.i, q.nth.i, q.cat.TiiE...), described by triggered axioms. Z3's sequence theory is not
/// used. It does not carry a quantified fact about r over to r[..n] + [x] (it never creates the
/// term r[i] that would trigger the fact), and even bridged to the axioms it made proofs
/// unstable: each small change of the encoding fixed one program and broke another. The sort is
/// uninterpreted too: Z3's Seq, even as a mere carrier, woke its theory, which answered "incomplete
/// (theory seq)" and took most of the time. An "unsat" without that theory holds with it, since
/// real sequences are a model of an uninterpreted sort. Models are read through q.len and q.nth.
let private seqOp (op: string) (seqTy: Ty) =
    match seqTy with
    | TySeq e -> "q." + op + "." + tySig e
    | _ -> "q." + op + ".i"

/// The characters of a string made of literals only: `"GET " + "http://a.io/"` is the literal `"GET http://a.io/"`. Without
/// this the solver was given a concatenation of two constants to compare with a third, and it timed out on what is the
/// same string (the request `"GET " + url` of net.get, with a url written in the program).
let rec private literalChars (e: TExpr) : TExpr list option =
    match e.Ty, e.Kind with
    | TySeq TyChar, ESeq xs when xs |> List.forall (fun x -> match x.Kind with EInt _ -> true | _ -> false) -> Some xs
    | TySeq TyChar, EConcat(a, b) ->
        match literalChars a, literalChars b with
        | Some x, Some y -> Some(x @ y)
        | _ -> None
    | _ -> None

/// A string written in the program that is long enough to be a constant of its own. Built as `cat (unit c1)
/// (cat (unit c2) ...)`, each long literal gave the solver as many concatenations to unfold, and a proof that
/// compared two lines of a console (`written(c) + [a, b]`) timed out from 17 characters on. As a constant with its
/// length and its characters, an occurrence of the same literal is the same term.
let private longLiteral (e: TExpr) : (string * bigint list) option =
    match e.Ty, e.Kind with
    | TySeq TyChar, ESeq xs when xs.Length >= 12 && xs |> List.forall (fun x -> match x.Kind with EInt _ -> true | _ -> false) ->
        let chars = xs |> List.map (fun x -> match x.Kind with EInt n -> n | _ -> 0I)
        Some(String.Join(",", chars), chars)
    | _ -> None

/// Declarations and axioms of the wrappers for sequences of `elem`.
let private seqAxioms (elem: Ty) : string list =
    let s = sortOf (TySeq elem)
    let e = sortOf elem
    let f op = seqOp op (TySeq elem)
    let len, nth, cat, ext, unit, eq, empty = f "len", f "nth", f "cat", f "ext", f "unit", f "eq", f "empty"
    let forall (binders: string) (body: string) (pattern: string) =
        "(assert (forall (" + binders + ") (! " + body + " :pattern (" + pattern + "))))"
    [ "(declare-fun " + len + " (" + s + ") Int)"
      "(declare-fun " + nth + " (" + s + " Int) " + e + ")"
      "(declare-fun " + cat + " (" + s + " " + s + ") " + s + ")"
      "(declare-fun " + ext + " (" + s + " Int Int) " + s + ")"
      "(declare-fun " + unit + " (" + e + ") " + s + ")"
      "(declare-fun " + eq + " (" + s + " " + s + ") Bool)"
      // equality, written q.eq in the program's formulas: extensional, so that two sequences
      // with the same length and elements are known to be equal (Dafny's Seq#Equal)
      forall ("(a " + s + ") (b " + s + ")")
          ("(and (= (" + eq + " a b) (= a b)) (= (" + eq + " a b) (and (= (" + len + " a) (" + len + " b)) (forall ((i Int)) (=> (and (<= 0 i) (< i (" + len + " a))) (= (" + nth + " a i) (" + nth + " b i)))))))")
          ("(" + eq + " a b)")
      "(declare-fun " + empty + " () " + s + ")"
      "(assert (= (" + len + " " + empty + ") 0))"
      forall ("(a " + s + ")") ("(and (>= (" + len + " a) 0) (=> (= (" + len + " a) 0) (= a " + empty + ")))") ("(" + len + " a)")
      // concatenation: associative (oriented to the right, so it cannot loop), [] is neutral
      forall ("(a " + s + ") (b " + s + ") (c " + s + ")") ("(= (" + cat + " (" + cat + " a b) c) (" + cat + " a (" + cat + " b c)))") ("(" + cat + " (" + cat + " a b) c)")
      forall ("(a " + s + ") (b " + s + ")") ("(and (=> (= (" + len + " b) 0) (= (" + cat + " a b) a)) (=> (= (" + len + " a) 0) (= (" + cat + " a b) b)))") ("(" + cat + " a b)")      // lengths and elements of the results, in terms of the operands
      forall ("(a " + s + ") (b " + s + ")") ("(= (" + len + " (" + cat + " a b)) (+ (" + len + " a) (" + len + " b)))") ("(" + len + " (" + cat + " a b))")
      forall ("(a " + s + ") (b " + s + ") (i Int)")
          ("(=> (and (<= 0 i) (< i (+ (" + len + " a) (" + len + " b)))) (= (" + nth + " (" + cat + " a b) i) (ite (< i (" + len + " a)) (" + nth + " a i) (" + nth + " b (- i (" + len + " a))))))")
          ("(" + nth + " (" + cat + " a b) i)")
      forall ("(a " + s + ") (lo Int) (n Int)") ("(=> (and (<= 0 lo) (<= 0 n) (<= (+ lo n) (" + len + " a))) (= (" + len + " (" + ext + " a lo n)) n))") ("(" + len + " (" + ext + " a lo n))")
      forall ("(a " + s + ") (lo Int) (n Int) (i Int)")
          ("(=> (and (<= 0 lo) (<= 0 i) (< i n) (<= (+ lo n) (" + len + " a))) (= (" + nth + " (" + ext + " a lo n) i) (" + nth + " a (+ lo i))))")
          ("(" + nth + " (" + ext + " a lo n) i)")
      forall ("(x " + e + ")") ("(and (= (" + len + " (" + unit + " x)) 1) (= (" + nth + " (" + unit + " x) 0) x))") ("(" + unit + " x)")
      // slices of a concatenation, and the whole slice, as terms: decode(r + [p]) unfolds into
      // decode((r + [p])[..len(r)]), which these make decode(r) without an assert
      forall ("(a " + s + ") (b " + s + ") (lo Int) (n Int)")
          ("(and (=> (and (<= 0 lo) (<= 0 n) (<= (+ lo n) (" + len + " a))) (= (" + ext + " (" + cat + " a b) lo n) (" + ext + " a lo n))) "
           + "(=> (and (<= (" + len + " a) lo) (<= 0 n) (<= (+ lo n) (+ (" + len + " a) (" + len + " b)))) (= (" + ext + " (" + cat + " a b) lo n) (" + ext + " b (- lo (" + len + " a)) n))))")
          ("(" + ext + " (" + cat + " a b) lo n)")
      forall ("(a " + s + ") (lo Int) (n Int)") ("(=> (and (= lo 0) (= n (" + len + " a))) (= (" + ext + " a lo n) a))") ("(" + ext + " a lo n)")
      // a slice one element longer than another slice already present: xs[..k + 1] is
      // xs[..k] + [xs[k]], the step of every loop that walks a prefix. Triggered only by two
      // existing slices, so it creates no new slice and cannot loop.
      forall ("(a " + s + ") (lo Int) (m Int) (n Int)")
          ("(=> (and (<= 0 lo) (<= 0 m) (= n (+ m 1)) (<= (+ lo n) (" + len + " a))) (= (" + ext + " a lo n) (" + cat + " (" + ext + " a lo m) (" + unit + " (" + nth + " a (+ lo m))))))")
          ("(" + ext + " a lo m) (" + ext + " a lo n)") ]

/// Maps and sets are axiomatized like sequences: one uninterpreted sort per type, functions
/// (m.has.t, m.get.t, m.put.t...) and triggered axioms, never Z3's arrays. A map has a domain (`has`),
/// a value for each key of it (`get`), and a size, which makes it finite.
let private colOp (op: string) (t: Ty) =
    match t with
    | TyMap _ -> "m." + op + "." + tySig t
    | _ -> "s." + op + "." + tySig t

let private forallPat (binders: string) (body: string) (pattern: string) =
    "(assert (forall (" + binders + ") (! " + body + " :pattern (" + pattern + "))))"

/// Declarations and axioms for the sets of `elem`.
let private setAxioms (elem: Ty) : string list =
    let t = TySet elem
    let s, e = sortOf t, sortOf elem
    let f op = colOp op t
    let has, add, remove, size, empty, eq = f "has", f "add", f "remove", f "size", f "empty", f "eq"
    let union, inter, diff, subset = f "union", f "inter", f "diff", f "subset"
    let forall = forallPat
    [ "(declare-fun " + has + " (" + s + " " + e + ") Bool)"
      "(declare-fun " + add + " (" + s + " " + e + ") " + s + ")"
      "(declare-fun " + remove + " (" + s + " " + e + ") " + s + ")"
      "(declare-fun " + size + " (" + s + ") Int)"
      "(declare-fun " + empty + " () " + s + ")"
      "(declare-fun " + eq + " (" + s + " " + s + ") Bool)"
      "(declare-fun " + union + " (" + s + " " + s + ") " + s + ")"
      "(declare-fun " + inter + " (" + s + " " + s + ") " + s + ")"
      "(declare-fun " + diff + " (" + s + " " + s + ") " + s + ")"
      "(declare-fun " + subset + " (" + s + " " + s + ") Bool)"
      forall ("(a " + s + ")") ("(>= (" + size + " a) 0)") ("(" + size + " a)")
      "(assert (= (" + size + " " + empty + ") 0))"
      forall ("(x " + e + ")") ("(not (" + has + " " + empty + " x))") ("(" + has + " " + empty + " x)")
      forall ("(a " + s + ") (x " + e + ")") ("(=> (" + has + " a x) (>= (" + size + " a) 1))") ("(" + has + " a x)")
      // extensional equality, as for sequences
      forall ("(a " + s + ") (b " + s + ")")
          ("(and (= (" + eq + " a b) (= a b)) (= (" + eq + " a b) (forall ((x " + e + ")) (= (" + has + " a x) (" + has + " b x)))))")
          ("(" + eq + " a b)")
      forall ("(a " + s + ") (x " + e + ")")
          ("(and (" + has + " (" + add + " a x) x) (= (" + size + " (" + add + " a x)) (+ (" + size + " a) (ite (" + has + " a x) 0 1))))")
          ("(" + add + " a x)")
      forall ("(a " + s + ") (x " + e + ") (y " + e + ")") ("(= (" + has + " (" + add + " a x) y) (or (= x y) (" + has + " a y)))") ("(" + has + " (" + add + " a x) y)")
      forall ("(a " + s + ") (x " + e + ")")
          ("(and (not (" + has + " (" + remove + " a x) x)) (= (" + size + " (" + remove + " a x)) (- (" + size + " a) (ite (" + has + " a x) 1 0))))")
          ("(" + remove + " a x)")
      forall ("(a " + s + ") (x " + e + ") (y " + e + ")") ("(= (" + has + " (" + remove + " a x) y) (and (not (= x y)) (" + has + " a y)))") ("(" + has + " (" + remove + " a x) y)")
      forall ("(a " + s + ") (b " + s + ") (x " + e + ")") ("(= (" + has + " (" + union + " a b) x) (or (" + has + " a x) (" + has + " b x)))") ("(" + has + " (" + union + " a b) x)")
      forall ("(a " + s + ") (b " + s + ") (x " + e + ")") ("(= (" + has + " (" + inter + " a b) x) (and (" + has + " a x) (" + has + " b x)))") ("(" + has + " (" + inter + " a b) x)")
      forall ("(a " + s + ") (b " + s + ") (x " + e + ")") ("(= (" + has + " (" + diff + " a b) x) (and (" + has + " a x) (not (" + has + " b x))))") ("(" + has + " (" + diff + " a b) x)")
      forall ("(a " + s + ") (b " + s + ")")
          ("(and (<= (" + size + " (" + union + " a b)) (+ (" + size + " a) (" + size + " b))) (>= (" + size + " (" + union + " a b)) (" + size + " a)) (>= (" + size + " (" + union + " a b)) (" + size + " b)))")
          ("(" + size + " (" + union + " a b))")
      forall ("(a " + s + ") (b " + s + ")") ("(and (<= (" + size + " (" + inter + " a b)) (" + size + " a)) (<= (" + size + " (" + inter + " a b)) (" + size + " b)))") ("(" + size + " (" + inter + " a b))")
      // the exact sizes: a union and an intersection hold the elements of both, once each in all
      forall ("(a " + s + ") (b " + s + ")")
          ("(= (+ (" + size + " (" + union + " a b)) (" + size + " (" + inter + " a b))) (+ (" + size + " a) (" + size + " b)))")
          ("(" + size + " (" + union + " a b))")
      forall ("(a " + s + ") (b " + s + ")")
          ("(= (" + size + " (" + diff + " a b)) (- (" + size + " a) (" + size + " (" + inter + " a b))))")
          ("(" + size + " (" + diff + " a b))")
      forall ("(a " + s + ") (b " + s + ")")
          ("(and (<= (" + size + " (" + diff + " a b)) (" + size + " a)) (>= (" + size + " (" + diff + " a b)) (- (" + size + " a) (" + size + " b))))")
          ("(" + size + " (" + diff + " a b))")
      forall ("(a " + s + ") (b " + s + ")")
          ("(and (= (" + subset + " a b) (forall ((x " + e + ")) (=> (" + has + " a x) (" + has + " b x)))) (=> (" + subset + " a b) (<= (" + size + " a) (" + size + " b))))")
          ("(" + subset + " a b)") ]

/// The ascending sequence of a set: as long as the set, with its elements and no other, each once. For
/// numbers and chars it is strictly increasing; for strings and booleans the solver is not told the
/// order (a program cannot compare them), so a contract cannot rely on it.
let private sortedAxioms (elem: Ty) : string list =
    let t = TySet elem
    let st = TySeq elem
    let s, e, q = sortOf t, sortOf elem, sortOf st
    let sorted, idx = colOp "sorted" t, colOp "sidx" t
    let has, size = colOp "has" t, colOp "size" t
    let len, nth = seqOp "len" st, seqOp "nth" st
    let forall = forallPat
    let ordered = (match elem with TyInt | TyNat | TyI32 | TyI64 | TyChar -> true | _ -> false)
    [ "(declare-fun " + sorted + " (" + s + ") " + q + ")"
      "(declare-fun " + idx + " (" + s + " " + e + ") Int)"
      forall ("(a " + s + ")") ("(= (" + len + " (" + sorted + " a)) (" + size + " a))") ("(" + sorted + " a)")
      forall ("(a " + s + ") (i Int)")
          ("(=> (and (<= 0 i) (< i (" + size + " a))) (" + has + " a (" + nth + " (" + sorted + " a) i)))")
          ("(" + nth + " (" + sorted + " a) i)")
      forall ("(a " + s + ") (x " + e + ")")
          ("(=> (" + has + " a x) (and (<= 0 (" + idx + " a x)) (< (" + idx + " a x) (" + size + " a)) (= (" + nth + " (" + sorted + " a) (" + idx + " a x)) x)))")
          ("(" + has + " a x)") ]
    @ (if ordered then
         [ forall ("(a " + s + ") (i Int) (j Int)")
               ("(=> (and (<= 0 i) (< i j) (< j (" + size + " a))) (< (" + nth + " (" + sorted + " a) i) (" + nth + " (" + sorted + " a) j)))")
               ("(" + nth + " (" + sorted + " a) i) (" + nth + " (" + sorted + " a) j)") ]
       else [])

/// Declarations and axioms for the maps from `key` to `value`, and `keys`, their set of keys.
let private mapAxioms (key: Ty) (value: Ty) : string list =
    let t = TyMap(key, value)
    let m, k, v = sortOf t, sortOf key, sortOf value
    let ks = sortOf (TySet key)
    let f op = colOp op t
    let has, get, put, remove, size, empty, eq, keys = f "has", f "get", f "put", f "remove", f "size", f "empty", f "eq", f "keys"
    let setHas, setSize = colOp "has" (TySet key), colOp "size" (TySet key)
    let forall = forallPat
    [ "(declare-fun " + has + " (" + m + " " + k + ") Bool)"
      "(declare-fun " + get + " (" + m + " " + k + ") " + v + ")"
      "(declare-fun " + put + " (" + m + " " + k + " " + v + ") " + m + ")"
      "(declare-fun " + remove + " (" + m + " " + k + ") " + m + ")"
      "(declare-fun " + size + " (" + m + ") Int)"
      "(declare-fun " + empty + " () " + m + ")"
      "(declare-fun " + eq + " (" + m + " " + m + ") Bool)"
      "(declare-fun " + keys + " (" + m + ") " + ks + ")"
      forall ("(a " + m + ")") ("(>= (" + size + " a) 0)") ("(" + size + " a)")
      "(assert (= (" + size + " " + empty + ") 0))"
      forall ("(x " + k + ")") ("(not (" + has + " " + empty + " x))") ("(" + has + " " + empty + " x)")
      forall ("(a " + m + ") (x " + k + ")") ("(=> (" + has + " a x) (>= (" + size + " a) 1))") ("(" + has + " a x)")
      // extensional equality: the same keys and the same value for each
      forall ("(a " + m + ") (b " + m + ")")
          ("(and (= (" + eq + " a b) (= a b)) (= (" + eq + " a b) (forall ((x " + k + ")) (and (= (" + has + " a x) (" + has + " b x)) (=> (" + has + " a x) (= (" + get + " a x) (" + get + " b x)))))))")
          ("(" + eq + " a b)")
      forall ("(a " + m + ") (x " + k + ") (y " + v + ")")
          ("(and (" + has + " (" + put + " a x y) x) (= (" + get + " (" + put + " a x y) x) y) (= (" + size + " (" + put + " a x y)) (+ (" + size + " a) (ite (" + has + " a x) 0 1))))")
          ("(" + put + " a x y)")
      forall ("(a " + m + ") (x " + k + ") (y " + v + ") (j " + k + ")")
          ("(=> (not (= j x)) (= (" + has + " (" + put + " a x y) j) (" + has + " a j)))")
          ("(" + has + " (" + put + " a x y) j)")
      forall ("(a " + m + ") (x " + k + ") (y " + v + ") (j " + k + ")")
          ("(=> (not (= j x)) (= (" + get + " (" + put + " a x y) j) (" + get + " a j)))")
          ("(" + get + " (" + put + " a x y) j)")
      forall ("(a " + m + ") (x " + k + ")")
          ("(and (not (" + has + " (" + remove + " a x) x)) (= (" + size + " (" + remove + " a x)) (- (" + size + " a) (ite (" + has + " a x) 1 0))))")
          ("(" + remove + " a x)")
      forall ("(a " + m + ") (x " + k + ") (j " + k + ")")
          ("(=> (not (= j x)) (= (" + has + " (" + remove + " a x) j) (" + has + " a j)))")
          ("(" + has + " (" + remove + " a x) j)")
      forall ("(a " + m + ") (x " + k + ") (j " + k + ")")
          ("(=> (not (= j x)) (= (" + get + " (" + remove + " a x) j) (" + get + " a j)))")
          ("(" + get + " (" + remove + " a x) j)")
      forall ("(a " + m + ") (x " + k + ")") ("(= (" + setHas + " (" + keys + " a) x) (" + has + " a x))") ("(" + setHas + " (" + keys + " a) x)")
      forall ("(a " + m + ")") ("(= (" + setSize + " (" + keys + " a)) (" + size + " a))") ("(" + setSize + " (" + keys + " a))") ]

let private app (f: string) (args: string list) =
    if args.IsEmpty then f else "(" + f + " " + String.Join(" ", args) + ")"

let private conj (terms: string list) =
    match terms with
    | [] -> "true"
    | [ t ] -> t
    | ts -> "(and " + String.Join(" ", ts) + ")"

let private implies (guards: string list) (goal: string) =
    if guards.IsEmpty then goal else "(=> " + conj (List.rev guards) + " " + goal + ")"

let private intLit (v: bigint) = if v.Sign < 0 then "(- " + (-v).ToString() + ")" else v.ToString()

/// A char is a Unicode scalar value: 0 to 10FFFF, without the surrogates.
let private scalarFact (term: string) =
    "(and (<= 0 " + term + ") (<= " + term + " 1114111) (not (and (<= 55296 " + term + ") (<= " + term + " 57343))))"

/// A bounded integer between its bounds.
let private boundFact (t: Ty) (term: string) =
    let lo, hi = (boundsOf t).Value
    "(and (<= " + intLit lo + " " + term + ") (<= " + term + " " + intLit hi + "))"

/// The data types that a type holds, itself included, at any depth.
let rec private dataIn (seen: Map<string, DataDecl>) (t: Ty) : Map<string, DataDecl> =
    match t with
    | TySeq e | TySet e -> dataIn seen e
    | TyMap(k, v) -> dataIn (dataIn seen k) v
    | TyTuple ts -> List.fold dataIn seen ts
    | TyData d when not (seen.ContainsKey d.DataName) ->
        d.DataCases |> List.collect (fun c -> List.map snd c.Fields) |> List.fold dataIn (seen.Add(d.DataName, d))
    | _ -> seen

/// Does a value of type t carry facts of its own, without those of the data types it holds?
let rec private bearsFacts (t: Ty) =
    match t with
    | TyNat | TyChar | TyI32 | TyI64 -> true
    | TySeq e | TySet e -> bearsFacts e
    | TyMap(k, v) -> bearsFacts k || bearsFacts v
    | TyTuple ts -> List.exists bearsFacts ts
    | _ -> false

let private dataBearsFacts (d: DataDecl) =
    dataIn Map.empty (TyData d) |> Map.exists (fun _ e -> e.DataCases |> List.exists (fun c -> c.Fields |> List.exists (snd >> bearsFacts)))

/// Is a data type large, written out with the types it holds (more than 100 fields)? Its facts are then a predicate
/// that the solver opens when it needs it. Those of a small type are a macro: the same formulas as written out.
let private isLarge (d: DataDecl) =
    let rec room (seen: Set<string>) (left: int) (t: Ty) =
        if left = 0 then 0 else
        match t with
        | TySeq e | TySet e -> room seen left e
        | TyMap(k, v) -> room seen (room seen left k) v
        | TyTuple ts -> List.fold (room seen) left ts
        | TyData d when not (seen.Contains d.DataName) ->
            let fields = d.DataCases |> List.collect (fun c -> List.map snd c.Fields)
            List.fold (room (seen.Add d.DataName)) (max 0 (left - fields.Length)) fields
        | _ -> left
    room Set.empty 100 (TyData d) = 0

/// The name of the facts of a data type, for the solver (see invariantDefs).
let private invariantName (d: DataDecl) = "inv." + sortOf (TyData d)

/// Facts that a value of type t carries: a nat is >= 0, and so are the elements of a seq<nat>. Those of a data type
/// are named, not written out: a parameter that holds a whole program took 700 KB each time.
let rec private typeFacts (fresh: unit -> string) (t: Ty) (term: string) : string list = typeFactsWithin Set.empty fresh t term

/// The same, for a value inside the data types `seen`: a type that holds itself is unfolded once (the facts of a
/// value further down come back when a `match` reaches it, as those of a field).
and private typeFactsWithin (seen: Set<string>) (fresh: unit -> string) (t: Ty) (term: string) : string list =
    let typeFacts = typeFactsWithin seen
    match t with
    | TyNat -> [ "(>= " + term + " 0)" ]
    | TyChar -> [ scalarFact term ]
    | TyI32 | TyI64 -> [ boundFact t term ]
    | TySeq e ->
        let q = fresh ()
        match typeFacts fresh e ("(" + seqOp "nth" t + " " + term + " " + q + ")") with
        | [] -> []
        | fs -> [ "(forall ((" + q + " Int)) (=> (and (<= 0 " + q + ") (< " + q + " (" + seqOp "len" t + " " + term + "))) " + conj fs + "))" ]
    | TySet e ->
        let q = fresh ()
        match typeFacts fresh e q with
        | [] -> []
        | fs -> [ "(forall ((" + q + " " + sortOf e + ")) (=> (" + colOp "has" t + " " + term + " " + q + ") " + conj fs + "))" ]
    | TyMap(k, v) ->
        let q = fresh ()
        match typeFacts fresh k q @ typeFacts fresh v ("(" + colOp "get" t + " " + term + " " + q + ")") with
        | [] -> []
        | fs -> [ "(forall ((" + q + " " + sortOf k + ")) (=> (" + colOp "has" t + " " + term + " " + q + ") " + conj fs + "))" ]
    | TyTuple ts ->
        ts |> List.mapi (fun k ct -> typeFacts fresh ct ("(" + tupleName ts + "_" + string k + " " + term + ")")) |> List.concat
    | TyData d when isLarge d -> if dataBearsFacts d then [ "(" + invariantName d + " " + term + ")" ] else []
    | TyData d when seen.Contains d.DataName -> []
    | TyData d when seen |> Set.exists (dataIn Map.empty t).ContainsKey |> not ->
        if dataBearsFacts d then [ "(" + invariantName d + " " + term + ")" ] else []
    | TyData d -> dataFacts seen fresh d term
    | _ -> []

/// The facts of a data type written out, from its fields.
and private dataFacts (seen: Set<string>) (fresh: unit -> string) (d: DataDecl) (term: string) : string list =
        d.DataCases
        |> List.indexed
        |> List.collect (fun (k, c) ->
            match c.Fields |> List.mapi (fun i (_, ft) -> typeFactsWithin (seen.Add d.DataName) fresh ft ("(" + selName d k i + " " + term + ")")) |> List.concat with
            | [] -> []
            | fs -> [ "(=> " + isCase d k term + " " + conj fs + ")" ])

/// The facts of each data type, under its name: the predicates of the large types, the macros of the small ones, each
/// after those of the types it holds (two that hold each other are written out in each other's), then what the
/// predicates mean: of a value that has one, the facts of each field that is read (opened all at once, a type that holds
/// itself has no end, and the solver spent its time there); of a value that is built, those of all its fields.
let private invariantDefs (ds: DataDecl list) : string list =
    let made = HashSet<string>()
    let out = ResizeArray<string>()
    let large = ds |> List.filter (fun d -> isLarge d && dataBearsFacts d)
    let facts (d: DataDecl) =
        let mutable n = 0
        let fresh () = n <- n + 1; "q@" + string n
        conj (dataFacts Set.empty fresh d "x")
    for d in large do out.Add("(declare-fun " + invariantName d + " (" + sortOf (TyData d) + ") Bool)")
    let rec make (d: DataDecl) =
        if made.Add d.DataName then
            for KeyValue(_, e) in dataIn Map.empty (TyData d) do
                if not ((dataIn Map.empty (TyData e)).ContainsKey d.DataName) then make e
            if dataBearsFacts d && not (isLarge d) then
                out.Add("(define-fun " + invariantName d + " ((x " + sortOf (TyData d) + ")) Bool " + facts d + ")")
    List.iter make ds
    for d in large do
        let inv = "(" + invariantName d + " "
        let factsOf (terms: string list) (c: DataCase) =
            let mutable n = 0
            let fresh () = n <- n + 1; "q@" + string n
            List.map2 (fun (_, ft) term -> typeFactsWithin (Set.singleton d.DataName) fresh ft term) c.Fields terms
        for k, c in List.indexed d.DataCases do
            let fields = c.Fields |> List.mapi (fun i _ -> "(" + selName d k i + " x)")
            for field, fs in List.zip fields (factsOf fields c) do
                if not fs.IsEmpty then
                    out.Add("(assert (forall ((x " + sortOf (TyData d) + ")) (! (=> (and " + inv + "x) " + isCase d k "x" + ") " + conj fs + ") :pattern (" + inv + "x) " + field + "))))")
            if c.Fields.IsEmpty then out.Add("(assert " + inv + consName d k + "))")
            else
                let vars = c.Fields |> List.mapi (fun i _ -> "x" + string i)
                let built = inv + "(" + consName d k + " " + String.concat " " vars + "))"
                let sorts = List.map2 (fun v (_, ft) -> "(" + v + " " + sortOf ft + ")") vars c.Fields |> String.concat " "
                out.Add("(assert (forall (" + sorts + ") (! (= " + built + " " + conj (List.concat (factsOf vars c)) + ") :pattern (" + built + "))))")
    List.ofSeq out

// --- recursive types --------------------------------------------------------------------

/// The tuples and data types of a program, in groups that the solver declares at once: a group holds the types
/// that hold each other (a tree, or an expression and a statement), and comes after the groups it holds.
/// A sequence, a set or a map is a sort of its own, declared before: holding one is no link.
let private datatypeGroups (items: Choice<Ty list, DataDecl> list) : Choice<Ty list, DataDecl> list list =
    let key item = match item with Choice1Of2 ts -> tupleName ts | Choice2Of2 d -> sortOf (TyData d)
    let byKey = items |> List.map (fun i -> key i, i) |> Map.ofList
    let rec refs (t: Ty) =
        match t with
        | TyData d -> [ sortOf t ]
        | TyTuple ts -> [ tupleName ts ]
        | _ -> []
    let next item =
        let fields = match item with Choice1Of2 ts -> ts | Choice2Of2 d -> d.DataCases |> List.collect (fun c -> c.Fields |> List.map snd)
        fields |> List.collect refs |> List.filter byKey.ContainsKey |> List.distinct
    // Tarjan: each group comes out after the groups it reaches
    let index = Dictionary<string, int>()
    let low = Dictionary<string, int>()
    let stack = Stack<string>()
    let onStack = HashSet<string>()
    let groups = ResizeArray<Choice<Ty list, DataDecl> list>()
    let mutable counter = 0
    let rec connect (v: string) =
        index.[v] <- counter
        low.[v] <- counter
        counter <- counter + 1
        stack.Push v
        onStack.Add v |> ignore
        for w in next byKey.[v] do
            if not (index.ContainsKey w) then
                connect w
                low.[v] <- min low.[v] low.[w]
            elif onStack.Contains w then
                low.[v] <- min low.[v] index.[w]
        if low.[v] = index.[v] then
            let mutable members = []
            let mutable fin = false
            while not fin do
                let w = stack.Pop()
                onStack.Remove w |> ignore
                members <- byKey.[w] :: members
                fin <- (w = v)
            groups.Add members
    for i in items do
        if not (index.ContainsKey(key i)) then connect (key i)
    List.ofSeq groups

/// The size of a value of a data type, for the solver: at least 1, and larger than each data value it holds (in a
/// field, a tuple of a field, or an element of a sequence of a field). Real sizes (the number of cases in a value)
/// are a model, so the facts are sound; they are what `decreases t` needs, and are triggered by the field that a
/// `match` reaches. Declared for the measured types and those they hold.
let private sizeName (t: Ty) = "size." + sortOf t

let private sizeAxioms (measured: Ty list) : string list =
    let all = Dictionary<string, DataDecl>()
    let rec reach (t: Ty) =
        match t with
        | TyData d when not (all.ContainsKey d.DataName) ->
            all.[d.DataName] <- d
            for c in d.DataCases do
                for _, ft in c.Fields do reach ft
        | TySeq e | TySet e -> reach e
        | TyMap(k, v) -> reach k; reach v
        | TyTuple ts -> List.iter reach ts
        | _ -> ()
    List.iter reach measured
    let mutable q = 0
    let fresh () =
        q <- q + 1
        "z" + string q
    // the data values inside a value of type t, as (their type, term, bound variables, guards)
    let rec inside (t: Ty) (term: string) : (Ty * string * (string * string) list * string list) list =
        match t with
        | TyData d when all.ContainsKey d.DataName -> [ t, term, [], [] ]
        | TyTuple ts -> ts |> List.mapi (fun k ct -> inside ct ("(" + tupleName ts + "_" + string k + " " + term + ")")) |> List.concat
        | TySeq e ->
            let i = fresh ()
            inside e ("(" + seqOp "nth" t + " " + term + " " + i + ")")
            |> List.map (fun (ct, ctm, vars, guards) -> ct, ctm, (i, "Int") :: vars, ("(<= 0 " + i + ")") :: ("(< " + i + " (" + seqOp "len" t + " " + term + "))") :: guards)
        | _ -> []
    [ for KeyValue(_, d) in all -> "(declare-fun " + sizeName (TyData d) + " (" + sortOf (TyData d) + ") Int)"
      for KeyValue(_, d) in all do
          let t = TyData d
          yield "(assert (forall ((v " + sortOf t + ")) (! (>= (" + sizeName t + " v) 1) :pattern ((" + sizeName t + " v)))))"
          for k, c in List.indexed d.DataCases do
              for i, (_, ft) in List.indexed c.Fields do
                  for ct, ctm, vars, guards in inside ft ("(" + selName d k i + " v)") do
                      let binders = ("v", sortOf t) :: vars |> List.map (fun (n, srt) -> "(" + n + " " + srt + ")") |> String.concat " "
                      yield "(assert (forall (" + binders + ") (! (=> " + conj (isCase d k "v" :: guards) + " (> (" + sizeName t + " v) (" + sizeName ct + " " + ctm + "))) :pattern (" + ctm + "))))" ]

// --- measures -----------------------------------------------------------------------------

/// The parts of a measure: one, or those of `decreases a, b`.
let private measureParts (t: Ty, term: string) =
    match t with
    | TyTuple ts -> ts |> List.mapi (fun k _ -> "(" + tupleName ts + "_" + string k + " " + term + ")")
    | _ -> [ term ]

/// The callee's measure is below the caller's, which is >= 0 where it decreases: the parts are compared in order,
/// and when those they have in common are equal, a caller with fewer parts is the larger (as if completed by
/// values above all others: `f(r)` decreases r, and calls `g(r, 0)` which decreases r, n).
let private measureLess (caller: Ty * string) (callee: Ty * string) =
    let c0, c1 = measureParts caller, measureParts callee
    let n = min c0.Length c1.Length
    let equalUpTo k = [ for j in 0 .. k - 1 -> "(= " + c1.[j] + " " + c0.[j] + ")" ]
    let cases =
        [ for k in 0 .. n - 1 -> conj (equalUpTo k @ [ "(<= 0 " + c0.[k] + ")"; "(< " + c1.[k] + " " + c0.[k] + ")" ])
          if c0.Length < c1.Length then yield conj (equalUpTo n) ]
    match cases with
    | [ one ] -> one
    | many -> "(or " + String.Join(" ", many) + ")"

// --- obligations ----------------------------------------------------------------------

type private Obligation = { Goal: string; Label: string; Span: Span }

/// The solver rarely finds the witness of an `exists` by itself (review of 0.1.3: the agent was
/// told only that the proof needs a hint).
let private existsHint =
    ". The property is an 'exists': give the solver its witness. Keep the index in a local "
    + "(e.g. 'let mut w = 0;', set where the value is found), state it in the loop invariant "
    + "('xs[w] == m'), and the ensures follows"

/// Does the goal contain an `exists` that is to be proved, not one under a `not` (which is a `forall` in the other direction,
/// and has no witness to give)? The advice above does not fit the second.
let private hasPositiveExists (goal: string) =
    let needle = "(exists (("
    let rec from (i: int) =
        match goal.IndexOf(needle, i, StringComparison.Ordinal) with
        | -1 -> false
        | k when k >= 5 && goal.Substring(k - 5, 5) = "(not " -> from (k + needle.Length)
        | _ -> true
    from 0

/// What translating an expression produces besides its term: obligations (each already closed
/// under the guards of its position) and facts (valid implications, e.g. callee contracts).
type private Collector() =
    member val Obs = ResizeArray<Obligation>()
    member val Facts = ResizeArray<string>()

type private FnInfo =
    { Fn: TFn
      InitialMeasure: string option
      /// false when the termination of this function was already checked (see verify)
      CheckDecreases: bool }

type private State = { Env: Map<string, string>; Assume: string list; Alive: bool }

let private constRx = Text.RegularExpressions.Regex(@"[A-Za-z_][A-Za-z0-9_]*@[0-9]+")
let private boundRx = Text.RegularExpressions.Regex(@"\(\(([A-Za-z_][A-Za-z0-9_]*@[0-9]+) ")

/// Inside a loop, the facts about constants no longer in use (r@1 = [], i@2 = 0: the versions
/// before the loop of the variables it modifies, and older ones) are useless, and they mislead
/// Z3: removing r@1 = [] turned a timeout of the rle_encode invariant into a proof in 0.1 s. A
/// fact about a dead constant is kept only when it leads, through dead constants, to a local
/// variable still in use (let n = len(r) before the loop keeps r@1 = [] and n == 0); facts
/// about live constants only are all kept. Parameters do not count as links: every invariant
/// mentions them. Dropping facts is always sound.
let private relevantFacts (live: Set<string>) (roots: Set<string>) (facts: string list) : string list =
    let constsOf (fact: string) =
        let bound = boundRx.Matches fact |> Seq.map (fun m -> m.Groups.[1].Value) |> Set.ofSeq
        constRx.Matches fact |> Seq.map (fun m -> m.Value) |> Seq.filter (fun c -> not (bound.Contains c)) |> Set.ofSeq
    let withConsts = facts |> List.map (fun f -> f, constsOf f, constsOf f |> Set.filter (fun c -> not (live.Contains c)))
    let needed = HashSet<string>(roots)
    let kept = HashSet<string>()
    let mutable changed = true
    while changed do
        changed <- false
        for (fact, cs, dead) in withConsts do
            if not (kept.Contains fact) && (dead.IsEmpty || cs |> Set.exists needed.Contains) then
                kept.Add fact |> ignore
                for c in dead do
                    if needed.Add c then changed <- true
                changed <- true
    facts |> List.filter kept.Contains

/// Variables assigned anywhere in a loop body (the ones a loop must forget).
/// A Z3 model value as a concrete Quod value, for the evaluator (None if not understood).
let rec private valueOf (t: Ty) (e: SExpr) : Eval.Value option =
    match t, e with
    | (TyInt | TyNat), Atom n ->
        match bigint.TryParse n with
        | true, v -> Some(Eval.VInt v)
        | _ -> None
    | (TyInt | TyNat), List [ Atom "-"; Atom n ] ->
        match bigint.TryParse n with
        | true, v -> Some(Eval.VInt(-v))
        | _ -> None
    | (TyI32 | TyI64), Atom n ->
        match bigint.TryParse n with
        | true, v -> Some(Eval.VInt v)
        | _ -> None
    | (TyI32 | TyI64), List [ Atom "-"; Atom n ] ->
        match bigint.TryParse n with
        | true, v -> Some(Eval.VInt(-v))
        | _ -> None
    | TyChar, Atom n ->
        match bigint.TryParse n with
        | true, v when Eval.isScalar v -> Some(Eval.VChar(int v))
        | _ -> None
    | TyBool, Atom "true" -> Some(Eval.VBool true)
    | TyBool, Atom "false" -> Some(Eval.VBool false)
    | TyTuple ts, List(Atom _ :: args) when args.Length = ts.Length ->
        let parts = List.map2 valueOf ts args
        if parts |> List.forall Option.isSome then Some(Eval.VTuple(parts |> List.map Option.get)) else None
    | _ -> None

/// z3's reason-unknown answer, `(:reason-unknown "(incomplete quantifiers)")`, as its text:
/// `incomplete quantifiers`.
let reasonText (answer: string) =
    let a, b = answer.IndexOf '"', answer.LastIndexOf '"'
    let text = if a >= 0 && b > a then answer.Substring(a + 1, b - a - 1).Trim() else ""
    let text = if text.StartsWith "(" && text.EndsWith ")" then text.Substring(1, text.Length - 2).Trim() else text
    // z3 says it ran into a limit of its own, which reads like a crash and is a refusal to go on, like a time limit
    let text = if text.Contains "Overflow encountered" then "the solver reached an internal limit on the size of this obligation (" + text + "): not a verdict about the program" else text
    if text = "" then "unknown" else text

// --- concrete witness search ------------------------------------------------------------

/// Deeper than this, a value of a data type is its simplest one: a tree stays small.
let private maxValueDepth = 3

/// Small values of a type, for candidate results: [], singletons, pairs of small elements.
let rec private smallValues (t: Ty) : Eval.Value list = smallValuesAt 0 t

/// The simplest value of a type, built without going through the data types `seen` (a type that holds itself
/// has a case that does not: Typecheck makes sure). None when every way goes through them.
and private simplest (seen: Set<string>) (t: Ty) : Eval.Value option =
    match t with
    | TyInt | TyNat | TyI32 | TyI64 | TyError -> Some(Eval.VInt(bigint 0))
    | TyBool -> Some(Eval.VBool false)
    | TyChar -> Some(Eval.VChar(int 'a'))
    | TySeq _ -> Some(Eval.VSeq [])
    | TyMap _ -> Some(Eval.VMap [])
    | TySet _ -> Some(Eval.VSet [])
    | TyTuple ts ->
        let parts = ts |> List.map (simplest seen)
        if List.forall Option.isSome parts then Some(Eval.VTuple(List.map Option.get parts)) else None
    | TyData d when seen.Contains d.DataName -> None
    | TyData d ->
        d.DataCases
        |> List.tryPick (fun c ->
            let parts = c.Fields |> List.map (fun (_, ft) -> simplest (seen.Add d.DataName) ft)
            if List.forall Option.isSome parts then Some(Eval.VData(c.CaseName, List.map Option.get parts)) else None)

and private smallValuesAt (depth: int) (t: Ty) : Eval.Value list =
    let smallValues = smallValuesAt (depth + 1)
    match t with
    | TyData _ when depth >= maxValueDepth -> Option.toList (simplest Set.empty t)
    | TyInt | TyI32 | TyI64 | TyError -> [ 0; 1; -1; 2; 3 ] |> List.map (fun n -> Eval.VInt(bigint (n: int)))
    | TyNat -> [ 0; 1; 2; 3 ] |> List.map (fun n -> Eval.VInt(bigint (n: int)))
    | TyBool -> [ Eval.VBool false; Eval.VBool true ]
    | TyChar -> [ 'a'; 'b'; 'A'; '0'; ' ' ] |> List.map (fun c -> Eval.VChar(int c))
    // each case, with a few small values of its fields; the combinations kept come from the first ones of each step, so
    // that only those are built (all of them, for a type of 13 fields, are 1.6 million)
    | TyData d ->
        d.DataCases
        |> List.collect (fun c ->
            c.Fields
            |> List.fold (fun acc (_, ft) -> [ for prefix in acc do for v in smallValues ft |> List.truncate 3 -> prefix @ [ v ] ] |> List.truncate 6) [ [] ]
            |> List.truncate 6
            |> List.map (fun xs -> Eval.VData(c.CaseName, xs)))
    | TyTuple ts ->
        ts
        |> List.fold (fun acc ct -> [ for prefix in acc do for v in smallValues ct -> prefix @ [ v ] ] |> List.truncate 30) [ [] ]
        |> List.truncate 30
        |> List.map Eval.VTuple
    | TySeq e ->
        let elems = smallValues e |> List.truncate 12
        [ Eval.VSeq [] ] @ [ for x in elems -> Eval.VSeq [ x ] ] @ ([ for x in elems do for y in elems -> Eval.VSeq [ x; y ] ] |> List.truncate 20)
    | TySet e ->
        let elems = smallValues e |> List.truncate 6
        [ Eval.VSet [] ] @ [ for x in elems -> Eval.VSet [ x ] ] @ ([ for x in elems do for y in elems do if Eval.compareValue x y < 0 then Eval.VSet [ x; y ] ] |> List.truncate 10)
    | TyMap(k, v) ->
        let ks, vs = smallValues k |> List.truncate 4, smallValues v |> List.truncate 3
        [ Eval.VMap [] ] @ [ for x in ks do for y in vs -> Eval.VMap [ x, y ] ] |> List.truncate 12

/// The simplest value of a type: 0, false, [], a tuple of those (an edge case worth running).
let private zeroValue (t: Ty) : Eval.Value =
    match simplest Set.empty t with
    | Some v -> v
    | None -> Eval.VInt(bigint 0) // a type without a value that ends: Typecheck refused it

/// A random small value of a type, for inputs (ints in -6..6, sequences of length 0..5).
let rec private randomValue (rnd: Random) (t: Ty) : Eval.Value = randomValueAt 0 rnd t

and private randomValueAt (depth: int) (rnd: Random) (t: Ty) : Eval.Value =
    let randomValue = randomValueAt (depth + 1)
    match t with
    | TyData _ when depth >= maxValueDepth -> zeroValue t
    | TyInt | TyError -> Eval.VInt(bigint (rnd.Next(-6, 7)))
    | TyNat -> Eval.VInt(bigint (rnd.Next(0, 7)))
    // small, and one time in six the extreme values: where an overflow shows
    | TyI32 | TyI64 ->
        let lo, hi = (boundsOf t).Value
        match rnd.Next 12 with
        | 0 -> Eval.VInt lo
        | 1 -> Eval.VInt hi
        | _ -> Eval.VInt(bigint (rnd.Next(-6, 7)))
    | TyBool -> Eval.VBool(rnd.Next 2 = 0)
    // ASCII, a space, a digit, and beyond: an accent, Greek, an emoji
    | TyData d ->
        let c = d.DataCases.[rnd.Next d.DataCases.Length]
        Eval.VData(c.CaseName, c.Fields |> List.map (fun (_, t) -> randomValue rnd t))
    | TyChar -> Eval.VChar [| int 'a'; int 'b'; int 'A'; int '0'; int '9'; int ' '; int ','; 0xE9; 0x3B1; 0x1F600 |].[rnd.Next 10]
    | TySeq e -> Eval.VSeq [ for _ in 1 .. rnd.Next(0, 6) -> randomValue rnd e ]
    | TySet e -> Eval.VSet([ for _ in 1 .. rnd.Next(0, 5) -> randomValue rnd e ] |> List.fold Eval.addElement [])
    | TyMap(k, v) -> Eval.VMap([ for _ in 1 .. rnd.Next(0, 5) -> randomValue rnd k, randomValue rnd v ] |> List.fold (fun m (a, b) -> Eval.putEntry m a b) [])
    | TyTuple ts -> Eval.VTuple(ts |> List.map (randomValue rnd))

/// The integer literals of the program, and their neighbours: a bug triggered by `n == 1000`
/// is out of reach of small random inputs (external counter-review). Small ones are left out
/// (-6..6 is drawn anyway); at most 30 values.
let private programConstants (prog: TProgram) : bigint list =
    let found = HashSet<bigint>()
    let rec expr (e: TExpr) =
        match e.Kind with
        | EInt n -> found.Add n |> ignore
        | ESeq xs | ETuple xs | ECall(_, xs) | ECons(_, xs) | ECol(_, xs) -> List.iter expr xs
        | EMatch(a, arms) -> expr a; arms |> List.iter (fun (_, _, b) -> expr b)
        | EField(a, _, _) -> expr a
        | EIndex(a, b) | EConcat(a, b) | EArith(_, a, b) | ECmp(_, a, b) | EEq(a, b) | ELogic(_, a, b) -> expr a; expr b
        | ESlice(a, b, c) -> expr a; Option.iter expr b; Option.iter expr c
        | EProj(a, _) | ELen a | ENeg a | ENot a | EToNat a | EConvert a -> expr a
        | EIf(a, b, c) | EQuant(_, _, a, b, c) -> expr a; expr b; expr c
        | EQuantIn(_, _, a, b) -> expr a; expr b
        | EBool _ | EVar _ | EResult -> ()
    let rec stmt (s: TStmt) =
        match s.Kind with
        | SLet(_, _, _, e) | SAssign(_, e) | SAssert e | SReturn e -> expr e
        | SIf(c, a, b) -> expr c; List.iter stmt a; List.iter stmt b
        | SWhile(c, invs, d, b) -> expr c; List.iter expr invs; expr d; List.iter stmt b
    for f in prog.Fns do
        f.Requires @ f.Ensures @ f.Properties |> List.iter expr
        match f.Body with
        | TExprBody e -> expr e
        | TStmtBody ss -> List.iter stmt ss
    found
    |> Seq.collect (fun c -> [ c - 1I; c; c + 1I ])
    |> Seq.filter (fun c -> abs c > 6I)
    |> Seq.distinct
    |> Seq.sort
    |> Seq.truncate 30
    |> List.ofSeq

/// A random input: like randomValue, but an int is one of the program's constants one time
/// in three (when there are any).
let rec private inputValue (rnd: Random) (pool: bigint list) (t: Ty) : Eval.Value = inputValueAt 0 rnd pool t

and private inputValueAt (depth: int) (rnd: Random) (pool: bigint list) (t: Ty) : Eval.Value =
    let inputValue = inputValueAt (depth + 1)
    let randomValue (rnd: Random) (t: Ty) = randomValueAt depth rnd t
    let fromPool (ok: bigint -> bool) =
        match pool |> List.filter ok with
        | [] -> None
        | cs when rnd.Next 3 = 0 -> Some(Eval.VInt cs.[rnd.Next cs.Length])
        | _ -> None
    match t with
    | TyData _ when depth >= maxValueDepth -> zeroValue t
    | TyInt | TyError -> fromPool (fun _ -> true) |> Option.defaultWith (fun () -> randomValue rnd t)
    | TyNat -> fromPool (fun c -> c.Sign >= 0) |> Option.defaultWith (fun () -> randomValue rnd t)
    | TySeq e ->
        // one time in three, a length among the program's constants (requires len(xs) == 9)
        let lengths = pool |> List.filter (fun c -> c.Sign > 0 && c <= 50I)
        let n = if not lengths.IsEmpty && rnd.Next 3 = 0 then int lengths.[rnd.Next lengths.Length] else rnd.Next(0, 6)
        Eval.VSeq [ for _ in 1 .. n -> inputValue rnd pool e ]
    | TySet e -> Eval.VSet([ for _ in 1 .. rnd.Next(0, 5) -> inputValue rnd pool e ] |> List.fold Eval.addElement [])
    | TyMap(k, v) -> Eval.VMap([ for _ in 1 .. rnd.Next(0, 5) -> inputValue rnd pool k, inputValue rnd pool v ] |> List.fold (fun m (a, b) -> Eval.putEntry m a b) [])
    | TyTuple ts -> Eval.VTuple(ts |> List.map (inputValue rnd pool))
    | TyBool | TyChar | TyI32 | TyI64 -> randomValue rnd t
    | TyData d ->
        let c = d.DataCases.[rnd.Next d.DataCases.Length]
        Eval.VData(c.CaseName, c.Fields |> List.map (fun (_, ft) -> inputValue rnd pool ft))

/// Does e mention the variable `name`? (By the text of e: a whole word.)
let private mentions (name: string) (e: TExpr) =
    Text.RegularExpressions.Regex.IsMatch(Printer.exprText (toSyntax e), @"\b" + Text.RegularExpressions.Regex.Escape name + @"\b")

/// Parameters that the requires define from the others, so that random inputs can satisfy them:
/// `p == E`, or `len(p) == E` with `forall k in 0..E2: p[k] == F`. Random values almost never
/// satisfy `forall k in 0..len(xs) + 1: ps[k] == sum(xs, 0, k)`; built from xs, they always do.
/// Returns a function that rewrites the defined parameters of an input.
let private definedParams (f: TFn) (ev: Eval.Evaluator) : Map<string, Eval.Value> -> Map<string, Eval.Value> =
    let rec conjuncts (e: TExpr) =
        match e.Kind with
        | ELogic(OAnd, a, b) -> conjuncts a @ conjuncts b
        | _ -> [ e ]
    let parts = f.Requires |> List.collect conjuncts
    let isParam (n: string) = f.Params |> List.exists (fun p -> p.Name = n)
    let direct =
        parts |> List.choose (fun r ->
            match r.Kind with
            | EEq({ Kind = EVar p }, v) | EEq(v, { Kind = EVar p }) when isParam p && not (mentions p v) -> Some(p, v)
            | _ -> None)
    let elementwise =
        parts |> List.choose (fun r ->
            match r.Kind with
            | EQuant(Syntax.Forall, k, lo, hi, body) ->
                match body.Kind with
                | EEq({ Kind = EIndex({ Kind = EVar p }, { Kind = EVar k2 }) }, v)
                | EEq(v, { Kind = EIndex({ Kind = EVar p }, { Kind = EVar k2 }) }) when k2 = k && isParam p && not (mentions p v) && not (mentions p hi) ->
                    Some(p, k, lo, hi, v)
                | _ -> None
            | _ -> None)
    fun (env: Map<string, Eval.Value>) ->
        let mutable env = env
        for (p, v) in direct do
            try env <- env.Add(p, ev.Expr(v, env)) with Eval.CannotEvaluate _ -> ()
        for (p, k, lo, hi, v) in elementwise do
            try
                match ev.Expr(lo, env), ev.Expr(hi, env) with
                | Eval.VInt l, Eval.VInt h when l.IsZero && h.Sign >= 0 && h <= bigint 50 ->
                    env <- env.Add(p, Eval.VSeq [ for i in 0 .. int h - 1 -> ev.Expr(v, env.Add(k, Eval.VInt(bigint i))) ])
                | _ -> ()
            with Eval.CannotEvaluate _ -> ()
        env

let rec private assignedIn (body: TStmt list) : string list =
    body |> List.collect (fun s ->
        match s.Kind with
        | SAssign(n, _) -> [ n ]
        | SIf(_, a, b) -> assignedIn a @ assignedIn b
        | SWhile(_, _, _, b) -> assignedIn b
        | _ -> [])

// --- inputs from the solver, at a fixed length -------------------------------------------

/// A value in a bounded problem: sequences have a known length, so a quantifier over a known
/// range unfolds into a conjunction and `len` is a number. Scalars are SMT terms, or numbers
/// and booleans when known (so that ranges and lengths stay known).
type private BVal =
    | BInt of bigint
    | BBool of bool
    | BTerm of string
    | BSeq of BVal list
    | BTup of BVal list

/// What the bounded translation does not cover (a call, a slice with unknown bounds...): the
/// conjunct is left out. Inputs are checked by the evaluator anyway.
exception private Unbounded

let private bterm (b: BVal) : string =
    match b with
    | BInt n -> if n.Sign < 0 then "(- " + (-n).ToString() + ")" else n.ToString()
    | BBool v -> if v then "true" else "false"
    | BTerm t -> t
    | BSeq _ | BTup _ -> raise Unbounded

let rec private bexpr (env: Map<string, BVal>) (e: TExpr) : BVal =
    let go = bexpr env
    let known (x: BVal) = match x with BInt n -> n | _ -> raise Unbounded
    let items (x: BVal) = match x with BSeq l -> l | _ -> raise Unbounded
    let rec equal (a: BVal) (b: BVal) : BVal =
        match a, b with
        | BSeq l1, BSeq l2 -> if l1.Length <> l2.Length then BBool false else conjB (List.map2 equal l1 l2)
        | BTup l1, BTup l2 -> conjB (List.map2 equal l1 l2)
        | BInt x, BInt y -> BBool(x = y)
        | BBool x, BBool y -> BBool(x = y)
        | _ -> BTerm("(= " + bterm a + " " + bterm b + ")")
    and conjB (parts: BVal list) =
        if parts |> List.exists (fun p -> p = BBool false) then BBool false
        else
            match parts |> List.filter (fun p -> p <> BBool true) with
            | [] -> BBool true
            | [ p ] -> p
            | ps -> BTerm("(and " + String.Join(" ", ps |> List.map bterm) + ")")
    let disjB (parts: BVal list) =
        if parts |> List.exists (fun p -> p = BBool true) then BBool true
        else
            match parts |> List.filter (fun p -> p <> BBool false) with
            | [] -> BBool false
            | [ p ] -> p
            | ps -> BTerm("(or " + String.Join(" ", ps |> List.map bterm) + ")")
    match e.Kind with
    | EInt n -> BInt n
    | EBool b -> BBool b
    | EVar n -> (match env.TryFind n with Some v -> v | None -> raise Unbounded)
    | ESeq xs -> BSeq(List.map go xs)
    | ETuple xs -> BTup(List.map go xs)
    | ELen s -> BInt(bigint (items (go s)).Length)
    | EIndex(s, i) ->
        let l = items (go s)
        match go i with
        | BInt k -> if k.Sign >= 0 && k < bigint l.Length then l.[int k] else raise Unbounded
        | idx when not l.IsEmpty && l |> List.forall (fun x -> match x with BSeq _ | BTup _ -> false | _ -> true) ->
            // an unknown index: the element it picks (out of bounds, the last one: such an
            // input fails the evaluator's check of the requires)
            let t = bterm idx
            let last = bterm (List.last l)
            BTerm(List.foldBack (fun (k, x) acc -> "(ite (= " + t + " " + string k + ") " + bterm x + " " + acc + ")") (List.indexed l |> List.take (l.Length - 1)) last)
        | _ -> raise Unbounded
    | ESlice(s, lo, hi) ->
        let l = items (go s)
        let a = lo |> Option.map (go >> known) |> Option.defaultValue 0I
        let b = hi |> Option.map (go >> known) |> Option.defaultValue (bigint l.Length)
        if a.Sign < 0 || a > b || b > bigint l.Length then raise Unbounded
        BSeq(l |> List.skip (int a) |> List.take (int (b - a)))
    | EProj(t, k) -> (match go t with BTup l -> l.[k] | _ -> raise Unbounded)
    | ECall _ | EResult | ECol _ | EQuantIn _ -> raise Unbounded
    | ENeg x -> (match go x with BInt n -> BInt(-n) | v -> BTerm("(- " + bterm v + ")"))
    | ENot x -> (match go x with BBool b -> BBool(not b) | v -> BTerm("(not " + bterm v + ")"))
    | EArith(op, a, b) ->
        match go a, go b, op with
        | BInt x, BInt y, OAdd -> BInt(x + y)
        | BInt x, BInt y, OSub -> BInt(x - y)
        | BInt x, BInt y, OMul -> BInt(x * y)
        | BInt x, BInt y, (ODiv | OMod) when not y.IsZero ->
            let q, r = Eval.euclidDivMod x y
            BInt(if op = ODiv then q else r)
        | x, y, _ ->
            let o = match op with OAdd -> "+" | OSub -> "-" | OMul -> "*" | ODiv -> "div" | OMod -> "mod"
            BTerm("(" + o + " " + bterm x + " " + bterm y + ")")
    | EConcat(a, b) -> BSeq(items (go a) @ items (go b))
    | ECmp(op, a, b) ->
        match go a, go b with
        | BInt x, BInt y -> BBool(match op with OLt -> x < y | OLe -> x <= y | OGt -> x > y | OGe -> x >= y)
        | x, y ->
            let o = match op with OLt -> "<" | OLe -> "<=" | OGt -> ">" | OGe -> ">="
            BTerm("(" + o + " " + bterm x + " " + bterm y + ")")
    | EEq(a, b) -> equal (go a) (go b)
    | ELogic(op, a, b) ->
        match op with
        | OAnd -> conjB [ go a; go b ]
        | OOr -> disjB [ go a; go b ]
        | OImplies ->
            match go a with
            | BBool false -> BBool true
            | BBool true -> go b
            | x -> BTerm("(=> " + bterm x + " " + bterm (go b) + ")")
        | OIff -> equal (go a) (go b)
    | EIf(c, a, b) ->
        match go c with
        | BBool true -> go a
        | BBool false -> go b
        | cv -> BTerm("(ite " + bterm cv + " " + bterm (go a) + " " + bterm (go b) + ")")
    | EQuant(q, name, lo, hi, body) ->
        let a, b = known (go lo), known (go hi)
        if b - a > 60I then raise Unbounded
        let parts = [ for i in a .. b - 1I -> bexpr (env.Add(name, BInt i)) body ]
        match q with
        | Syntax.Forall -> conjB parts
        | Syntax.Exists -> disjB parts
    | EToNat x | EConvert x -> go x
    // data has no form in the search for inputs
    | ECons _ | EField _ | EMatch _ -> raise Unbounded

/// The `if`s of a function's body (statements and expressions), by their span, in order.
let private ifSpans (f: TFn) : Span list =
    let found = ResizeArray<Span>()
    let rec expr (e: TExpr) =
        match e.Kind with
        | EIf(c, a, b) -> found.Add e.Span; expr c; expr a; expr b
        | ESeq xs | ETuple xs | ECall(_, xs) | ECons(_, xs) | ECol(_, xs) -> List.iter expr xs
        | EMatch(a, arms) -> expr a; arms |> List.iter (fun (_, _, b) -> expr b)
        | EField(a, _, _) -> expr a
        | EIndex(a, b) | EConcat(a, b) | EArith(_, a, b) | ECmp(_, a, b) | EEq(a, b) | ELogic(_, a, b) -> expr a; expr b
        | ESlice(a, b, c) -> expr a; Option.iter expr b; Option.iter expr c
        | EProj(a, _) | ELen a | ENeg a | ENot a | EToNat a | EConvert a -> expr a
        | EQuant _ | EQuantIn _ | EInt _ | EBool _ | EVar _ | EResult -> ()
    let rec stmt (st: TStmt) =
        match st.Kind with
        | SLet(_, _, _, e) | SAssign(_, e) | SReturn e -> expr e
        | SIf(c, a, b) -> found.Add st.Span; expr c; List.iter stmt a; List.iter stmt b
        | SWhile(c, _, _, b) -> expr c; List.iter stmt b
        | SAssert _ -> ()
    match f.Body with
    | TExprBody e -> expr e
    | TStmtBody ss -> List.iter stmt ss
    List.ofSeq found

// --- the verifier ---------------------------------------------------------------------

type private Verifier(file: string, prog: TProgram, z3: Session, budgetMs: int) =
    let fns = prog.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList
    let diags = ResizeArray<Diagnostic>()
    let mutable counter = 0
    let mutable proved = 0
    let mutable current: FnInfo option = None
    let paramsOf = Dictionary<string, (string * Ty) list>()
    /// Obligations of the current function broken by running it on small inputs, with the inputs
    /// (see RunConcrete), and how many inputs were run.
    let concrete = Dictionary<string * Span, (string * string) list>()
    let mutable concreteRuns = 0
    /// The long string literals of the program, by their characters: the constant that stands for each.
    let literals = Dictionary<string, string * bigint list>()
    /// The time budget of the whole check (0: none). Past it, obligations are not sent to the
    /// solver: they are counted as not attempted, per function (external counter-review: an
    /// agent waits for `quod check` as a whole, N obligations at 2T + 5 s each add up).
    let clock = Diagnostics.Stopwatch.StartNew()
    let mutable skippedHere = 0
    /// The limit of the last check was cut to what the budget had left: an answer that is not
    /// conclusive then says nothing about the proof (the review of 0.4.0: it depended on the load).
    let mutable cutByBudget = false
    let mutable skipped = 0
    /// The sort of each integer or boolean constant (to declare it again elsewhere), and a second
    /// z3 process without the axioms of the program, started when first needed (see Isolated).
    let scalarSorts = Dictionary<string, string>()
    let mutable arith: Session option = None
    /// Told before and after each try of the solver (`quod mcp` turns a long one into a progress
    /// notification)
    let mutable beforeSolver: string -> unit = ignore
    let mutable afterSolver: unit -> unit = ignore
    /// Inputs tried (valid or not), for the message when few satisfy the requires.
    let mutable concreteTries = 0
    /// The branches of the current function that no run took ("line 4 (condition true)").
    let mutable untaken: string list = []
    let constants = programConstants prog
    do z3.Remaining <- fun () -> if budgetMs <= 0 then None else Some(budgetMs - int clock.ElapsedMilliseconds)

    member _.Diagnostics = List.ofSeq diags
    member _.NotAttempted = skipped
    member _.BeforeSolver with set (f: string -> unit) = beforeSolver <- f
    member _.AfterSolver with set (f: unit -> unit) = afterSolver <- f

    /// Stop the second z3 process, if one was started.
    member _.Close() =
        arith |> Option.iter (fun (a: Session) -> (a :> IDisposable).Dispose())
        arith <- None

    /// Milliseconds left in the budget (None: no budget).
    member _.Remaining : int option =
        if budgetMs <= 0 then None else Some(budgetMs - int clock.ElapsedMilliseconds)

    member v.OverBudget = match v.Remaining with Some r -> r <= 0 | None -> false

    /// Check, with the time limit cut to what is left of the budget.
    member v.BudgetedCheck(check: unit -> CheckResult) : CheckResult =
        match v.Remaining with
        | Some r when r < z3.DefaultTimeout ->
            cutByBudget <- true
            z3.SetTimeout(max 1 r, true)
            let answer = check ()
            z3.SetTimeout z3.DefaultTimeout
            answer
        | _ -> check ()

    /// One diagnostic for the obligations of a function past the budget.
    member v.ReportSkipped(f: TFn) =
        if skippedHere > 0 then
            diags.Add
                { File = file; Span = f.Span; Kind = "proof"; Status = "not-attempted"; Severity = Error
                  Fn = Some f.Name; Property = Some "time budget"; Counterexample = []; Reason = Some "budget"; Evidence = None
                  Message =
                    string skippedHere + " proof obligation(s) not attempted: the time budget of the check ("
                    + string (budgetMs / 1000) + " s) was used up before them. Check this function in a file of its own, or raise the budget "
                    + "(the budget argument of quod_check through MCP, --budget on the command line)" }
            skippedHere <- 0
    member _.Proved = proved

    member _.Fresh(prefix: string) =
        counter <- counter + 1
        prefix + "@" + string counter

    member v.FreshQ() = v.Fresh "q"

    /// Declare a new SMT constant of type t and return its name.
    member v.Const(baseName: string, t: Ty) : string =
        let name = v.Fresh baseName
        z3.Send("(declare-const " + name + " " + sortOf t + ")")
        match t with
        | TyInt | TyNat | TyBool | TyChar | TyI32 | TyI64 -> scalarSorts.[name] <- sortOf t
        | _ -> ()
        name

    /// The obligation again, without the axioms of the program, when it is about integers and
    /// booleans only. The axioms of sequences are quantified, and with them in the context z3 no
    /// longer uses its solver for nonlinear arithmetic: `a == b * b * b` was refuted in 0.04 s
    /// alone in its file, and timed out next to a function on sequences (first-user test of
    /// 0.1.1). The facts that mention anything else are left out: a proof with fewer facts is
    /// still a proof, but a model of fewer facts is a counterexample only if none was left out.
    /// Some(result, counterexample) when this says more than the shared session did.
    member v.Isolated(st: State, o: Obligation, onlyComplete: bool)
        : (CheckResult * (string * Eval.Value) list * (string * string) list) option =
        let operators =
            set [ "and"; "or"; "not"; "=>"; "="; "<"; "<="; ">"; ">="; "+"; "-"; "*"; "div"; "mod"; "ite"
                  "true"; "false"; "distinct"; "abs" ]
        let symbols (term: string) =
            term.Replace("(", " ").Replace(")", " ").Split([| ' '; '\n'; '\t'; '\r' |], StringSplitOptions.RemoveEmptyEntries)
            |> Array.filter (fun t -> not (operators.Contains t) && not (Char.IsDigit t.[0]))
        let scalar (term: string) = symbols term |> Array.forall scalarSorts.ContainsKey
        let kept = if scalar o.Goal then st.Assume |> List.filter scalar else []
        let complete = kept.Length = st.Assume.Length
        if not (scalar o.Goal) || v.OverBudget || (onlyComplete && not complete) then None
        else
            let a =
                match arith with
                | Some a -> a
                | None ->
                    let a = z3.Fork()
                    arith <- Some a
                    a
            a.Push()
            for c in (o.Goal :: kept) |> Seq.collect symbols |> Seq.distinct do
                a.Send("(declare-const " + c + " " + scalarSorts.[c] + ")")
            for f in List.rev kept do
                a.Send("(assert " + f + ")")
            a.Send("(assert (not " + o.Goal + "))")
            // the usual time limit, within the budget: with all its facts this is the only try (the
            // shared session holds the same problem, plus axioms that cannot help); without, a second
            // try after a quick "unknown" of the shared session (test of 0.1.2: a hard obligation
            // cost 2 x timeout + 1 s, so fewer functions fitted in a budget)
            let limit = min a.DefaultTimeout (defaultArg v.Remaining Int32.MaxValue)
            let tight = limit < a.DefaultTimeout
            if tight then cutByBudget <- true
            a.SetTimeout(max 1 limit, tight)
            let answer = a.Check()
            a.SetTimeout a.DefaultTimeout
            let outcome =
                match answer with
                | Unsat -> Some(Unsat, [], [])
                | Unknown _ when complete -> Some(answer, [], []) // the verdict: the shared session is not tried
                | Sat when complete ->
                    // the parameters this obligation is about, from the second process's model
                    let ps =
                        paramsOf.[current.Value.Fn.Name]
                        |> List.filter (fun (sym, _) -> scalarSorts.ContainsKey sym && (o.Goal :: kept |> List.exists (fun f -> (symbols f) |> Array.contains sym)))
                    let values = a.Values(ps |> List.map fst)
                    let cex =
                        (if values.Length = ps.Length then List.zip ps values else [])
                        |> List.choose (fun ((sym, ty), x) ->
                            valueOf ty x |> Option.map (fun value -> sym.Substring(0, sym.IndexOf '@'), value))
                    let declared = (o.Goal :: kept) |> Seq.collect symbols |> set
                    Some(Sat, cex, v.State(st, a, fun term -> declared.Contains term))
                | _ -> None
            a.Pop()
            outcome

    /// The values of the function's integer and boolean locals in the model of `session`, at the
    /// obligation: with an unconfirmed counterexample, the state the solver assumed (review of
    /// 0.1.3: the inputs alone, n = 0, showed nothing wrong; the loop state s = -1 did).
    member v.State(st: State, session: Smt.Session, known: string -> bool) : (string * string) list =
        let ps = set [ for p in current.Value.Fn.Params -> p.Name ]
        let locals =
            st.Env
            |> Map.toList
            |> List.filter (fun (name, term) -> not (ps.Contains name) && scalarSorts.ContainsKey term && known term)
        if locals.IsEmpty then []
        else
            let values = session.Values(locals |> List.map snd)
            if values.Length <> locals.Length then []
            else
                List.zip locals values
                |> List.choose (fun ((name, term), x) ->
                    let t = if scalarSorts.[term] = "Bool" then TyBool else TyInt
                    valueOf t x |> Option.map (fun value -> name, Eval.valueText value))

    // --- expressions ------------------------------------------------------------------

    member v.Expr(e: TExpr, env: Map<string, string>, guards: string list, out: Collector) : string =
        let go x = v.Expr(x, env, guards, out)
        let ob (goal: string) (label: string) (span: Span) =
            out.Obs.Add { Goal = implies guards goal; Label = label; Span = span }
        match e.Kind with
        | EInt n -> intLit n
        | EBool b -> if b then "true" else "false"
        | EVar n ->
            match env.TryFind n with
            | Some t -> t
            | None -> failwith ("internal: unbound variable " + n)
        | EResult -> env.["result"]
        | ESeq [] -> seqOp "empty" e.Ty
        | ESeq _ when (match longLiteral e with Some(key, _) -> literals.ContainsKey key | None -> false) ->
            fst literals.[fst (longLiteral e).Value]
        | ESeq xs ->
            let units = xs |> List.map (fun x -> "(" + seqOp "unit" e.Ty + " " + go x + ")")
            List.reduceBack (fun a b -> "(" + seqOp "cat" e.Ty + " " + a + " " + b + ")") units
        | ETuple xs -> app ("mk_" + tupleName (xs |> List.map (fun x -> x.Ty))) (xs |> List.map go)
        | EIndex(s, i) ->
            let ts, ti = go s, go i
            ob ("(and (<= 0 " + ti + ") (< " + ti + " (" + seqOp "len" s.Ty + " " + ts + ")))") "index in bounds" e.Span
            "(" + seqOp "nth" s.Ty + " " + ts + " " + ti + ")"
        | ESlice(s, lo, hi) ->
            let ts = go s
            let len = "(" + seqOp "len" s.Ty + " " + ts + ")"
            let tlo = lo |> Option.map go |> Option.defaultValue "0"
            let thi = hi |> Option.map go |> Option.defaultValue len
            ob ("(and (<= 0 " + tlo + ") (<= " + tlo + " " + thi + ") (<= " + thi + " " + len + "))")
                "slice bounds (0 <= lo <= hi <= len)" e.Span
            "(" + seqOp "ext" s.Ty + " " + ts + " " + tlo + " (- " + thi + " " + tlo + "))"
        | EProj(t, k) ->
            match t.Ty with
            | TyTuple ts -> "(" + tupleName ts + "_" + string k + " " + go t + ")"
            | _ -> failwith "internal: projection of a non-tuple"
        | ELen s ->
            match s.Ty with
            | TyMap _ | TySet _ -> "(" + colOp "size" s.Ty + " " + go s + ")"
            | _ -> "(" + seqOp "len" s.Ty + " " + go s + ")"
        | ECol(op, args) -> v.Collection(e, op, args, go, ob)
        | EQuantIn(q, name, col, body) ->
            let tcol = go col
            let sym = v.FreshQ()
            let elemTy = match col.Ty with TySet t -> t | _ -> TyInt
            let sort = sortOf elemTy
            let member' = "(" + colOp "has" col.Ty + " " + tcol + " " + sym + ")"
            let inner = Collector()
            let tbody = v.Expr(body, env.Add(name, sym), member' :: guards, inner)
            for o in inner.Obs do
                out.Obs.Add { o with Goal = "(forall ((" + sym + " " + sort + ")) " + o.Goal + ")" }
            for f in inner.Facts do
                out.Facts.Add("(forall ((" + sym + " " + sort + ")) " + f + ")")
            match q with
            | Forall -> "(forall ((" + sym + " " + sort + ")) (=> " + member' + " " + tbody + "))"
            | Exists -> "(exists ((" + sym + " " + sort + ")) (and " + member' + " " + tbody + "))"
        | ECall(name, args) -> v.Call(e, name, args |> List.map go, guards, out)
        | ENeg x ->
            let term = "(- " + go x + ")"
            if isBounded e.Ty then ob (boundFact e.Ty term) ("the result fits in " + tyText e.Ty) e.Span
            term
        | ENot x -> "(not " + go x + ")"
        | EArith(op, a, b) ->
            let ta, tb = go a, go b
            let term =
                match op with
                | OAdd -> "(+ " + ta + " " + tb + ")"
                | OSub -> "(- " + ta + " " + tb + ")"
                | OMul -> "(* " + ta + " " + tb + ")"
                | ODiv | OMod ->
                    ob ("(not (= " + tb + " 0))") "divisor is not zero" b.Span
                    (if op = ODiv then "(div " else "(mod ") + ta + " " + tb + ")"
            if isBounded e.Ty then ob (boundFact e.Ty term) ("the result fits in " + tyText e.Ty) e.Span
            term
        | EConcat _ when (literalChars e).IsSome -> go { e with Kind = ESeq (literalChars e).Value }
        | EConcat(a, b) -> "(" + seqOp "cat" e.Ty + " " + go a + " " + go b + ")"
        | ECmp(op, a, b) ->
            let o = match op with OLt -> "<" | OLe -> "<=" | OGt -> ">" | OGe -> ">="
            "(" + o + " " + go a + " " + go b + ")"
        | EEq(a, b) ->
            match a.Ty with
            | TySeq _ -> "(" + seqOp "eq" a.Ty + " " + go a + " " + go b + ")"
            | TyMap _ | TySet _ -> "(" + colOp "eq" a.Ty + " " + go a + " " + go b + ")"
            | _ -> "(= " + go a + " " + go b + ")"
        | ELogic(op, a, b) ->
            let ta = go a
            match op with
            | OAnd -> "(and " + ta + " " + v.Expr(b, env, ta :: guards, out) + ")"
            | OOr -> "(or " + ta + " " + v.Expr(b, env, ("(not " + ta + ")") :: guards, out) + ")"
            | OImplies -> "(=> " + ta + " " + v.Expr(b, env, ta :: guards, out) + ")"
            | OIff -> "(= " + ta + " " + go b + ")"
        | ECons(k, xs) ->
            match e.Ty with
            | TyData d -> app (consName d k) (xs |> List.map go)
            | _ -> failwith "a value of no data type"
        | EField(a, k, i) ->
            match a.Ty with
            | TyData d -> "(" + selName d k i + " " + go a + ")"
            | _ -> failwith "a field of no data type"
        | EMatch(s, arms) ->
            match s.Ty with
            | TyData d ->
                let ts = go s
                let terms =
                    arms |> List.map (fun (k, names, body) ->
                        let env' =
                            names
                            |> List.indexed
                            |> List.fold (fun (m: Map<string, string>) (i, n) -> if n = "_" then m else m.Add(n, "(" + selName d k i + " " + ts + ")")) env
                        isCase d k ts, v.Expr(body, env', isCase d k ts :: guards, out))
                let rec chain (xs: (string * string) list) =
                    match xs with
                    | [ (_, t) ] -> t
                    | (test, t) :: rest -> "(ite " + test + " " + t + " " + chain rest + ")"
                    | [] -> failwith "a match without a case"
                chain terms
            | _ -> failwith "a match on no data type"
        | EIf(c, a, b) ->
            let tc = go c
            let ta = v.Expr(a, env, tc :: guards, out)
            let tb = v.Expr(b, env, ("(not " + tc + ")") :: guards, out)
            "(ite " + tc + " " + ta + " " + tb + ")"
        | EQuant(q, name, lo, hi, body) ->
            let tlo, thi = go lo, go hi
            let sym = v.FreshQ()
            let range = "(and (<= " + tlo + " " + sym + ") (< " + sym + " " + thi + "))"
            let inner = Collector()
            let tbody = v.Expr(body, env.Add(name, sym), range :: guards, inner)
            // Obligations and facts found under the quantifier hold for every value in range.
            for o in inner.Obs do
                out.Obs.Add { o with Goal = "(forall ((" + sym + " Int)) " + o.Goal + ")" }
            for f in inner.Facts do
                out.Facts.Add("(forall ((" + sym + " Int)) " + f + ")")
            match q with
            | Forall -> "(forall ((" + sym + " Int)) (=> " + range + " " + tbody + "))"
            | Exists -> "(exists ((" + sym + " Int)) (and " + range + " " + tbody + "))"
        | EToNat x ->
            let tx = go x
            ob ("(>= " + tx + " 0)") "value is a nat (>= 0)" e.Span
            tx
        | EConvert x ->
            let tx = go x
            if e.Ty = TyChar then ob (scalarFact tx) "the argument of char_of is a Unicode scalar value" e.Span
            if isBounded e.Ty then ob (boundFact e.Ty tx) ("the value fits in " + tyText e.Ty) e.Span
            tx

    /// An operation on a map or a set. A read needs the key to be there: an obligation.
    member v.Collection(e: TExpr, op: ColOp, args: TExpr list, go: TExpr -> string, ob: string -> string -> Span -> unit) : string =
        let t = e.Ty
        match op, args with
        | MapOf, [ { Kind = ESeq items } ] ->
            let empty = colOp "empty" t
            items |> List.fold (fun acc item ->
                match item.Kind, item.Ty with
                | ETuple [ k; x ], _ -> "(" + colOp "put" t + " " + acc + " " + go k + " " + go x + ")"
                | _, TyTuple ts ->
                    let tt = go item
                    let n = tupleName ts
                    "(" + colOp "put" t + " " + acc + " (" + n + "_0 " + tt + ") (" + n + "_1 " + tt + "))"
                | _ -> failwith "internal: a pair that is not a pair") empty
        | SetOf, [ { Kind = ESeq items } ] ->
            items |> List.fold (fun acc item -> "(" + colOp "add" t + " " + acc + " " + go item + ")") (colOp "empty" t)
        | Put, [ m; k; x ] -> "(" + colOp "put" t + " " + go m + " " + go k + " " + go x + ")"
        | MapRemove, [ m; k ] -> "(" + colOp "remove" t + " " + go m + " " + go k + ")"
        | SetAdd, [ s; x ] -> "(" + colOp "add" t + " " + go s + " " + go x + ")"
        | SetRemove, [ s; x ] -> "(" + colOp "remove" t + " " + go s + " " + go x + ")"
        | Keys, [ m ] -> "(" + colOp "keys" m.Ty + " " + go m + ")"
        | Sorted, [ s ] -> "(" + colOp "sorted" s.Ty + " " + go s + ")"
        | Size, [ x ] -> "(" + sizeName x.Ty + " " + go x + ")"
        | Has, [ c; k ] -> "(" + colOp "has" c.Ty + " " + go c + " " + go k + ")"
        | Get, [ m; k ] ->
            let tm, tk = go m, go k
            ob ("(" + colOp "has" m.Ty + " " + tm + " " + tk + ")") "key in map" e.Span
            "(" + colOp "get" m.Ty + " " + tm + " " + tk + ")"
        | Union, [ a; b ] -> "(" + colOp "union" t + " " + go a + " " + go b + ")"
        | Inter, [ a; b ] -> "(" + colOp "inter" t + " " + go a + " " + go b + ")"
        | Diff, [ a; b ] -> "(" + colOp "diff" t + " " + go a + " " + go b + ")"
        | Subset, [ a; b ] -> "(" + colOp "subset" a.Ty + " " + go a + " " + go b + ")"
        | _ -> failwith "internal: an operation on a map or a set that does not fit"

    /// A call: the callee's precondition is an obligation; its contract is a fact; a call
    /// inside the same recursive cycle must make the measure smaller.
    member v.Call(e: TExpr, name: string, args: string list, guards: string list, out: Collector) : string =
        let callee = fns.[name]
        let term = app (fnSym name) args
        let calleeEnv = List.zip (callee.Params |> List.map (fun p -> p.Name)) args |> Map.ofList
        let silent = Collector() // the callee's contract is well-formed: proved when it was checked
        let reqs = callee.Requires |> List.map (fun r -> v.Expr(r, calleeEnv, [], silent))
        for (r, k) in List.zip reqs [ 1 .. reqs.Length ] do
            out.Obs.Add
                { Goal = implies guards r
                  Label = "precondition of '" + name + "'" + (if reqs.Length > 1 then " (requires #" + string k + ")" else "")
                  Span = e.Span }
        let ens = callee.Ensures @ callee.Properties |> List.map (fun x -> v.Expr(x, calleeEnv.Add("result", term), [], silent))
        let retFacts = typeFacts v.FreshQ callee.Ret term
        // The contract holds only when the arguments fit the parameter types (a nat argument
        // is >= 0) as well as the requires: f(n - 1) says nothing when n - 1 is negative.
        let argFacts = List.zip callee.Params args |> List.collect (fun (p, a) -> typeFacts v.FreshQ p.Ty a)
        out.Facts.Add("(=> " + conj (argFacts @ reqs) + " " + conj (ens @ retFacts) + ")")
        for f in silent.Facts do
            out.Facts.Add f
        match current with
        | Some info when info.CheckDecreases && info.Fn.IsRecursive && callee.Cycle = info.Fn.Cycle ->
            match info.InitialMeasure, callee.Decreases with
            | Some m0, Some d ->
                let m1 = v.Expr(d, calleeEnv, [], silent)
                out.Obs.Add
                    { Goal = implies guards (measureLess (info.Fn.Decreases.Value.Ty, m0) (d.Ty, m1))
                      Label = "recursive call decreases the measure (and it stays >= 0)"
                      Span = e.Span }
            | _ -> () // missing decreases: already a type error
        | _ -> ()
        term

    // --- checking -----------------------------------------------------------------------

    /// Run the function on small inputs that satisfy its requires (edge values first, then
    /// random ones), checking every obligation on the way. A broken one is a confirmed
    /// counterexample, found in milliseconds where the solver may only time out: Check reports
    /// it without asking the solver. Nothing found proves nothing; the solver decides.
    member v.RunConcrete(f: TFn) =
        concrete.Clear()
        concreteRuns <- 0
        concreteTries <- 0
        untaken <- []
        Eval.withBigStack (fun () -> v.RunConcreteOnThisThread f)

    /// Inputs that satisfy the requires, found by the solver when random ones rarely do (a
    /// quantified requires: four strictly increasing values from 10 up). For each length 0..6
    /// of the sequence parameters, a sequence is that many unknowns, so the requires unfolds
    /// into a formula without quantifiers, easy for the solver (external counter-review). A
    /// random bound on one unknown varies the inputs from one try to the next.
    member private v.SolverInputs(f: TFn, rnd: Random) : Eval.Value list list =
        let scalar (t: Ty) = match t with TyInt | TyNat | TyBool | TyChar | TyI32 | TyI64 -> true | _ -> false
        let supported (t: Ty) =
            match t with
            | TyTuple ts -> List.forall scalar ts
            | TySeq(TyTuple ts) -> List.forall scalar ts
            | TySeq e -> scalar e
            | t -> scalar t
        if f.Requires.IsEmpty || v.OverBudget || not (f.Params |> List.forall (fun p -> supported p.Ty)) then []
        else
            let found = ResizeArray<Eval.Value list>()
            let seen = HashSet<string>()
            let bounds = Array.ofList (constants @ [ -10I; 0I; 10I; 50I; 100I ])
            z3.SetTimeout(min 300 z3.DefaultTimeout)
            let lengths = [ 0 .. 6 ] @ (constants |> List.filter (fun c -> c > 6I && c <= 50I) |> List.map int) |> List.distinct
            for length in lengths do
                // a length the requires rules out (len(xs) >= 4) is not tried again
                let mutable feasible = true
                for attempt in 0 .. 11 do
                    if found.Count < 40 && feasible then
                        z3.Push()
                        let unknowns = ResizeArray<string * Ty>()
                        let fresh (t: Ty) =
                            let c = v.Fresh "in"
                            z3.Send("(declare-const " + c + (if t = TyBool then " Bool)" else " Int)"))
                            if t = TyNat then z3.Send("(assert (>= " + c + " 0))")
                            if t = TyChar then z3.Send("(assert " + scalarFact c + ")")
                            if isBounded t then z3.Send("(assert " + boundFact t c + ")")
                            unknowns.Add((c, t))
                            BTerm c
                        let one (t: Ty) = match t with TyTuple ts -> BTup(List.map fresh ts) | t -> fresh t
                        let env =
                            f.Params
                            |> List.map (fun p -> p.Name, (match p.Ty with TySeq e -> BSeq [ for _ in 1 .. length -> one e ] | t -> one t))
                            |> Map.ofList
                        let mutable stated = false
                        for r in f.Requires do
                            try
                                z3.Send("(assert " + bterm (bexpr env r) + ")")
                                stated <- true
                            with Unbounded -> ()
                        // after the first try, random bounds: on each int parameter one time in two (a
                        // threshold t against the elements), and on one unknown of any kind
                        let bound (c: string) =
                            let b = if rnd.Next 2 = 0 then bounds.[rnd.Next bounds.Length] else bigint (rnd.Next(-100, 101))
                            z3.Send("(assert (" + (if rnd.Next 2 = 0 then ">=" else "<=") + " " + c + " " + bterm (BInt b) + "))")
                        let ints = unknowns |> Seq.filter (fun (_, t) -> t <> TyBool) |> Array.ofSeq
                        // and the edge cases of a threshold t against the elements of a sequence: t at an
                        // element (where `<` and `<=` differ), above all of them, below all of them
                        let elements =
                            f.Params |> List.collect (fun p ->
                                match env.[p.Name] with
                                | BSeq items -> items |> List.choose (fun x -> match x with BTerm c -> Some c | _ -> None)
                                | _ -> [])
                            |> Array.ofList
                        let against (c: string) (op: string) =
                            for x in elements do z3.Send("(assert (" + op + " " + c + " " + x + "))")
                        if attempt > 0 && ints.Length > 0 then
                            for p in f.Params do
                                match p.Ty, env.[p.Name] with
                                | (TyInt | TyNat), BTerm c when elements.Length > 0 && rnd.Next 2 = 0 ->
                                    match rnd.Next 3 with
                                    | 0 -> z3.Send("(assert (= " + c + " " + elements.[rnd.Next elements.Length] + "))")
                                    | 1 -> against c ">"
                                    | _ -> against c "<"
                                | (TyInt | TyNat), BTerm c when rnd.Next 2 = 0 -> bound c
                                | _ -> ()
                            bound (fst ints.[rnd.Next ints.Length])
                        // unknown too: the axioms of the program are quantified, so a model is only a candidate;
                        // the evaluator checks the requires on the input anyway
                        let answer = if stated then z3.Check() else Unsat
                        if attempt = 0 && answer = Unsat then feasible <- false
                        let names = unknowns |> Seq.map fst |> List.ofSeq
                        // no model (z3 out of time, or its answer cut short): no input from this try
                        let values = if answer = Unsat then [] else z3.Values names
                        if answer <> Unsat && values.Length = names.Length then
                            let model =
                                List.zip (List.ofSeq unknowns) values
                                |> List.choose (fun ((c, t), x) -> valueOf t x |> Option.map (fun value -> c, value))
                                |> Map.ofList
                            let rec value (b: BVal) : Eval.Value option =
                                match b with
                                | BTerm c -> model.TryFind c
                                | BInt n -> Some(Eval.VInt n)
                                | BBool x -> Some(Eval.VBool x)
                                | BSeq l -> l |> List.map value |> (fun vs -> if List.forall Option.isSome vs then Some(Eval.VSeq(List.map Option.get vs)) else None)
                                | BTup l -> l |> List.map value |> (fun vs -> if List.forall Option.isSome vs then Some(Eval.VTuple(List.map Option.get vs)) else None)
                            let input = f.Params |> List.map (fun p -> value env.[p.Name])
                            if input |> List.forall Option.isSome then
                                let values = input |> List.map Option.get
                                if seen.Add(String.Join("|", values |> List.map Eval.valueText)) then found.Add values
                        z3.Pop()
            z3.SetTimeout z3.DefaultTimeout
            List.ofSeq found

    member private v.RunConcreteOnThisThread(f: TFn) =
        let ev = Eval.Evaluator(fns, true)
        let plain = Eval.Evaluator(fns)
        let rnd = Random 7
        let names = f.Params |> List.map (fun p -> p.Name)
        let zero = f.Params |> List.map (fun p -> zeroValue p.Ty)
        // (true: a constant of the program as a value, false: the others), with the work each kind may take
        let candidates =
            seq {
                yield false, zero
                // each constant of the program in each int parameter, the others zero
                for (k, p) in List.indexed f.Params do
                    match p.Ty with
                    | TyInt | TyNat | TyI32 | TyI64 ->
                        for c in constants do
                            if (p.Ty = TyInt || c.Sign >= 0) && (match boundsOf p.Ty with Some(lo, hi) -> lo <= c && c <= hi | None -> true) then
                                yield true, (zero |> List.mapi (fun i z -> if i = k then Eval.VInt c else z))
                    | _ -> ()
                for _ in 1 .. 4000 -> false, (f.Params |> List.map (fun p -> inputValue rnd constants p.Ty))
            }
        // A run is cut after this much work, and a function may spend this much in all (the review of
        // 0.5.0: a constant of 2147483647 as the size of a loop made the check last minutes). Counted in
        // statements and in work on collections, not in seconds: the same file gets the same verdict.
        ev.StepLimit <- 100000
        let constantWork = ref 600000
        let otherWork = ref 1400000
        let isConstant = ref false
        let define = definedParams f plain
        let run (input: Eval.Value list) =
            concreteTries <- concreteTries + 1
            let env = define (List.zip names input |> Map.ofList)
            let values = names |> List.map (fun n -> env.[n])
            if f.Requires |> List.forall (fun r -> plain.Holds(r, env) = Some true) then
                concreteRuns <- concreteRuns + 1
                ev.ResetSteps()
                try
                    try ev.Run(f, values) |> ignore with
                    | Eval.Violation(label, span) ->
                        if not (concrete.ContainsKey((label, span))) then
                            concrete.[(label, span)] <- List.zip names values |> List.map (fun (n, x) -> n, Eval.valueText x)
                    | Eval.CannotEvaluate _ -> ()
                finally
                    if isConstant.Value then constantWork.Value <- constantWork.Value - ev.Steps else otherWork.Value <- otherWork.Value - ev.Steps
        use e = candidates.GetEnumerator()
        let mutable go = true
        while go && concreteRuns < 200 && e.MoveNext() do
            let isConst, input = e.Current
            isConstant.Value <- isConst
            // the constants have spent their work: the next ones are skipped, the random inputs still run
            if not (isConst && constantWork.Value <= 0) then run input
            if otherWork.Value <= 0 then go <- false
        // few random inputs satisfy the requires: ask the solver for some
        if concreteRuns < 20 then
            for input in v.SolverInputs(f, rnd) do
                run input
        // the branches of f that no valid run took, for the messages (at most three)
        if concreteRuns > 0 then
            untaken <-
                ifSpans f
                |> List.collect (fun sp ->
                    [ for outcome in [ true; false ] do
                        if not (ev.Taken.Contains((sp, outcome))) then
                            yield "the 'if' at line " + string sp.Start.Line + " (condition " + (if outcome then "true" else "false") + ")" ])
                |> List.truncate 3

    /// Check one obligation on the current path, report it if it fails, then assume it.
    member v.Check(st: State, o: Obligation) : State =
        match concrete.TryGetValue((o.Label, o.Span)) with
        | true, cex ->
            v.Report(o, "refuted", "cannot prove: " + o.Label + ": it fails when the function runs on the inputs below", cex, evidence = "run")
            { st with Assume = o.Goal :: st.Assume }
        | _ when v.OverBudget ->
            skippedHere <- skippedHere + 1
            skipped <- skipped + 1
            { st with Assume = o.Goal :: st.Assume }
        | _ ->
        z3.Push()
        for a in List.rev st.Assume do
            z3.Send("(assert " + a + ")")
        z3.Send("(assert (not " + o.Goal + "))")
        // an obligation about integers and booleans only, with all its facts: the second process
        // first (the same problem, without the axioms); otherwise as a second try
        // A try again (a fresh solver, or the second process) only after a quick "unknown", not
        // after a timeout: a hard obligation would pay its time limit twice. Within the budget.
        let retryLimit (first: CheckResult) =
            match first, v.Remaining with
            | Unknown "timeout", _ -> None
            | _, Some r when r <= 0 -> None
            | _, Some r -> Some(min r z3.DefaultTimeout)
            | _, None -> Some z3.DefaultTimeout
        cutByBudget <- false
        beforeSolver (o.Label + ", solver, up to " + string ((min z3.DefaultTimeout (defaultArg v.Remaining Int32.MaxValue)) / 1000) + " s")
        let answer, isolatedCex =
            match v.Isolated(st, o, true) with
            | Some(r, cex, state) -> r, Some(cex, state)
            | None ->
                let first = v.BudgetedCheck(fun () -> z3.CheckBoth retryLimit)
                match first with
                | Unknown why when why <> "timeout" && not v.OverBudget ->
                    match v.Isolated(st, o, false) with
                    | Some(r, cex, state) -> r, Some(cex, state)
                    | None -> first, None
                | r -> r, None
        afterSolver ()
        match answer with
        | Unsat -> proved <- proved + 1
        | Unknown _ when cutByBudget || v.OverBudget ->
            skippedHere <- skippedHere + 1
            skipped <- skipped + 1
        | Sat when isolatedCex.IsSome -> v.ReportModel(o, fst isolatedCex.Value, snd isolatedCex.Value)
        // from the second process: no candidate model to read in the shared session
        | Unknown why when isolatedCex.IsSome ->
            let reason = if why = "timeout" then "timeout" else reasonText why
            v.Report(o, "inconclusive", "could not prove " + o.Label + (if why = "timeout" then v.TimeLimit() else "") + v.NoCounterexample(), [], reason = reason)
        | Sat -> v.ReportModel(o, v.CounterexampleValues(), v.State(st, z3, fun _ -> true))
        | Unknown "timeout" ->
            v.Report(o, "inconclusive", "could not prove " + o.Label + v.TimeLimit() + v.NoCounterexample(), [], reason = "timeout")
        | Unknown why ->
            // Quantifiers make Z3 incomplete: it stops with a candidate model it cannot confirm.
            // Shown as a *possible* counterexample: it often is the real one.
            let reason = reasonText why
            match v.Counterexample() with
            | [] -> v.Report(o, "inconclusive", "could not prove " + o.Label + v.NoCounterexample(), [], reason = reason)
            | cex ->
                v.Report(o, "inconclusive", "cannot prove: " + o.Label + " (possible counterexample, not confirmed by the solver)", cex,
                         reason = reason, evidence = "unconfirmed")
        z3.Pop()
        { st with Assume = o.Goal :: st.Assume }

    /// What the concrete runs say when the solver fails without a counterexample: facts only.
    /// No counterexample on small inputs does not show that the property holds (a bug at
    /// n == 1000, an input that a quantified requires makes rare), and an agent told "it may
    /// hold" adds asserts to prove a false property (external counter-review).
    /// " within the limit of --timeout 10 (...)": the limit an obligation had (--timeout, or 'timeout' in quod mcp).
    /// It counts operations; the time itself is cut 16 times later (Smt.fs), so both are said.
    member _.TimeLimit() =
        let ms = int64 z3.DefaultTimeout
        " within the limit of --timeout " + string (ms / 1000L) + " (a count of solver operations: about " + string (ms / 1000L)
        + " s a try as a rule, " + string (ms * 16L / 1000L) + " s at most)"

    member _.NoCounterexample() =
        if concreteTries = 0 then ""
        elif concreteRuns = 0 then
            " (the function was not run: none of the " + string concreteTries
            + " small inputs tried satisfies its requires, so there is no counterexample either way)"
        else
            " (no counterexample in " + string concreteRuns + " runs of the function on small inputs that satisfy its requires"
            + (if concreteRuns < 200 then ", out of " + string concreteTries + " tried" else "")
            + (if untaken.IsEmpty then "" else "; no run took " + String.Join(", ", untaken))
            + ": a bug may need other inputs; if the property holds, the proof needs a hint, an assert or a lemma; "
            + "in a long body, moving part of it into a function with a contract often helps more: see 'Hints and lemmas' in quod reference)"

    /// The value of a term in the current model, as a Quod value. Sequences are axiomatized,
    /// so a sequence is read through its length and its elements (at most 50 of them).
    member v.ModelValue(term: string, t: Ty) : Eval.Value option =
        match t with
        | TySeq e ->
            match v.ModelValue("(" + seqOp "len" t + " " + term + ")", TyInt) with
            | Some(Eval.VInt n) when n.Sign >= 0 && n <= bigint 50 ->
                let items = [ for i in 0 .. int n - 1 -> v.ModelValue("(" + seqOp "nth" t + " " + term + " " + string i + ")", e) ]
                if items |> List.forall Option.isSome then Some(Eval.VSeq(items |> List.map Option.get)) else None
            | _ -> None
        | TyData d ->
            let k =
                d.DataCases
                |> List.indexed
                |> List.tryFindIndex (fun (k, _) -> match z3.Values [ isCase d k term ] with [ Atom "true" ] -> true | _ -> false)
            match k with
            | None -> None
            | Some k ->
                let c = d.DataCases.[k]
                let parts = c.Fields |> List.mapi (fun i (_, ft) -> v.ModelValue("(" + selName d k i + " " + term + ")", ft))
                if parts |> List.forall Option.isSome then Some(Eval.VData(c.CaseName, parts |> List.map Option.get)) else None
        | TyTuple ts ->
            let parts = ts |> List.mapi (fun k ct -> v.ModelValue("(" + tupleName ts + "_" + string k + " " + term + ")", ct))
            if parts |> List.forall Option.isSome then Some(Eval.VTuple(parts |> List.map Option.get)) else None
        | _ ->
            match z3.Values [ term ] with
            | [ x ] -> valueOf t x
            | _ -> None

    /// The parameters' values in the current model (empty when there is none).
    member v.CounterexampleValues() : (string * Eval.Value) list =
        let ps = paramsOf.[current.Value.Fn.Name]
        let values = ps |> List.map (fun (sym, ty) -> v.ModelValue(sym, ty))
        if values |> List.exists Option.isNone then []
        else List.zip ps values |> List.map (fun ((sym, _), value) -> sym.Substring(0, sym.IndexOf '@'), value.Value)

    member v.Counterexample() : (string * string) list =
        v.CounterexampleValues() |> List.map (fun (n, x) -> n, Eval.valueText x)

    /// Run the function on the solver's model, checking every obligation: does it break this one?
    /// Some true: yes, a certain counterexample; Some false: the run breaks nothing here (the
    /// model is a state the code does not reach, e.g. allowed by an invariant too weak to prove the
    /// obligation); None: the run could not tell (the model misses a parameter the run needs, or
    /// cannot be evaluated). Parameters the obligation is not about take their zero value.
    member v.Replay(o: Obligation, model: (string * Eval.Value) list) : bool option =
        let f = current.Value.Fn
        let values =
            f.Params |> List.map (fun p -> match List.tryFind (fun (n, _) -> n = p.Name) model with Some(_, x) -> x | None -> zeroValue p.Ty)
        let plain = Eval.Evaluator(fns)
        let env = List.zip (f.Params |> List.map (fun p -> p.Name)) values |> Map.ofList
        let fits = List.forall2 (fun (p: TParam) x -> plain.Fits(p.Ty, x)) f.Params values
        if not fits || model.IsEmpty then None
        elif not (f.Requires |> List.forall (fun r -> plain.Holds(r, env) = Some true)) then None
        else
            let ev = Eval.Evaluator(fns, true)
            Eval.withBigStack (fun () ->
                try
                    ev.Run(f, values) |> ignore
                    Some false
                with
                | Eval.Violation(label, span) -> Some(label = o.Label && span = o.Span)
                | Eval.CannotEvaluate _ -> None)

    /// A model of the negated obligation, confirmed by running the function on it (test of 0.1.2:
    /// the agent had to run quod_run itself to know whether the counterexample was real).
    member v.ReportModel(o: Obligation, model: (string * Eval.Value) list, state: (string * string) list) =
        let text = model |> List.map (fun (n, x) -> n, Eval.valueText x)
        match v.Replay(o, model) with
        | Some true ->
            v.Report(o, "refuted", "cannot prove: " + o.Label + ": it fails when the function runs on the inputs below", text, evidence = "run")
        | Some false ->
            v.Report(o, "inconclusive",
                     "cannot prove: " + o.Label + ". The solver's counterexample below does not break it when the function runs on these inputs: "
                     + "the property may hold, and the proof needs a stronger invariant, an assert or a lemma"
                     + (if state.IsEmpty then ""
                        else ". The solver assumed " + (state |> List.map (fun (n, x) -> n + " = " + x) |> String.concat ", ")
                             + " here, a state no run reaches: the invariant must rule it out"),
                     text, evidence = "unconfirmed")
        | None -> v.Report(o, "refuted", "cannot prove: " + o.Label, text, evidence = "solver")

    member v.Report(o: Obligation, status: string, message: string, cex: (string * string) list, ?reason: string, ?evidence: string) =
        diags.Add
            { File = file; Span = o.Span; Kind = "proof"; Status = status; Severity = Error
              Fn = Some current.Value.Fn.Name; Property = Some o.Label; Counterexample = cex
              Reason = reason; Evidence = (if cex.IsEmpty then None else evidence)
              Message = message + (if status = "inconclusive" && hasPositiveExists o.Goal then existsHint else "") }

    /// Translate e on the current path: check its obligations, assume its facts.
    member v.Eval(st: State, e: TExpr) : State * string =
        let out = Collector()
        let term = v.Expr(e, st.Env, [], out)
        let mutable s = { st with Assume = List.rev (List.ofSeq out.Facts) @ st.Assume }
        for o in out.Obs do
            s <- v.Check(s, o)
        s, term

    /// Prove a boolean property (an assertion, an invariant, a postcondition) on the path.
    member v.Prove(st: State, e: TExpr, label: string, span: Span) : State =
        let s, term = v.Eval(st, e)
        v.Check(s, { Goal = term; Label = label; Span = span })

    member v.Assume(st: State, e: TExpr) : State =
        let s, term = v.Eval(st, e)
        { s with Assume = term :: s.Assume }

    member v.Ensures(st: State, f: TFn, resultTerm: string, span: Span) =
        let mutable s = { st with Env = st.Env.Add("result", resultTerm) }
        for (ens, k) in List.zip f.Ensures [ 1 .. f.Ensures.Length ] do
            s <- v.Prove(s, ens, "postcondition (ensures #" + string k + ")", span)
        for (p, k) in List.zip f.Properties [ 1 .. f.Properties.Length ] do
            s <- v.Prove(s, p, "property #" + string k, span)

    // --- statements ---------------------------------------------------------------------

    member v.Stmts(st: State, items: TStmt list, f: TFn, types: Dictionary<string, Ty>) : State =
        items |> List.fold (fun s item -> if s.Alive then v.Stmt(s, item, f, types) else s) st

    member v.Bind(st: State, name: string, t: Ty, term: string, types: Dictionary<string, Ty>) : State =
        let c = v.Const(name, t)
        types.[name] <- t
        { st with
            Env = st.Env.Add(name, c)
            Assume = (typeFacts v.FreshQ t c |> List.rev) @ (("(= " + c + " " + term + ")") :: st.Assume) }

    member v.Stmt(st: State, s: TStmt, f: TFn, types: Dictionary<string, Ty>) : State =
        match s.Kind with
        | SLet(_, name, t, value) ->
            let st, term = v.Eval(st, value)
            v.Bind(st, name, t, term, types)
        | SAssign(name, value) ->
            let st, term = v.Eval(st, value)
            v.Bind(st, name, types.[name], term, types)
        | SAssert e -> v.Prove(st, e, "assertion", s.Span)
        | SReturn e ->
            let st, term = v.Eval(st, e)
            v.Ensures(st, f, term, s.Span)
            { st with Alive = false }
        | SIf(c, thenB, elseB) ->
            let st, tc = v.Eval(st, c)
            let thenS = v.Stmts({ st with Assume = tc :: st.Assume }, thenB, f, types)
            let elseS = v.Stmts({ st with Assume = ("(not " + tc + ")") :: st.Assume }, elseB, f, types)
            v.Merge(st, tc, thenS, elseS, types)
        | SWhile(cond, invs, dec, body) -> v.Loop(st, s, cond, invs, dec, body, f, types)

    /// Join the two branches of an if: variables that differ get a new version defined by ite.
    member v.Merge(st: State, tc: string, a: State, b: State, types: Dictionary<string, Ty>) : State =
        match a.Alive, b.Alive with
        | false, false -> { st with Alive = false }
        | true, false -> { a with Env = st.Env |> Map.map (fun k _ -> a.Env.[k]) }
        | false, true -> { b with Env = st.Env |> Map.map (fun k _ -> b.Env.[k]) }
        | true, true ->
            let extra (x: State) = List.take (x.Assume.Length - st.Assume.Length) x.Assume
            let mutable assume =
                ("(=> (not " + tc + ") " + conj (extra b) + ")") :: ("(=> " + tc + " " + conj (extra a) + ")") :: st.Assume
            let mutable env = st.Env
            for KeyValue(name, _) in st.Env do
                let ta, tb = a.Env.[name], b.Env.[name]
                if ta <> tb then
                    let c = v.Const(name, types.[name])
                    assume <- ("(= " + c + " (ite " + tc + " " + ta + " " + tb + "))") :: assume
                    env <- env.Add(name, c)
            { Env = env; Assume = assume; Alive = true }

    /// A loop is replaced by its invariants: prove them on entry; forget (havoc) the variables
    /// the body assigns; prove that one arbitrary iteration preserves them and decreases the
    /// measure; continue after the loop knowing the invariants and the negated condition.
    member v.Loop(st: State, s: TStmt, cond: TExpr, invs: TExpr list, dec: TExpr, body: TStmt list,
                  f: TFn, types: Dictionary<string, Ty>) : State =
        let numbered = List.zip invs [ 1 .. invs.Length ]
        let mutable entry = st
        for (inv, k) in numbered do
            entry <- v.Prove(entry, inv, "invariant #" + string k + " `" + Printer.exprText (toSyntax inv) + "` holds on entry to the loop", inv.Span)
        let modified = assignedIn body |> List.filter st.Env.ContainsKey |> List.distinct
        let mutable loop = entry
        for name in modified do
            let c = v.Const(name, types.[name])
            loop <- { loop with Env = loop.Env.Add(name, c); Assume = (typeFacts v.FreshQ types.[name] c |> List.rev) @ loop.Assume }
        for (inv, _) in numbered do
            loop <- v.Assume(loop, inv)
        let constsIn (term: string) = constRx.Matches term |> Seq.map (fun m -> m.Value)
        let live = loop.Env |> Map.toSeq |> Seq.collect (snd >> constsIn) |> Set.ofSeq
        let paramNames = f.Params |> List.map (fun p -> p.Name) |> Set.ofList
        let roots =
            loop.Env |> Map.toSeq
            |> Seq.filter (fun (n, _) -> not (paramNames.Contains n) && not (List.contains n modified))
            |> Seq.collect (snd >> constsIn) |> Set.ofSeq
        loop <- { loop with Assume = relevantFacts live roots loop.Assume }
        // one arbitrary iteration
        let iter0, tc = v.Eval(loop, cond)
        let iter1 = { iter0 with Assume = tc :: iter0.Assume }
        let iter2, m0 = v.Eval(iter1, dec)
        let iter3 = v.Check(iter2, { Goal = "(>= " + m0 + " 0)"; Label = "loop measure (decreases) is >= 0"; Span = dec.Span })
        let finish = v.Stmts(iter3, body, f, types)
        if finish.Alive then
            let mutable e = finish
            for (inv, k) in numbered do
                e <- v.Prove(e, inv, "invariant #" + string k + " `" + Printer.exprText (toSyntax inv) + "` is preserved by the loop body", inv.Span)
            let e2, m1 = v.Eval(e, dec)
            v.Check(e2, { Goal = "(< " + m1 + " " + m0 + ")"; Label = "loop measure (decreases) gets smaller"; Span = dec.Span }) |> ignore
        // after the loop
        let afterS, tc2 = v.Eval(loop, cond)
        { afterS with Assume = ("(not " + tc2 + ")") :: afterS.Assume }

    // --- functions ----------------------------------------------------------------------

    member v.Function(f: TFn) =
        z3.Push()
        let types = Dictionary<string, Ty>()
        let mutable st = { Env = Map.empty; Assume = []; Alive = true }
        let ps = ResizeArray<string * Ty>()
        for p in f.Params do
            let c = v.Const(p.Name, p.Ty)
            types.[p.Name] <- p.Ty
            ps.Add(c, p.Ty)
            st <- { st with Env = st.Env.Add(p.Name, c); Assume = (typeFacts v.FreshQ p.Ty c |> List.rev) @ st.Assume }
        paramsOf.[f.Name] <- List.ofSeq ps
        let checkDec = not (f.IsExprFn && f.IsRecursive) // expression functions: checked by Termination
        current <- Some { Fn = f; InitialMeasure = None; CheckDecreases = checkDec }
        v.RunConcrete f
        for r in f.Requires do
            st <- v.Assume(st, r) // its own obligations (well-formedness) are checked by Eval
        // Under an impossible precondition everything is "proved": reject it explicitly, or a
        // `requires false` would make any function verify (and look complete).
        if not f.Requires.IsEmpty && not v.OverBudget then
            z3.Push()
            for a in List.rev st.Assume do
                z3.Send("(assert " + a + ")")
            // A contradiction is found fast; finding a model of quantified requires can take
            // long and proves nothing either way, so this check gets a short time limit.
            z3.SetTimeout(min 1000 z3.DefaultTimeout)
            let answer = z3.Check()
            z3.SetTimeout z3.DefaultTimeout
            match answer with
            | Unsat ->
                diags.Add
                    { File = file; Span = f.Span; Kind = "proof"; Status = "error"; Severity = Error
                      Fn = Some f.Name; Property = Some "precondition is satisfiable"; Counterexample = []
                      Reason = None; Evidence = None; Message = "the 'requires' clauses can never all hold, so this function could never be called and every proof about it would be empty" }
            | _ -> ()
            z3.Pop()
        let measure =
            f.Decreases |> Option.map (fun d ->
                let s2, m = v.Eval(st, d)
                st <- s2
                m)
        current <- Some { Fn = f; InitialMeasure = measure; CheckDecreases = checkDec }
        match f.Body with
        | TExprBody e ->
            let s2, term = v.Eval(st, e)
            v.Ensures(s2, f, term, e.Span)
        | TStmtBody items -> v.Stmts(st, items, f, types) |> ignore
        v.ReportSkipped f
        current <- None
        concrete.Clear()
        concreteRuns <- 0
        z3.Pop()

    /// Declarations shared by all functions: tuple datatypes, statement functions (known by
    /// their contract only), and expression functions (known by their definition).
    member v.Prelude() =
        let tuples = ResizeArray<Ty list>()
        let elems = ResizeArray<Ty>()
        let maps = ResizeArray<Ty * Ty>()
        let sets = ResizeArray<Ty>()
        let sorteds = ResizeArray<Ty>()
        let datas = ResizeArray<DataDecl>()
        // tuples and data types can hold each other: each is declared after what it holds
        let ordered = ResizeArray<Choice<Ty list, DataDecl>>()
        let rec visit (t: Ty) =
            match t with
            | TySeq e ->
                visit e
                if not (elems |> Seq.exists (fun x -> tySig x = tySig e)) then elems.Add e
            | TySet e ->
                visit e
                if not (sets |> Seq.exists (fun x -> tySig x = tySig e)) then sets.Add e
            | TyMap(k, x) ->
                visit k
                visit x
                visit (TySet k)
                if not (maps |> Seq.exists (fun (a, b) -> tySig a = tySig k && tySig b = tySig x)) then maps.Add((k, x))
            | TyTuple ts ->
                List.iter visit ts
                let key = ts |> List.map tySig
                if not (tuples |> Seq.exists (fun x -> (x |> List.map tySig) = key)) then
                    tuples.Add ts
                    ordered.Add(Choice1Of2 ts)
            | TyData d ->
                // known before its fields are visited: a type that holds itself is visited once
                if not (datas |> Seq.exists (fun x -> x.DataName = d.DataName)) then
                    datas.Add d
                    for c in d.DataCases do
                        for _, ft in c.Fields do visit ft
                    ordered.Add(Choice2Of2 d)
            | _ -> ()
        // the data types whose size is a measure (`decreases t`)
        let sized = ResizeArray<Ty>()
        let rec visitE (e: TExpr) =
            visit e.Ty
            match e.Kind with
            | ECol(Sorted, [ s ]) ->
                visitE s
                match s.Ty with
                | TySet el -> if not (sorteds |> Seq.exists (fun x -> tySig x = tySig el)) then sorteds.Add el
                | _ -> ()
            | ECol(Size, [ x ]) ->
                visitE x
                if not (sized |> Seq.exists (fun t -> tySig t = tySig x.Ty)) then sized.Add x.Ty
            | EConcat _ when (literalChars e).IsSome -> visitE { e with Kind = ESeq (literalChars e).Value }
            | ESeq _ when (longLiteral e).IsSome ->
                let key, chars = (longLiteral e).Value
                if not (literals.ContainsKey key) then literals.[key] <- ("lit." + string literals.Count, chars)
            | ESeq xs | ETuple xs | ECall(_, xs) | ECons(_, xs) | ECol(_, xs) -> List.iter visitE xs
            | EQuantIn(_, _, a, b) -> visitE a; visitE b
            | EMatch(a, arms) -> visitE a; arms |> List.iter (fun (_, _, b) -> visitE b)
            | EField(a, _, _) -> visitE a
            | EIndex(a, b) | EArith(_, a, b) | EConcat(a, b) | ECmp(_, a, b) | EEq(a, b) | ELogic(_, a, b) -> visitE a; visitE b
            | ESlice(a, b, c) -> visitE a; Option.iter visitE b; Option.iter visitE c
            | EProj(a, _) | ELen a | ENeg a | ENot a | EToNat a | EConvert a -> visitE a
            | EIf(a, b, c) | EQuant(_, _, a, b, c) -> visitE a; visitE b; visitE c
            | _ -> ()
        let rec visitS (s: TStmt) =
            match s.Kind with
            | SLet(_, _, t, e) -> visit t; visitE e
            | SAssign(_, e) | SAssert e | SReturn e -> visitE e
            | SIf(c, a, b) -> visitE c; List.iter visitS a; List.iter visitS b
            | SWhile(c, invs, d, b) -> visitE c; List.iter visitE invs; visitE d; List.iter visitS b
        for f in prog.Fns do
            visit f.Ret
            for p in f.Params do visit p.Ty
            f.Requires @ f.Ensures @ f.Properties @ Option.toList f.Decreases |> List.iter visitE
            match f.Body with
            | TExprBody e -> visitE e
            | TStmtBody ss -> List.iter visitS ss
        // before the tuples: a field of a tuple can be a sequence, and an element a tuple
        for e in elems do
            z3.Send("(declare-sort " + sortOf (TySeq e) + " 0)")
        for e in sets do
            z3.Send("(declare-sort " + sortOf (TySet e) + " 0)")
        for (k, x) in maps do
            z3.Send("(declare-sort " + sortOf (TyMap(k, x)) + " 0)")
        // a group of datatypes that hold each other (a tree and the tuples in its cases) is declared at once
        for group in datatypeGroups (List.ofSeq ordered) do
            let name item = match item with Choice1Of2 ts -> tupleName ts | Choice2Of2 d -> sortOf (TyData d)
            let constructors item =
                match item with
                | Choice1Of2 ts ->
                    let n = tupleName ts
                    let fields = ts |> List.mapi (fun k t -> "(" + n + "_" + string k + " " + sortOf t + ")") |> String.concat " "
                    "((mk_" + n + " " + fields + "))"
                | Choice2Of2 d ->
                    let cases =
                        d.DataCases
                        |> List.indexed
                        |> List.map (fun (k, c) ->
                            let fields = c.Fields |> List.mapi (fun i (_, ft) -> "(" + selName d k i + " " + sortOf ft + ")") |> String.concat " "
                            "(" + consName d k + (if fields = "" then "" else " " + fields) + ")")
                    "(" + String.Join(" ", cases) + ")"
            z3.Send("(declare-datatypes (" + String.Join(" ", group |> List.map (fun i -> "(" + name i + " 0)")) + ") ("
                    + String.Join(" ", group |> List.map constructors) + "))")
        for e in elems do
            for line in seqAxioms e do z3.Send line
        for KeyValue(_, (name, chars)) in literals do
            let ty = TySeq TyChar
            z3.Send("(declare-const " + name + " " + sortOf ty + ")")
            z3.Send("(assert (= (" + seqOp "len" ty + " " + name + ") " + string chars.Length + "))")
            chars |> List.iteri (fun i c -> z3.Send("(assert (= (" + seqOp "nth" ty + " " + name + " " + string i + ") " + intLit c + "))"))
        for e in sets do
            for line in setAxioms e do z3.Send line
        for (k, x) in maps do
            for line in mapAxioms k x do z3.Send line
        for el in sorteds do
            for line in sortedAxioms el do z3.Send line
        for line in invariantDefs (ordered |> Seq.choose (function Choice2Of2 d -> Some d | _ -> None) |> List.ofSeq) do z3.Send line
        for line in sizeAxioms (List.ofSeq sized) do z3.Send line
        // Every function is an SMT function symbol. A pure function returns the same result for
        // the same arguments, so this is sound even for statement functions, which callers know
        // through their contract only.
        for f in prog.Fns do
            z3.Send("(declare-fun " + fnSym f.Name + " (" + String.Join(" ", f.Params |> List.map (fun p -> sortOf p.Ty)) + ") " + sortOf f.Ret + ")")
    /// An expression function is also known by its definition, as an axiom guarded by its
    /// parameter types and requires, and triggered only when a call f(...) appears (as Dafny
    /// does). Z3's define-funs-rec unfolds recursive definitions eagerly and times out on simple
    /// facts (a factorial is >= 0); the triggered axiom answers in milliseconds. Only added for
    /// functions known to terminate: `f(xs) = xs[0] + f(xs)` would be a contradiction that
    /// makes every later proof vacuous.
    member v.Define(f: TFn) =
        let env = f.Params |> List.map (fun p -> p.Name, "p_" + p.Name) |> Map.ofList
        let body =
            match f.Body with
            | TExprBody e -> v.Expr(e, env, [], Collector())
            | TStmtBody _ -> failwith "internal"
        let silent = Collector()
        let guards =
            (f.Params |> List.collect (fun p -> typeFacts v.FreshQ p.Ty ("p_" + p.Name)))
            @ (f.Requires |> List.map (fun r -> v.Expr(r, env, [], silent)))
        let call = app (fnSym f.Name) (f.Params |> List.map (fun p -> "p_" + p.Name))
        let definition = "(=> " + conj guards + " (= " + call + " " + body + "))"
        if f.Params.IsEmpty then
            z3.Send("(assert " + definition + ")")
        else
            let binders = String.Join(" ", f.Params |> List.map (fun p -> "(p_" + p.Name + " " + sortOf p.Ty + ")"))
            z3.Send("(assert (forall (" + binders + ") (! " + definition + " :pattern (" + call + "))))")

    /// Check that a recursive expression function terminates, before its definition is known:
    /// only the "recursive call decreases" obligations of its body, under its requires.
    /// Returns true when they all hold.
    member v.Termination(f: TFn) : bool =
        let before = diags.Count
        z3.Push()
        let silent = Collector()
        let mutable env = Map.empty
        let mutable assume = []
        let ps = ResizeArray<string * Ty>()
        for p in f.Params do
            let c = v.Const(p.Name, p.Ty)
            ps.Add(c, p.Ty)
            env <- env.Add(p.Name, c)
            assume <- (typeFacts v.FreshQ p.Ty c |> List.rev) @ assume
        paramsOf.[f.Name] <- List.ofSeq ps
        for r in f.Requires do
            assume <- v.Expr(r, env, [], silent) :: assume
        let measure = f.Decreases |> Option.map (fun d -> v.Expr(d, env, [], silent))
        current <- Some { Fn = f; InitialMeasure = measure; CheckDecreases = true }
        v.RunConcrete f // a call that does not decrease (f(j - 0)) is found by running f
        let out = Collector()
        match f.Body with
        | TExprBody e -> v.Expr(e, env, [], out) |> ignore
        | TStmtBody _ -> ()
        let mutable st = { Env = env; Assume = List.rev (List.ofSeq out.Facts) @ List.rev (List.ofSeq silent.Facts) @ assume; Alive = true }
        for o in out.Obs |> Seq.filter (fun o -> o.Label.StartsWith "recursive call decreases") do
            st <- v.Check(st, o)
        // termination not proved for lack of time is not proved: the definition stays unknown
        // (a non-terminating definition would make every later proof vacuous)
        let unchecked = skippedHere > 0
        v.ReportSkipped f
        current <- None
        concrete.Clear()
        concreteRuns <- 0
        z3.Pop()
        diags.Count = before && not unchecked

    /// Completeness (pillar 5): can two different results satisfy the contract for the same
    /// valid input (or, with `loose`, two results that the declared relation does not allow)?
    /// unsat: determined. Otherwise the solver's candidate (input, r1, r2) is *evaluated* on
    /// concrete values: if the contract really accepts both, the function is underspecified
    /// (an error, with a certain witness); if not, the verdict is inconclusive (a warning).
    member v.Completeness(f: TFn) : bool =
        if v.OverBudget then
            diags.Add
                { File = file; Span = f.Span; Kind = "completeness"; Status = "not-attempted"; Severity = Warning
                  Fn = Some f.Name; Property = Some "the contract determines a unique result"; Counterexample = []
                  Reason = Some "budget"; Evidence = None
                  Message = "completeness not checked: the time budget of the check was used up (raise it with the budget argument of quod_check through MCP, --budget on the command line)" }
            false
        else
        z3.Push()
        let silent = Collector()
        let mutable env = Map.empty
        let mutable assume = []
        let ps = ResizeArray<string * Ty>()
        for p in f.Params do
            let c = v.Const(p.Name, p.Ty)
            ps.Add(c, p.Ty)
            env <- env.Add(p.Name, c)
            assume <- (typeFacts v.FreshQ p.Ty c |> List.rev) @ assume
        paramsOf.[f.Name] <- List.ofSeq ps
        current <- Some { Fn = f; InitialMeasure = None; CheckDecreases = false }
        for r in f.Requires do
            assume <- v.Expr(r, env, [], silent) :: assume
        let r1 = v.Const("result_a", f.Ret)
        let r2 = v.Const("result_b", f.Ret)
        assume <- (typeFacts v.FreshQ f.Ret r1 @ typeFacts v.FreshQ f.Ret r2 |> List.rev) @ assume
        // A loose relation that holds for any two values of the result type, without the ensures
        // (`loose (r1, r2) => true`), declares every result acceptable: the check below would then
        // prove nothing. A VerifBench agent wrote it to silence the check.
        match f.Loose with
        | Some l ->
            let rel = v.Expr(l.Relation, env.Add(l.Left, r1).Add(l.Right, r2), [], silent)
            z3.Push()
            for a in List.rev (List.ofSeq silent.Facts) @ List.rev assume do
                z3.Send("(assert " + a + ")")
            z3.Send("(assert (not " + rel + "))")
            z3.SetTimeout(min 1000 z3.DefaultTimeout)
            let total = z3.Check() = Unsat
            z3.SetTimeout z3.DefaultTimeout
            z3.Pop()
            // A relation whose every part concerns one result only (`a < len(xs) && b < len(xs)`)
            // relates nothing: it restates properties of each result, which the ensures already
            // give, so it accepts any two acceptable results as surely as `true` (first-user
            // test of 0.1.0). Testing it under the ensures would not do: any loose that passes
            // the completeness check holds under them, `(r1 == -1) == (r2 == -1)` included.
            let rec conjuncts (e: TExpr) =
                match e.Kind with
                | ELogic(OAnd, a, b) -> conjuncts a @ conjuncts b
                | _ -> [ e ]
            let relates (c: TExpr) = mentions l.Left c && mentions l.Right c
            let unrelated = not total && not (conjuncts l.Relation |> List.exists relates)
            // a function that is given a Clock, a Rand, a Net or a Process is loose because of what the host draws, reads or receives: its freedom
            // is real and total there, and no relation would say more (stdlib/rand.quod, stdlib/clock.quod)
            let fromHost = f.Params |> List.exists (fun p -> match p.Ty with TyData d -> d.DataName = "clock.Clock" || d.DataName = "rand.Rand" || d.DataName = "net.Net" || d.DataName = "process.Process" | _ -> false)
            if (total || unrelated) && not fromHost then
                diags.Add
                    { File = file; Span = f.Span; Kind = "completeness"; Status = "loose-accepts-all"; Severity = Warning
                      Fn = Some f.Name; Property = Some "the 'loose' relation restricts the results"
                      Counterexample = []
                      Reason = None; Evidence = None; Message =
                        (if total then "the 'loose' relation holds for any two results, whatever the ensures say"
                         else "the 'loose' relation does not relate the two results: each of its parts concerns one of them, so it accepts any two results the ensures accept")
                        + ": it declares every result acceptable, so the completeness check proves nothing. "
                        + "Say what two acceptable results have in common (for two indices of a maximum: xs[" + l.Left + "] == xs[" + l.Right + "]), or remove 'loose'" }
        | None -> ()
        for ens in f.Ensures do
            assume <- v.Expr(ens, env.Add("result", r1), [], silent) :: v.Expr(ens, env.Add("result", r2), [], silent) :: assume
        // An index result: the quantifiers of the ensures, instantiated at both results. "The
        // first maximum" (forall i in 0..result: xs[i] < xs[result]) is unique because each
        // result, as i, is below the other: the solver rarely picks these instances by itself
        // (first-user test of 0.1.0). Instances of what is assumed: nothing new is assumed.
        match f.Ret with
        | TyInt | TyNat ->
            // only where the result is an index (xs[result]) or a bound (0..result): elsewhere
            // (max_subarray: result is a sum) the instances are noise that hides the proof
            let rec indexed (e: TExpr) =
                match e.Kind with
                | EIndex(s, { Kind = EResult }) -> true
                | EIndex(a, b) | EConcat(a, b) | EArith(_, a, b) | ECmp(_, a, b) | EEq(a, b) | ELogic(_, a, b) -> indexed a || indexed b
                | ESlice(a, b, c) -> indexed a || Option.exists indexed b || Option.exists indexed c
                | EProj(a, _) | ELen a | ENeg a | ENot a | EToNat a | EConvert a -> indexed a
                | EIf(a, b, c) | EQuant(_, _, a, b, c) -> indexed a || indexed b || indexed c
                | EQuantIn(_, _, a, b) -> indexed a || indexed b
                | ESeq xs | ETuple xs | ECall(_, xs) | ECons(_, xs) | ECol(_, xs) -> List.exists indexed xs
                | EMatch(a, arms) -> indexed a || arms |> List.exists (fun (_, _, b) -> indexed b)
                | EField(a, _, _) -> indexed a
                | EInt _ | EBool _ | EVar _ | EResult -> false
            let isResult (e: TExpr) = match e.Kind with EResult | EToNat { Kind = EResult } -> true | _ -> false
            let rec foralls (e: TExpr) =
                match e.Kind with
                | ELogic(OAnd, a, b) -> foralls a @ foralls b
                | EQuant(Syntax.Forall, name, lo, hi, body) when indexed body || isResult lo || isResult hi -> [ name, lo, hi, body ]
                | _ -> []
            for ens in f.Ensures do
                for (name, lo, hi, body) in foralls ens do
                    for result in [ r1; r2 ] do
                        for at in [ r1; r2 ] do
                            let en = env.Add("result", result)
                            let l, h = v.Expr(lo, en, [], silent), v.Expr(hi, en, [], silent)
                            let b = v.Expr(body, en.Add(name, at), [], silent)
                            assume <- ("(=> (and (<= " + l + " " + at + ") (< " + at + " " + h + ")) " + b + ")") :: assume
        | _ -> ()
        let goal =
            match f.Loose with
            | Some l -> v.Expr(l.Relation, env.Add(l.Left, r1).Add(l.Right, r2), [], silent)
            | None ->
                match f.Ret with
                | TySeq _ -> "(" + seqOp "eq" f.Ret + " " + r1 + " " + r2 + ")"
                | TyMap _ | TySet _ -> "(" + colOp "eq" f.Ret + " " + r1 + " " + r2 + ")"
                | _ -> "(= " + r1 + " " + r2 + ")"
        for a in List.rev (List.ofSeq silent.Facts) @ List.rev assume do
            z3.Send("(assert " + a + ")")
        z3.Push()
        z3.Send("(assert (not " + goal + "))")
        let answer = v.BudgetedCheck z3.Check
        let candidate () =
            let terms = (ps |> List.ofSeq) @ [ r1, f.Ret; r2, f.Ret ]
            let parsed = terms |> List.map (fun (term, ty) -> v.ModelValue(term, ty))
            if parsed |> List.forall Option.isSome then Some(parsed |> List.map Option.get) else None
        let report (status: string) (severity: Severity) (message: string) (witness: (string * string) list) =
            diags.Add
                { File = file; Span = f.Span; Kind = "completeness"; Status = status; Severity = severity
                  Fn = Some f.Name; Property = Some "the contract determines a unique result"
                  Counterexample = witness; Reason = None; Evidence = None; Message = message }
        /// Evaluate a candidate (inputs, result a, result b) on concrete values: Some witness
        /// when the contract really accepts both results and they are what `pair` looks for.
        let confirmWith (pair: Map<string, Eval.Value> -> Eval.Value -> Eval.Value -> bool) (values: Eval.Value list) : (string * string) list option =
            let names = f.Params |> List.map (fun p -> p.Name)
            let inputs = List.zip names (List.take names.Length values)
            let a, b = values.[names.Length], values.[names.Length + 1]
            let ev = Eval.Evaluator(fns)
            let inEnv = Map.ofList inputs
            let holds e en = ev.Holds(e, en) = Some true
            let ok =
                List.forall2 (fun (p: TParam) (_, x) -> ev.Fits(p.Ty, x)) f.Params inputs
                && ev.Fits(f.Ret, a) && ev.Fits(f.Ret, b)
                && f.Requires |> List.forall (fun r -> holds r inEnv)
                && f.Ensures |> List.forall (fun e -> holds e (inEnv.Add("result", a)) && holds e (inEnv.Add("result", b)))
                && pair inEnv a b
            if ok then
                Some((inputs |> List.map (fun (n, x) -> n, Eval.valueText x))
                     @ [ "result_a", Eval.valueText a; "result_b", Eval.valueText b ])
            else None
        let confirm =
            confirmWith (fun inEnv a b ->
                let ev = Eval.Evaluator(fns)
                match f.Loose with
                | Some l -> ev.Holds(l.Relation, inEnv.Add(l.Left, a).Add(l.Right, b)) = Some false
                | None -> a <> b)
        let fromCandidate () = candidate () |> Option.bind confirm
        /// When Z3 gives no usable model (sequences are axiomatized: a formula with no concrete
        /// sequence term is often "unknown"), search concretely: small inputs that satisfy the
        /// requires, small candidate results (and the parameters of the result type), checked
        /// against the ensures by the evaluator. Two accepted results are a confirmed witness.
        let concreteWith (check: Eval.Value list -> (string * string) list option) : (string * string) list option =
            let rnd = Random 5
            let ev = Eval.Evaluator(fns)
            let mutable found = None
            let mutable tries = 0
            let mutable inputs = 0
            while found.IsNone && tries < 3000 && inputs < 60 do
                tries <- tries + 1
                let values = f.Params |> List.map (fun p -> randomValue rnd p.Ty)
                let env = List.zip (f.Params |> List.map (fun p -> p.Name)) values |> Map.ofList
                if f.Requires |> List.forall (fun r -> ev.Holds(r, env) = Some true) then
                    inputs <- inputs + 1
                    let sameType = List.zip f.Params values |> List.filter (fun (p, _) -> p.Ty = f.Ret) |> List.map snd
                    let accepted =
                        (sameType @ smallValues f.Ret)
                        |> List.distinct
                        |> List.filter (fun r -> ev.Fits(f.Ret, r) && f.Ensures |> List.forall (fun e -> ev.Holds(e, env.Add("result", r)) = Some true))
                    found <-
                        [ for a in accepted do for b in accepted -> a, b ]
                        |> List.tryPick (fun (a, b) -> if a = b then None else check (values @ [ a; b ]))
            found
        let concrete () = concreteWith confirm
        let witness =
            match answer with
            | Unsat -> None
            | _ ->
                match fromCandidate () with
                | Some w -> Some w
                | None ->
                    // The fast mode (no model-based quantifier instantiation) gives approximate
                    // candidates. Ask again with model search on, briefly: it finds exact models
                    // of sat formulas with quantifiers. The evaluator still confirms everything.
                    z3.Send "(set-option :smt.mbqi true)"
                    z3.SetTimeout(min 3000 z3.DefaultTimeout)
                    let second = z3.Check()
                    let w = match second with Unsat -> None | _ -> fromCandidate ()
                    z3.Send "(set-option :smt.mbqi false)"
                    z3.SetTimeout z3.DefaultTimeout
                    match w with
                    | Some _ -> w
                    | None -> Eval.withBigStack concrete
        let determined =
            match answer, witness with
            | Unsat, _ -> true
            | _, Some w ->
                let message =
                    match f.Loose with
                    | Some l ->
                        "the contract accepts two results that the 'loose' relation does not allow ("
                        + l.Left + " and " + l.Right + " below): strengthen the ensures clauses, or widen 'loose' if that freedom is intended"
                    | None ->
                        "the contract accepts two different results for the same input: add ensures clauses until "
                        + "only the intended result is allowed, or declare the freedom with 'loose'"
                report "underspecified" Error message w
                false
            | Unknown "timeout", None ->
                report "inconclusive" Warning ("completeness not decided" + v.TimeLimit() + " (the contract may well be complete)") []
                false
            | _, None ->
                report "inconclusive" Warning ("completeness not decided: the solver found neither two results the contract accepts nor a proof that they are equal (the contract may well be complete). "
                        + "Try to find two different results it accepts on a small input; if there are none, state the result more directly: "
                        + (match f.Ret with
                           | TyInt | TyNat | TyI32 | TyI64 -> "for an index, what holds before it and at it"
                           | TySeq _ -> "for a sequence or a string, its length and what each element is (a loop invariant that says so, or a function that builds it with a contract)"
                           | _ -> "say what each part of the result is, in terms of the inputs")) []
                false
        z3.Pop()
        // What a `loose` allows, shown rather than judged: any loose that passes holds under the
        // ensures, so no check tells a freedom that was meant from one that gives everything away
        // (review of 0.1.4: `ensures result >= 0`, `loose (a, b) => a + b >= 0`).
        if f.Loose.IsSome && not v.OverBudget then
            let accepted = confirmWith (fun _ a b -> a <> b)
            let same =
                match f.Ret with
                | TySeq _ -> "(" + seqOp "eq" f.Ret + " " + r1 + " " + r2 + ")"
                | TyMap _ | TySet _ -> "(" + colOp "eq" f.Ret + " " + r1 + " " + r2 + ")"
                | _ -> "(= " + r1 + " " + r2 + ")"
            // only an example in the summary: a search that fails spends all it is given (4 s of 5 to
            // check net.get), so it is given little
            let looseSearchMs = 300
            // small inputs first: the solver spends its whole time limit on most sequences (a
            // binary_search took 3 s more to check, mutant bench of 0.1.5)
            let found =
                match Eval.withBigStack (fun () -> concreteWith accepted) with
                | Some w -> Some w
                | None ->
                    z3.Push()
                    z3.Send("(assert (not " + same + "))")
                    z3.Send "(set-option :smt.mbqi true)"
                    z3.SetTimeout(min looseSearchMs z3.DefaultTimeout)
                    let w = match z3.Check() with Unsat -> None | _ -> candidate () |> Option.bind accepted
                    z3.Send "(set-option :smt.mbqi false)"
                    z3.SetTimeout z3.DefaultTimeout
                    z3.Pop()
                    w
            match found with
            | Some w ->
                diags.Add
                    { File = file; Span = f.Span; Kind = "loose"; Status = "witness"; Severity = Info
                      Fn = Some f.Name; Property = Some "the freedom that 'loose' declares"; Counterexample = w
                      Reason = None; Evidence = None
                      Message = "'loose' accepts these two different results for this input: check that this freedom is intended" }
            | None -> ()
        current <- None
        z3.Pop()
        determined

    /// `--require-contracts`: can two valid inputs differ on each parameter? A `requires` that fixes
    /// a parameter to one value, or a sequence to one length, reduces the function to a case, and the
    /// contract says little however true it is (review of 0.1.4: a `sort` with `requires len(xs) == 0`).
    /// Only a proof that they cannot differ is reported: a solver that gives up says nothing.
    member v.PinnedInputs(f: TFn) =
        let mentioned = f.Params |> List.filter (fun p -> f.Requires |> List.exists (mentions p.Name))
        if not mentioned.IsEmpty && not v.OverBudget then
            z3.Push()
            let silent = Collector()
            current <- Some { Fn = f; InitialMeasure = None; CheckDecreases = false }
            let instance (tag: string) =
                let consts = f.Params |> List.map (fun p -> p.Name, v.Const(p.Name + tag, p.Ty), p.Ty)
                paramsOf.[f.Name] <- consts |> List.map (fun (_, c, t) -> c, t)
                let env = consts |> List.map (fun (n, c, _) -> n, c) |> Map.ofList
                let facts = consts |> List.collect (fun (_, c, t) -> typeFacts v.FreshQ t c)
                let requires = f.Requires |> List.map (fun r -> v.Expr(r, env, [], silent))
                env, facts @ requires
            let a, factsA = instance "_a"
            let b, factsB = instance "_b"
            for fact in List.ofSeq silent.Facts @ factsA @ factsB do
                z3.Send("(assert " + fact + ")")
            z3.SetTimeout(min 2000 z3.DefaultTimeout)
            // requires that never hold have their own message
            if z3.Check() <> Unsat then
                for p in mentioned do
                    let differ =
                        match p.Ty with
                        | TySeq _ -> Some("(not (= (" + seqOp "len" p.Ty + " " + a.[p.Name] + ") (" + seqOp "len" p.Ty + " " + b.[p.Name] + ")))")
                        | TyInt | TyNat | TyBool | TyChar | TyI32 | TyI64 -> Some("(not (= " + a.[p.Name] + " " + b.[p.Name] + "))")
                        | _ -> None
                    match differ with
                    | Some d ->
                        z3.Push()
                        z3.Send("(assert " + d + ")")
                        let answer = z3.Check()
                        z3.Pop()
                        // a fixed length of 2 or more is a record, a colour or a date (review of 0.1.5)
                        let degenerate =
                            match p.Ty with
                            | TySeq _ when answer = Unsat ->
                                z3.Push()
                                z3.Send("(assert (<= (" + seqOp "len" p.Ty + " " + a.[p.Name] + ") 1))")
                                let small = z3.Check()
                                z3.Pop()
                                small <> Unsat
                            | _ -> answer = Unsat
                        if degenerate then
                            let what = match p.Ty with TySeq _ -> "a single length, 0 or 1, of " | _ -> "a single value of "
                            diags.Add
                                { File = file; Span = f.Span; Kind = "contract"; Status = "pinned-input"; Severity = Error
                                  Fn = Some f.Name; Property = Some "the requires leaves the inputs free"; Counterexample = []
                                  Reason = None; Evidence = None
                                  Message = "the requires allows " + what + p.Name + ", and --require-contracts asks for a contract about the function, not about one case: state only what the task guarantees" }
                    | None -> ()
                // the requires already gives the ensures for an argument returned as it is: a `sort`
                // of a list said to be sorted (review of 0.1.5). A declared freedom may allow it.
                if f.Loose.IsNone && not f.Ensures.IsEmpty then
                    for p in f.Params |> List.filter (fun p -> p.Ty = f.Ret || (p.Ty = TyNat && f.Ret = TyInt)) do
                        z3.Push()
                        let more = Collector()
                        let ensures = f.Ensures |> List.map (fun e -> v.Expr(e, a.Add("result", a.[p.Name]), [], more))
                        for fact in List.ofSeq more.Facts do
                            z3.Send("(assert " + fact + ")")
                        z3.Send("(assert (not (and true " + String.Join(" ", ensures) + ")))")
                        let answer = z3.Check()
                        z3.Pop()
                        if answer = Unsat then
                            diags.Add
                                { File = file; Span = f.Span; Kind = "contract"; Status = "returns-argument"; Severity = Error
                                  Fn = Some f.Name; Property = Some "the requires does not already give the ensures"; Counterexample = []
                                  Reason = None; Evidence = None
                                  Message = "the requires already guarantees the ensures for " + p.Name + " returned unchanged: the function has nothing to do. State only what the task guarantees, and what the result is" }
            z3.SetTimeout z3.DefaultTimeout
            current <- None
            z3.Pop()

type VerifyResult =
    { Diagnostics: Diagnostic list
      Proved: int
      /// Functions whose contract was proved to determine a unique result (or its loose relation)
      Determined: int
      /// Functions with at least one ensures clause (the ones the completeness check applies to)
      WithContract: int
      Lemmas: int
      /// Proof obligations not sent to the solver: the time budget was used up
      NotAttempted: int
      /// Of the proved ones, those proved by an earlier check, in imported modules that have not changed
      FromCache: int }

/// Verify every function of a well-typed program with one Z3 session:
/// 1. declarations; definitions of the non-recursive expression functions;
/// 2. termination of the recursive expression functions, without their definitions;
/// 3. definitions of those that terminate;
/// 4. every function, with all the definitions that are safe to know.
/// Within a time budget (seconds, 0: none), functions in the order of the file.
let rec verify (file: string) (prog: TProgram) (z3: Session) (budgetSeconds: int) : VerifyResult =
    verifyWith file prog z3 budgetSeconds false (fun _ _ _ -> ())

/// The same, telling `progress done total what` as it goes (`quod mcp` sends it on as MCP progress
/// notifications): when it starts and ends each function and each completeness check, and when a
/// try of the solver has run for a second (a quick one is not told). `done` grows at each call (MCP
/// asks it): k + 1 when the k-th step (0-based) ends, between k and k + 1 while it runs (test of
/// 0.1.2: notifications only at the end of each function told nothing during a long one).
/// `pinned`: also look for parameters that the requires fix (--require-contracts).
and verifyWith (file: string) (prog: TProgram) (z3: Session) (budgetSeconds: int) (pinned: bool) (progress: float -> int -> string -> unit) : VerifyResult =
    fst (verifyCached file prog z3 budgetSeconds pinned progress Set.empty Set.empty)

/// The same, without proving again the functions of `cached`: their proofs were made by an earlier check, on
/// the same text of their module and of the modules it imports (Pipeline keeps that cache). Their definitions
/// and contracts are still known to the other functions, a recursive one as terminating, and a contract of
/// theirs counts as determining its result. Also gives the proof obligations proved for each function
/// (its termination included), for the cache. The functions of `omitted` are neither proved nor counted
/// (`quod check --function` proves one function).
and verifyCached (file: string) (prog: TProgram) (z3: Session) (budgetSeconds: int) (pinned: bool) (progress: float -> int -> string -> unit) (cached: Set<string>) (omitted: Set<string>) : VerifyResult * Map<string, int> =
    let v = Verifier(file, prog, z3, budgetSeconds * 1000)
    let skip = Set.union cached omitted
    let provedBy = Collections.Generic.Dictionary<string, int>()
    let counted (f: TFn) (work: unit -> 'a) : 'a =
        let before = v.Proved
        let r = work ()
        provedBy.[f.Name] <- (match provedBy.TryGetValue f.Name with | true, n -> n | _ -> 0) + v.Proved - before
        r
    let mutable step = 0
    let mutable within = 0
    let mutable stepName = ""
    let clock = Diagnostics.Stopwatch.StartNew()
    let mutable lastTold = -1000L
    let mutable total = 0
    let gate = obj ()
    let tell (what: string) =
        lock gate (fun () ->
            within <- within + 1
            lastTold <- clock.ElapsedMilliseconds
            progress (float step + 1.0 - 1.0 / float (within + 1)) total what)
    let start (what: string) (name: string) =
        lock gate (fun () ->
            within <- 0
            stepName <- name)
        tell what
    let finish (what: string) =
        lock gate (fun () ->
            step <- step + 1
            lastTold <- clock.ElapsedMilliseconds
            progress (float step) total what)
    // a try of the solver still running after a second is told, once
    let mutable running: (string * int64) option = None
    v.BeforeSolver <- (fun what -> lock gate (fun () -> running <- Some(stepName + ": " + what, clock.ElapsedMilliseconds)))
    v.AfterSolver <- (fun () -> lock gate (fun () -> running <- None))
    use _watch =
        new Threading.Timer(
            (fun _ ->
                let due = lock gate (fun () ->
                    match running with
                    | Some(what, t) when clock.ElapsedMilliseconds - t >= 1000L ->
                        running <- None
                        Some what
                    | _ -> None)
                due |> Option.iter tell),
            null, 250, 250)
    z3.Init()
    v.Prelude()
    let exprFns = prog.Fns |> List.filter (fun f -> f.IsExprFn)
    for f in exprFns |> List.filter (fun f -> not f.IsRecursive) do
        v.Define f
    let recursive = exprFns |> List.filter (fun f -> f.IsRecursive)
    let terminating = recursive |> List.filter (fun f -> f.Decreases.IsSome && (skip.Contains f.Name || counted f (fun () -> v.Termination f)))
    for f in terminating do
        v.Define f
    let withContract = prog.Fns |> List.filter (fun f -> not f.Ensures.IsEmpty && not f.IsLemma && not (omitted.Contains f.Name))
    total <- (prog.Fns @ withContract |> List.filter (fun f -> not (skip.Contains f.Name))).Length
    for f in prog.Fns |> List.filter (fun f -> not (skip.Contains f.Name)) do
        start ("checking the obligations of " + f.Name) f.Name
        counted f (fun () -> v.Function f)
        finish ("checked the obligations of " + f.Name)
    v.Close()
    // a lemma has no result to determine: it is a proof, its ensures are what it proves
    let determined =
        withContract
        |> List.filter (fun f ->
            if cached.Contains f.Name then true
            else
                start ("checking the completeness of " + f.Name) f.Name
                let d = counted f (fun () -> v.Completeness f)
                finish ("checked the completeness of " + f.Name)
                d)
        // the counts are the program's: the standard library is checked with it, and not counted
        |> List.filter (fun f -> not (Modules.isStandard f.Name))
        |> List.length
    if pinned then
        for f in prog.Fns |> List.filter (fun f -> not f.IsLemma && not (skip.Contains f.Name)) do
            v.PinnedInputs f
    { Diagnostics = v.Diagnostics; Proved = v.Proved; Determined = determined; WithContract = (withContract |> List.filter (fun f -> not (Modules.isStandard f.Name))).Length
      Lemmas = prog.Fns |> List.filter (fun f -> f.IsLemma && not (omitted.Contains f.Name)) |> List.length; NotAttempted = v.NotAttempted; FromCache = 0 },
    provedBy |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
