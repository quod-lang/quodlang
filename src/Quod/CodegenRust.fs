/// Rust backend: one Rust module per Quod file, from the typed representation of a *verified* program.
/// Proved contracts produce no code. The semantics are Quod's: Euclidean division, values that never
/// change (every value is owned or borrowed, never shared), and an `int` that is a checked `i64`.
///
/// How values move. A parameter of a type that is not `Copy` is borrowed (`&T`), so a call never copies
/// its arguments; a local is owned. An expression is written in one of three ways: owned (a value to
/// keep, cloned from a variable or an element), a place (indexed, read), or a reference (`&T`, given
/// to a call or compared). A local is changed in place where Quod rebuilds it (`r = r + [x]` is a
/// `push`): nothing else can see it, since nothing is shared.
module Quod.CodegenRust

open System
open System.Collections.Generic
open System.Text
open Quod.Typed

/// Rust keywords: a Quod name equal to one of them is written as a raw identifier, `r#type`, except the
/// few that cannot be raw.
let private keywords =
    set [ "as"; "break"; "const"; "continue"; "else"; "enum"; "extern"; "false"; "fn"; "for"; "if"; "impl"; "in"
          "let"; "loop"; "match"; "mod"; "move"; "mut"; "pub"; "ref"; "return"; "static"; "struct"; "trait"; "true"
          "type"; "unsafe"; "use"; "where"; "while"; "async"; "await"; "dyn"; "abstract"; "become"; "box"; "do"
          "final"; "macro"; "override"; "priv"; "typeof"; "unsized"; "virtual"; "yield"; "try"; "gen" ]

let private notRaw = set [ "self"; "Self"; "super"; "crate"; "_" ]

/// `__q` cannot end a Quod name that is not one of these.
let rsName (n: string) =
    if notRaw.Contains n || n.StartsWith "quod_" then n + "__q"
    elif keywords.Contains n then "r#" + n
    else n

/// The Rust items of the generated code that a type or a case of the program could hide.
let private stdNames = set [ "Vec"; "Box"; "BTreeMap"; "BTreeSet"; "String"; "Option"; "Some"; "None" ]

/// Values of these types are `Copy`: passed and kept as they are, never borrowed.
let private isCopy (t: Ty) =
    match t with
    | TyInt | TyNat | TyI32 | TyI64 | TyBool | TyChar | TyError -> true
    | _ -> false

/// The module being generated (None: the root file) and the Rust module of the root file. Per thread: tests
/// generate in parallel.
let private place = new Threading.ThreadLocal<string option * string>(fun () -> (None, ""))

/// The Rust path of an item of Quod module m (None: the root file), from the module being generated: its own
/// name, or through the parent of both, where every module of a program is declared side by side.
let private pathOf (m: string option) (name: string) =
    let current, root = place.Value
    if m = current then name else "super::" + rsName (defaultArg m root) + "::" + name

/// The name of a data type in Rust (a copy of a generic has its own: `Option_int`).
let private typeName (d: DataDecl) = pathOf (fst (Quod.Modules.split d.DataName)) (rsName (shortName d.DataName))

/// Does a value of type t hold a value of the data type `target` without a collection in between? Such a
/// field is boxed: a Rust type cannot hold itself by value.
let private holdsByValue (target: string) (t: Ty) =
    let rec go (seen: Set<string>) (t: Ty) =
        match t with
        | TyData d when d.DataName = target -> true
        | TyData d when seen.Contains d.DataName -> false
        | TyData d -> d.DataCases |> List.exists (fun c -> c.Fields |> List.exists (fun (_, ft) -> go (seen.Add d.DataName) ft))
        | TyTuple ts -> List.exists (go seen) ts
        | _ -> false
    go Set.empty t

/// A Rust literal for these Unicode scalar values, inside quotes of the given kind.
let private escaped (quote: char) (scalars: int list) =
    let one (v: int) =
        match v with
        | 92 -> "\\\\"
        | 10 -> "\\n"
        | 13 -> "\\r"
        | 9 -> "\\t"
        | _ when v = int quote -> "\\" + string quote
        | _ when v < 32 || v = 127 -> "\\u{" + v.ToString "x" + "}"
        | _ -> Char.ConvertFromUtf32 v
    scalars |> List.map one |> String.concat ""

/// The runtime of every generated module: the operations whose Rust form is not one expression.
let private runtime =
    """
/// What Quod's semantics need that Rust does not write in one expression.
#[allow(dead_code)]
mod quod_rt {
    use std::collections::{BTreeMap, BTreeSet};

    const OVERFLOW: &str = "Quod int overflow: the value does not fit in 64 bits (build with --int big)";

    #[inline] pub fn add(a: i64, b: i64) -> i64 { a.checked_add(b).expect(OVERFLOW) }
    #[inline] pub fn sub(a: i64, b: i64) -> i64 { a.checked_sub(b).expect(OVERFLOW) }
    #[inline] pub fn mul(a: i64, b: i64) -> i64 { a.checked_mul(b).expect(OVERFLOW) }
    #[inline] pub fn neg(a: i64) -> i64 { a.checked_neg().expect(OVERFLOW) }
    /// Euclidean, as in Quod: the remainder is never negative.
    #[inline] pub fn div(a: i64, b: i64) -> i64 { a.checked_div_euclid(b).expect(OVERFLOW) }
    #[inline] pub fn rem(a: i64, b: i64) -> i64 { a.checked_rem_euclid(b).expect(OVERFLOW) }

    pub fn concat<T: Clone>(a: &[T], b: &[T]) -> Vec<T> {
        let mut r = Vec::with_capacity(a.len() + b.len());
        r.extend_from_slice(a);
        r.extend_from_slice(b);
        r
    }
    pub fn slice<T: Clone>(a: &[T], lo: i64, hi: i64) -> Vec<T> { a[lo as usize..hi as usize].to_vec() }
    pub fn text(s: &str) -> Vec<char> { s.chars().collect() }

    /// Later entries win, as in Quod.
    pub fn map_of<K: Ord, V>(items: Vec<(K, V)>) -> BTreeMap<K, V> { items.into_iter().collect() }
    pub fn set_of<T: Ord>(items: Vec<T>) -> BTreeSet<T> { items.into_iter().collect() }
    pub fn put<K: Ord + Clone, V: Clone>(m: &BTreeMap<K, V>, k: K, v: V) -> BTreeMap<K, V> { let mut r = m.clone(); r.insert(k, v); r }
    pub fn map_remove<K: Ord + Clone, V: Clone>(m: &BTreeMap<K, V>, k: &K) -> BTreeMap<K, V> { let mut r = m.clone(); r.remove(k); r }
    pub fn set_add<T: Ord + Clone>(s: &BTreeSet<T>, x: T) -> BTreeSet<T> { let mut r = s.clone(); r.insert(x); r }
    pub fn set_remove<T: Ord + Clone>(s: &BTreeSet<T>, x: &T) -> BTreeSet<T> { let mut r = s.clone(); r.remove(x); r }
    pub fn keys<K: Ord + Clone, V>(m: &BTreeMap<K, V>) -> BTreeSet<K> { m.keys().cloned().collect() }
    pub fn union<T: Ord + Clone>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> BTreeSet<T> { a.union(b).cloned().collect() }
    pub fn inter<T: Ord + Clone>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> BTreeSet<T> { a.intersection(b).cloned().collect() }
    pub fn diff<T: Ord + Clone>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> BTreeSet<T> { a.difference(b).cloned().collect() }
    pub fn sorted<T: Ord + Clone>(s: &BTreeSet<T>) -> Vec<T> { s.iter().cloned().collect() }
}
"""

/// A code generator for one module.
type private Gen(std: bool) =
    let vec = if std then "Vec" else "::std::vec::Vec"
    let map = if std then "BTreeMap" else "::std::collections::BTreeMap"
    let set = if std then "BTreeSet" else "::std::collections::BTreeSet"
    let box = if std then "Box" else "::std::boxed::Box"
    /// The variables in scope that hold a reference (`&T`): the parameters and the names a match binds.
    let mutable refs: Set<string> = Set.empty
    let mutable counter = 0

    member _.Std = std
    member _.Vec = vec
    member _.Map = map
    member _.Set = set

    member g.Type(t: Ty) : string =
        match t with
        | TyInt | TyNat | TyI64 | TyError -> "i64"
        | TyI32 -> "i32"
        | TyBool -> "bool"
        | TyChar -> "char"
        | TySeq e -> vec + "<" + g.Type e + ">"
        | TyMap(k, v) -> map + "<" + g.Type k + ", " + g.Type v + ">"
        | TySet e -> set + "<" + g.Type e + ">"
        | TyTuple [ x ] -> "(" + g.Type x + ",)"
        | TyTuple ts -> "(" + (ts |> List.map g.Type |> String.concat ", ") + ")"
        | TyData d -> typeName d

    /// The type of a field of `d`, boxed when it holds d by value.
    member g.FieldType(d: DataDecl, t: Ty) =
        if holdsByValue d.DataName t then box + "<" + g.Type t + ">" else g.Type t

    member g.ParamType(t: Ty) = if isCopy t then g.Type t else "&" + g.Type t

    member _.Refs with get () = refs and set v = refs <- v

    member _.Fresh(prefix: string) =
        counter <- counter + 1
        "quod_" + prefix + string counter

    /// The value, owned.
    member g.Own(e: TExpr) : string =
        if isCopy e.Ty then g.Value e
        else
            match e.Kind with
            | EVar _ | EIndex _ | EProj _ | EField _ -> g.Place e + ".clone()"
            | _ -> g.Value e

    /// The value as a place to read: a variable, an element, a field; anything else is a temporary.
    member g.Place(e: TExpr) : string =
        match e.Kind with
        | EVar n -> rsName n
        | EIndex(s, i) -> g.Place s + "[" + g.Index i + "]"
        | EProj(t, k) -> g.Place t + "." + string k
        | EField(a, k, i) ->
            match a.Ty with
            | TyData d when d.IsStruct ->
                let fname, ft = d.DataCases.[k].Fields.[i]
                let field = g.Place a + "." + rsName fname
                if holdsByValue d.DataName ft then "(*" + field + ")" else field
            | TyData d ->
                // a field of a case of an enum (a tail call made a loop reads them so): the case is known
                let b = g.Fresh "f"
                let fname, ft = d.DataCases.[k].Fields.[i]
                let read = if holdsByValue d.DataName ft then "&**" + b else b
                "(match " + g.Ref a + " { " + typeName d + "::" + rsName (shortName d.DataCases.[k].CaseName) + " { "
                + rsName fname + ": " + b + ", .. } => " + read + ", _ => unreachable!() })"
            | _ -> failwith "a field of no data type"
        | _ -> "(" + g.Value e + ")"

    /// The value as a reference, `&T`.
    member g.Ref(e: TExpr) : string =
        match e.Kind with
        | EVar n when refs.Contains n -> rsName n
        | EVar n -> "&" + rsName n
        | EIndex _ | EProj _ | EField _ -> "&" + g.Place e
        | _ -> "&" + g.Own e

    /// An index, as Rust wants it.
    member g.Index(i: TExpr) : string = "(" + g.Value i + ") as usize"

    /// A string literal, or a string built from its characters.
    member _.Text(scalars: int list) = "quod_rt::text(\"" + escaped '"' scalars + "\")"

    /// The value of an expression; a variable or an element is read where it is (see Own).
    member g.Value(e: TExpr) : string =
        let own = g.Own
        let isInt = e.Ty = TyInt || e.Ty = TyNat
        match e.Kind with
        | EInt n when e.Ty = TyChar -> "'" + escaped ''' [ int n ] + "'"
        | EInt n ->
            if n < bigint Int64.MinValue || n > bigint Int64.MaxValue then
                failwith ("the literal " + n.ToString() + " does not fit in 64 bits: build with --int big (not yet for Rust)")
            elif n.Sign < 0 then "(" + n.ToString() + ")"
            else n.ToString()
        | EBool b -> if b then "true" else "false"
        | EVar n -> if refs.Contains n && isCopy e.Ty then "*" + rsName n else rsName n
        | EResult -> "quod_result"
        | ESeq xs when e.Ty = TySeq TyChar && not xs.IsEmpty && xs |> List.forall (fun x -> match x.Kind with EInt _ -> true | _ -> false) ->
            g.Text(xs |> List.map (fun x -> match x.Kind with EInt n -> int n | _ -> 0))
        | ESeq [] -> vec + "::new()"
        | ESeq xs -> "vec![" + (xs |> List.map own |> String.concat ", ") + "]"
        | ETuple [ x ] -> "(" + own x + ",)"
        | ETuple xs -> "(" + (xs |> List.map own |> String.concat ", ") + ")"
        | EIndex _ | EProj _ | EField _ -> g.Place e
        | ESlice(s, lo, hi) ->
            let r = g.Ref s
            "quod_rt::slice(" + r + ", " + (lo |> Option.map g.Value |> Option.defaultValue "0") + ", "
            + (hi |> Option.map g.Value |> Option.defaultValue ("(" + g.Place s + ".len() as i64)")) + ")"
        | ECons(k, xs) ->
            match e.Ty with
            | TyData d ->
                let c = d.DataCases.[k]
                let fields =
                    List.map2 (fun (fname: string, ft: Ty) (x: TExpr) ->
                        rsName fname + ": " + (if holdsByValue d.DataName ft then box + "::new(" + own x + ")" else own x)) c.Fields xs
                let head = if d.IsStruct then typeName d else typeName d + "::" + rsName (shortName c.CaseName)
                if fields.IsEmpty && not d.IsStruct then head else head + " { " + String.concat ", " fields + " }"
            | _ -> failwith "a value of no data type"
        | EMatch(s, arms) ->
            match s.Ty with
            | TyData d ->
                let arm (k: int, names: string list, body: TExpr) =
                    let c = d.DataCases.[k]
                    let saved = refs
                    let bound = List.zip names c.Fields |> List.filter (fun (n, _) -> n <> "_")
                    let pattern =
                        typeName d + "::" + rsName (shortName c.CaseName)
                        + (if bound.IsEmpty then (if c.Fields.IsEmpty then "" else " { .. }")
                           else " { " + (bound |> List.map (fun (n, (fname, _)) -> rsName fname + ": " + rsName n) |> String.concat ", ") + ", .. }")
                    // a Copy field is read, a boxed one seen through its box, the rest borrowed
                    let lets =
                        bound |> List.map (fun (n, (_, ft)) ->
                            if isCopy ft then "let " + rsName n + " = *" + rsName n + "; "
                            elif holdsByValue d.DataName ft then "let " + rsName n + ": &" + g.Type ft + " = &**" + rsName n + "; "
                            else "")
                    for n, (_, ft) in bound do
                        refs <- if isCopy ft then refs.Remove n else refs.Add n
                    let text = pattern + " => { " + String.concat "" lets + g.Own body + " }"
                    refs <- saved
                    text
                "(match " + g.Ref s + " { " + (arms |> List.map arm |> String.concat ", ") + " })"
            | _ -> failwith "a match on no data type"
        | ELen s -> "(" + g.Place s + ".len() as i64)"
        | ECol(op, args) -> g.Collection(op, args)
        | EQuantIn(q, v, col, body) ->
            let saved = refs
            let elem = match col.Ty with TySet t -> t | TyMap(k, _) -> k | _ -> TyError
            refs <- if isCopy elem then refs.Remove v else refs.Add v
            let binder = if isCopy elem then "&" + rsName v else rsName v
            let iter = match col.Ty with TyMap _ -> ".keys()" | _ -> ".iter()"
            let text = "(" + g.Place col + iter + (match q with Syntax.Forall -> ".all" | Syntax.Exists -> ".any") + "(|" + binder + "| " + g.Value body + "))"
            refs <- saved
            text
        | EQuant(q, v, lo, hi, body) ->
            let saved = refs
            refs <- refs.Remove v
            let text = "((" + g.Value lo + ")..(" + g.Value hi + "))" + (match q with Syntax.Forall -> ".all" | Syntax.Exists -> ".any") + "(|" + rsName v + "| " + g.Value body + ")"
            refs <- saved
            text
        | ECall(f, args) ->
            let m, short = Quod.Modules.split f
            pathOf (if m.IsNone then fst place.Value else m) ("quod_f_" + short) + "(" + (args |> List.map (fun a -> if isCopy a.Ty then g.Value a else g.Ref a) |> String.concat ", ") + ")"
        | ENeg x -> if isInt then "quod_rt::neg(" + g.Value x + ")" else "(-" + g.Value x + ")"
        | ENot x -> "(!" + g.Value x + ")"
        | EArith(op, a, b) ->
            let x, y = g.Value a, g.Value b
            if isInt then
                let f = match op with OAdd -> "add" | OSub -> "sub" | OMul -> "mul" | ODiv -> "div" | OMod -> "rem"
                "quod_rt::" + f + "(" + x + ", " + y + ")"
            else
                // a bounded type: the proof says it stays in bounds
                match op with
                | OAdd -> "(" + x + " + " + y + ")"
                | OSub -> "(" + x + " - " + y + ")"
                | OMul -> "(" + x + " * " + y + ")"
                | ODiv -> "(" + x + ").div_euclid(" + y + ")"
                | OMod -> "(" + x + ").rem_euclid(" + y + ")"
        | EConcat(a, b) -> "quod_rt::concat(" + g.Ref a + ", " + g.Ref b + ")"
        | ECmp(op, a, b) ->
            let o = match op with OLt -> " < " | OLe -> " <= " | OGt -> " > " | OGe -> " >= "
            if isCopy a.Ty then "(" + g.Value a + o + g.Value b + ")" else "(" + g.Ref a + o + g.Ref b + ")"
        | EEq(a, b) -> if isCopy a.Ty then "(" + g.Value a + " == " + g.Value b + ")" else "(" + g.Ref a + " == " + g.Ref b + ")"
        | ELogic(op, a, b) ->
            match op with
            | OAnd -> "(" + g.Value a + " && " + g.Value b + ")"
            | OOr -> "(" + g.Value a + " || " + g.Value b + ")"
            | OImplies -> "(!" + g.Value a + " || " + g.Value b + ")"
            | OIff -> "(" + g.Value a + " == " + g.Value b + ")"
        | EIf(c, a, b) -> "(if " + g.Value c + " { " + own a + " } else { " + own b + " })"
        | EToNat x -> g.Value x
        | EConvert x ->
            match e.Ty, x.Ty with
            | TyChar, _ -> "char::from_u32((" + g.Value x + ") as u32).unwrap()"
            | t, _ -> "((" + g.Value x + ") as " + g.Type t + ")"

    /// An operation on a map (a BTreeMap) or a set (a BTreeSet): each gives a new one.
    member g.Collection(op: ColOp, args: TExpr list) : string =
        match op, args with
        | MapOf, [ items ] -> "quod_rt::map_of(" + g.Own items + ")"
        | SetOf, [ items ] -> "quod_rt::set_of(" + g.Own items + ")"
        | Put, [ m; k; x ] -> "quod_rt::put(" + g.Ref m + ", " + g.Own k + ", " + g.Own x + ")"
        | MapRemove, [ m; k ] -> "quod_rt::map_remove(" + g.Ref m + ", " + g.Ref k + ")"
        | SetAdd, [ s; x ] -> "quod_rt::set_add(" + g.Ref s + ", " + g.Own x + ")"
        | SetRemove, [ s; x ] -> "quod_rt::set_remove(" + g.Ref s + ", " + g.Ref x + ")"
        | Keys, [ m ] -> "quod_rt::keys(" + g.Ref m + ")"
        | Sorted, [ s ] -> "quod_rt::sorted(" + g.Ref s + ")"
        | Has, [ c; k ] ->
            match c.Ty with
            | TyMap _ -> g.Place c + ".contains_key(" + g.Ref k + ")"
            | _ -> g.Place c + ".contains(" + g.Ref k + ")"
        | Get, [ m; k ] ->
            let read = g.Place m + "[" + g.Ref k + "]"
            match m.Ty with
            | TyMap(_, v) when not (isCopy v) -> read + ".clone()"
            | _ -> read
        | Union, [ a; b ] -> "quod_rt::union(" + g.Ref a + ", " + g.Ref b + ")"
        | Inter, [ a; b ] -> "quod_rt::inter(" + g.Ref a + ", " + g.Ref b + ")"
        | Diff, [ a; b ] -> "quod_rt::diff(" + g.Ref a + ", " + g.Ref b + ")"
        | Subset, [ a; b ] -> g.Place a + ".is_subset(" + g.Ref b + ")"
        | _ -> failwith "internal: an operation on a map or a set that does not fit"

    member g.Stmts(sb: StringBuilder, indent: string, items: TStmt list) =
        // lemma calls are proof steps: erased
        for s in items |> List.filter (fun s -> match s.Kind with SLet(_, n, _, _) -> not (isLemmaBinding n) | _ -> true) do
            g.Stmt(sb, indent, s)

    member g.Stmt(sb: StringBuilder, indent: string, s: TStmt) =
        let line (text: string) = sb.Append(indent).Append(text).Append('\n') |> ignore
        match s.Kind with
        // a local is its own: it changes in place where Quod builds a new value from it
        | SAssign(n, { Kind = EConcat({ Kind = EVar n2 }, tail) }) when n2 = n && not (refs.Contains n) ->
            match tail.Kind with
            | ESeq [ x ] -> line (rsName n + ".push(" + g.Own x + ");")
            | _ -> line (rsName n + ".extend(" + g.Own tail + ");")
        | SAssign(n, { Kind = ECol(Put, [ { Kind = EVar n2 }; k; x ]) }) when n2 = n && not (refs.Contains n) ->
            line (rsName n + ".insert(" + g.Own k + ", " + g.Own x + ");")
        | SAssign(n, { Kind = ECol(MapRemove, [ { Kind = EVar n2 }; k ]) }) when n2 = n && not (refs.Contains n) ->
            line (rsName n + ".remove(" + g.Ref k + ");")
        | SAssign(n, { Kind = ECol(SetAdd, [ { Kind = EVar n2 }; x ]) }) when n2 = n && not (refs.Contains n) ->
            line (rsName n + ".insert(" + g.Own x + ");")
        | SAssign(n, { Kind = ECol(SetRemove, [ { Kind = EVar n2 }; x ]) }) when n2 = n && not (refs.Contains n) ->
            line (rsName n + ".remove(" + g.Ref x + ");")
        | SLet(isMutable, n, t, v) ->
            let value = g.Own v
            refs <- refs.Remove n
            line ("let " + (if isMutable then "mut " else "") + rsName n + ": " + g.Type t + " = " + value + ";")
        | SAssign(n, v) -> line (rsName n + " = " + g.Own v + ";")
        | SIf(c, a, b) ->
            line ("if " + g.Value c + " {")
            let saved = refs
            g.Stmts(sb, indent + "    ", a)
            refs <- saved
            if not b.IsEmpty then
                line "} else {"
                g.Stmts(sb, indent + "    ", b)
                refs <- saved
            line "}"
        | SWhile(c, _, _, body) ->
            line (match c.Kind with EBool true -> "loop {" | _ -> "while " + g.Value c + " {")
            let saved = refs
            g.Stmts(sb, indent + "    ", body)
            refs <- saved
            line "}"
        | SAssert _ -> ()
        | SReturn e -> line ("return " + g.Own e + ";")

    /// The implementation, `quod_f_name`, which Quod code calls with proved arguments; and, for a public
    /// function, `name`, which checks what is cheap to check of its requires, then calls it.
    member g.Function(sb: StringBuilder, f: TFn, d: TFn) =
        let f = Codegen.tailToLoop f
        let assigned =
            let names = HashSet<string>()
            let rec walk (items: TStmt list) =
                for s in items do
                    match s.Kind with
                    | SAssign(n, _) -> names.Add n |> ignore
                    | SIf(_, a, b) -> walk a; walk b
                    | SWhile(_, _, _, b) -> walk b
                    | _ -> ()
            match f.Body with TStmtBody items -> walk items | TExprBody _ -> ()
            names
        let ps = f.Params |> List.map (fun p -> rsName p.Name + ": " + g.ParamType p.Ty) |> String.concat ", "
        let signature (name: string) = "fn " + name + "(" + ps + ") -> " + g.Type f.Ret
        if not f.IsPrivate then
            let doc = ResizeArray<string>()
            let boundary = d.Requires |> List.filter (fun r -> match r.Kind with EBool true -> false | _ -> true)
            let enforced, left = boundary |> List.partition Codegen.cheap
            for r in enforced do doc.Add("requires " + Printer.exprText (toSyntax r) + " (checked)")
            for r in left do doc.Add("NOT CHECKED, the caller's duty: requires " + Printer.exprText (toSyntax r))
            for p in d.Params |> List.filter (fun p -> Codegen.natInList p.Ty) do
                doc.Add("NOT CHECKED, the caller's duty: every integer of " + p.Name + " is >= 0")
            for e in d.Ensures do doc.Add("ensures " + Printer.exprText (toSyntax e))
            for e in d.Properties do doc.Add("property " + Printer.exprText (toSyntax e))
            if doc.Count > 0 then doc.Add("(proved by quod)")
            for line in doc do sb.Append("/// ").Append(line).Append('\n') |> ignore
            sb.Append("pub ").Append(signature (rsName f.Name)).Append(" {\n") |> ignore
            refs <- d.Params |> List.filter (fun p -> not (isCopy p.Ty)) |> List.map (fun p -> p.Name) |> Set.ofList
            // a Rust caller proves nothing: a `nat` is a requires the proofs rely on
            for p in d.Params do
                if p.Ty = TyNat then
                    sb.Append("    assert!(").Append(rsName p.Name).Append(" >= 0, \"").Append(f.Name + ": argument " + p.Name + " must be >= 0").Append("\");\n") |> ignore
            for r in enforced do
                sb.Append("    assert!(").Append(g.Value r).Append(", \"").Append((f.Name + ": requires " + Printer.exprText (toSyntax r)).Replace("\\", "\\\\").Replace("\"", "\\\"").Replace("{", "{{").Replace("}", "}}")).Append("\");\n") |> ignore
            sb.Append("    quod_f_").Append(f.Name).Append("(").Append(f.Params |> List.map (fun p -> rsName p.Name) |> String.concat ", ").Append(")\n}\n\n") |> ignore
        // the other modules of the program call it too
        sb.Append("pub(super) ").Append(signature ("quod_f_" + f.Name)).Append(" {\n") |> ignore
        refs <- f.Params |> List.filter (fun p -> not (isCopy p.Ty)) |> List.map (fun p -> p.Name) |> Set.ofList
        // a parameter the body changes (a tail call made a loop) becomes a local of its own
        for p in f.Params |> List.filter (fun p -> assigned.Contains p.Name) do
            let copy = if isCopy p.Ty then rsName p.Name else rsName p.Name + ".clone()"
            sb.Append("    let mut ").Append(rsName p.Name).Append(": ").Append(g.Type p.Ty).Append(" = ").Append(copy).Append(";\n") |> ignore
            refs <- refs.Remove p.Name
        match f.Body with
        | TExprBody e -> sb.Append("    ").Append(g.Own e).Append('\n') |> ignore
        | TStmtBody items ->
            g.Stmts(sb, "    ", items)
            // every path returned: Rust does not know it of a loop or of an if whose branches return
            match List.tryLast items with
            | Some { Kind = SReturn _ } -> ()
            | _ -> sb.Append("    unreachable!()\n") |> ignore
        sb.Append("}\n") |> ignore

/// Generate the Rust module of one Quod module (`m`, None for the root file, whose Rust module is `root`) from
/// its view (Codegen.moduleView). The modules of a program are declared side by side (`mod app; mod option;`).
/// Error when the program uses what the Rust backend does not have yet: capabilities, an integer literal past
/// 64 bits, runtime checks.
let generateIn (sourceFile: string) (prog: TProgram) (checks: Set<string>) (m: string option) (root: string) : Result<string, string> =
    if not checks.IsEmpty then Result.Error "the Rust backend does not check contracts at run time yet: prove the program, or build for Python or C#"
    else
    place.Value <- (m, root)
    try
        let declared =
            (prog.Types |> List.collect (fun d -> shortName d.DataName :: (d.DataCases |> List.map (fun c -> shortName c.CaseName))))
            @ (prog.Fns |> List.map (fun f -> f.Name))
            |> Set.ofList
        let g = Gen(Set.intersect declared stdNames |> Set.isEmpty)
        let sb = StringBuilder()
        sb.Append("// Generated by quod ").Append(Quod.Diagnostics.quodVersion).Append(" from ").Append(IO.Path.GetFileName sourceFile).Append(". Do not edit.\n")
          .Append("// Every contract below was proved; none is checked at run time.\n") |> ignore
        let lemmas = prog.Fns |> List.filter (fun f -> f.IsLemma) |> List.map (fun f -> f.Name)
        if not lemmas.IsEmpty then
            sb.Append("// Lemmas are proofs, not code, and are not generated: ").Append(String.Join(", ", lemmas)).Append("\n") |> ignore
        sb.Append("#![allow(unused, non_snake_case, non_camel_case_types, unused_parens, unreachable_code, clippy::all)]\n") |> ignore
        if g.Std && (prog.Fns |> List.exists (fun f -> f.Params |> List.exists (fun p -> holdsType (function TyMap _ | TySet _ -> true | _ -> false) p.Ty) || holdsType (function TyMap _ | TySet _ -> true | _ -> false) f.Ret)
           || prog.Types |> List.exists (fun d -> holdsType (function TyMap _ | TySet _ -> true | _ -> false) (TyData d))) then
            sb.Append("use std::collections::{BTreeMap, BTreeSet};\n") |> ignore
        sb.Append(runtime) |> ignore
        for d in prog.Types do
            sb.Append("\n#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]\n") |> ignore
            let fields (c: DataCase) (lead: string) =
                c.Fields |> List.map (fun (n, t) -> lead + rsName n + ": " + g.FieldType(d, t) + ",\n") |> String.concat ""
            if d.IsStruct then
                sb.Append("pub struct ").Append(typeName d).Append(" {\n").Append(fields d.DataCases.[0] "    pub ").Append("}\n") |> ignore
            else
                sb.Append("pub enum ").Append(typeName d).Append(" {\n") |> ignore
                // Quod orders two cases of an enum by their names: so does the derived Ord, in this order
                for c in d.DataCases |> List.sortWith (fun a b -> String.CompareOrdinal(a.CaseName, b.CaseName)) do
                    sb.Append("    ").Append(rsName (shortName c.CaseName)) |> ignore
                    if c.Fields.IsEmpty then sb.Append(",\n") |> ignore
                    else sb.Append(" {\n").Append(fields c "        ").Append("    },\n") |> ignore
                sb.Append("}\n") |> ignore
        for f in prog.Fns |> List.filter (fun f -> not f.IsLemma) do
            sb.Append("\n") |> ignore
            g.Function(sb, f, f)
        Ok(sb.ToString())
    with Failure why -> Result.Error why

/// The Rust module of a program of one file.
let generate (sourceFile: string) (prog: TProgram) (checks: Set<string>) : Result<string, string> =
    generateIn sourceFile prog checks None (IO.Path.GetFileNameWithoutExtension sourceFile)

/// The file the module is written to: `name.rs`.
let outputFile (sourceFile: string) = IO.Path.GetFileNameWithoutExtension sourceFile + ".rs"
