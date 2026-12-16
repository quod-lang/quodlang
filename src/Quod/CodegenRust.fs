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

/// Quod's int is exact at any size (--int big): a `quod_rt::Int`, not an i64. Per thread, as `place` below.
let private big = new Threading.ThreadLocal<bool>(fun () -> false)

/// Values of these types are `Copy`: passed and kept as they are, never borrowed.
let private isCopy (t: Ty) =
    match t with
    | TyInt | TyNat -> not big.Value
    | TyI32 | TyI64 | TyBool | TyChar | TyError -> true
    | _ -> false

/// Quod's int and nat, whatever their Rust type.
let private isInteger (t: Ty) = t = TyInt || t = TyNat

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

/// The runtime, in the module of the root file (the others use it from there): the operations whose Rust form
/// is not one expression.
let private runtimeHead =
    """
/// What Quod's semantics need that Rust does not write in one expression.
#[allow(dead_code)]
pub mod quod_rt {
    use std::collections::{BTreeMap, BTreeSet};
    use std::rc::Rc;
"""

/// Quod's int as a checked i64.
let private runtimeI64 =
    """
    const OVERFLOW: &str = "Quod int overflow: the value does not fit in 64 bits (build with --int big)";

    #[inline] pub fn add(a: i64, b: i64) -> i64 { a.checked_add(b).expect(OVERFLOW) }
    #[inline] pub fn sub(a: i64, b: i64) -> i64 { a.checked_sub(b).expect(OVERFLOW) }
    #[inline] pub fn mul(a: i64, b: i64) -> i64 { a.checked_mul(b).expect(OVERFLOW) }
    #[inline] pub fn neg(a: i64) -> i64 { a.checked_neg().expect(OVERFLOW) }
    /// Euclidean, as in Quod: the remainder is never negative.
    #[inline] pub fn div(a: i64, b: i64) -> i64 { a.checked_div_euclid(b).expect(OVERFLOW) }
    #[inline] pub fn rem(a: i64, b: i64) -> i64 { a.checked_rem_euclid(b).expect(OVERFLOW) }
"""

/// Quod's int exact at any size (--int big), without a crate: an i64 while the value fits, and past it a sign and
/// digits of 32 bits. A value has one form only (an i64 whenever it fits), so the derived equality and hash hold.
let private runtimeBig =
    """
    use std::cmp::Ordering;
    use std::fmt;

    #[derive(Clone, PartialEq, Eq, Hash)]
    pub enum Int {
        S(i64),
        /// negative?, magnitude (least significant digit first, no leading zero): never fits an i64
        B(bool, Vec<u32>),
    }

    fn mag_of(v: i64) -> (bool, Vec<u32>) {
        let mut m = v.unsigned_abs();
        let mut d = Vec::new();
        while m > 0 { d.push(m as u32); m >>= 32; }
        (v < 0, d)
    }
    fn make(neg: bool, mut d: Vec<u32>) -> Int {
        while d.last() == Some(&0) { d.pop(); }
        if d.len() <= 2 {
            let m = d.iter().rev().fold(0u64, |a, &x| (a << 32) | x as u64);
            if !neg && m <= i64::MAX as u64 { return Int::S(m as i64); }
            if neg && m <= 1u64 << 63 { return Int::S((m as i128).wrapping_neg() as i64); }
        }
        Int::B(neg, d)
    }
    fn parts(a: &Int) -> (bool, Vec<u32>) { match a { Int::S(v) => mag_of(*v), Int::B(n, d) => (*n, d.clone()) } }
    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering { a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev())) }
    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut r = Vec::with_capacity(a.len().max(b.len()) + 1);
        let mut carry = 0u64;
        for i in 0..a.len().max(b.len()) {
            let s = carry + *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64;
            r.push(s as u32);
            carry = s >> 32;
        }
        if carry > 0 { r.push(carry as u32); }
        r
    }
    /// a - b, with a >= b
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut r = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for i in 0..a.len() {
            let mut s = a[i] as i64 - *b.get(i).unwrap_or(&0) as i64 - borrow;
            borrow = if s < 0 { s += 1 << 32; 1 } else { 0 };
            r.push(s as u32);
        }
        while r.last() == Some(&0) { r.pop(); }
        r
    }
    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut r = vec![0u32; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &y) in b.iter().enumerate() {
                let t = r[i + j] as u64 + x as u64 * y as u64 + carry;
                r[i + j] = t as u32;
                carry = t >> 32;
            }
            let mut k = i + b.len();
            while carry > 0 { let t = r[k] as u64 + carry; r[k] = t as u32; carry = t >> 32; k += 1; }
        }
        while r.last() == Some(&0) { r.pop(); }
        r
    }
    /// Quotient and remainder of magnitudes, b not zero: one bit at a time, for the rare values past an i64.
    fn divmod_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        let mut q = vec![0u32; a.len()];
        let mut r: Vec<u32> = Vec::new();
        for i in (0..a.len() * 32).rev() {
            let mut carry = (a[i / 32] >> (i % 32)) & 1;
            for d in r.iter_mut() { let next = *d >> 31; *d = (*d << 1) | carry; carry = next; }
            if carry > 0 { r.push(carry); }
            if cmp_mag(&r, b) != Ordering::Less { r = sub_mag(&r, b); q[i / 32] |= 1 << (i % 32); }
        }
        while q.last() == Some(&0) { q.pop(); }
        (q, r)
    }
    fn add_parts(a: (bool, Vec<u32>), b: (bool, Vec<u32>)) -> Int {
        if a.0 == b.0 { make(a.0, add_mag(&a.1, &b.1)) }
        else if cmp_mag(&a.1, &b.1) != Ordering::Less { make(a.0, sub_mag(&a.1, &b.1)) }
        else { make(b.0, sub_mag(&b.1, &a.1)) }
    }

    impl Int {
        pub fn from(v: i64) -> Int { Int::S(v) }
        /// A literal past an i64.
        pub fn parse(s: &str) -> Int {
            let (neg, digits) = match s.strip_prefix('-') { Some(rest) => (true, rest), None => (false, s) };
            let mut m: Vec<u32> = Vec::new();
            for c in digits.chars() {
                m = add_mag(&mul_mag(&m, &[10]), &[c.to_digit(10).unwrap()]);
                while m.last() == Some(&0) { m.pop(); }
            }
            make(neg, m)
        }
        pub fn is_negative(&self) -> bool { match self { Int::S(v) => *v < 0, Int::B(n, _) => *n } }
        /// The value as an i64: proved to fit where it is asked.
        pub fn to_i64(&self) -> i64 { match self { Int::S(v) => *v, Int::B(..) => panic!("an int past 64 bits where a bounded integer is expected") } }
        pub fn to_usize(&self) -> usize { self.to_i64() as usize }
        /// lo, lo + 1, ..., hi - 1
        pub fn range(lo: &Int, hi: &Int) -> Range { Range { at: lo.clone(), end: hi.clone() } }
    }

    pub struct Range { at: Int, end: Int }
    impl Iterator for Range {
        type Item = Int;
        fn next(&mut self) -> Option<Int> {
            if self.at >= self.end { return None; }
            let v = self.at.clone();
            self.at = add(&v, &Int::S(1));
            Some(v)
        }
    }

    impl Ord for Int {
        fn cmp(&self, other: &Int) -> Ordering {
            if let (Int::S(x), Int::S(y)) = (self, other) { return x.cmp(y); }
            let (an, ad) = parts(self);
            let (bn, bd) = parts(other);
            match (an, bn) {
                (false, true) => Ordering::Greater,
                (true, false) => Ordering::Less,
                (false, false) => cmp_mag(&ad, &bd),
                (true, true) => cmp_mag(&bd, &ad),
            }
        }
    }
    impl PartialOrd for Int { fn partial_cmp(&self, other: &Int) -> Option<Ordering> { Some(self.cmp(other)) } }
    impl fmt::Debug for Int { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{}", self) } }

    impl fmt::Display for Int {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            match self {
                Int::S(v) => write!(f, "{}", v),
                Int::B(neg, d) => {
                    let mut m = d.clone();
                    let mut chunks = Vec::new();
                    while !m.is_empty() {
                        let mut rem = 0u64;
                        for x in m.iter_mut().rev() { let t = (rem << 32) | *x as u64; *x = (t / 1_000_000_000) as u32; rem = t % 1_000_000_000; }
                        while m.last() == Some(&0) { m.pop(); }
                        chunks.push(rem);
                    }
                    let mut s = if *neg { String::from("-") } else { String::new() };
                    s.push_str(&chunks.last().unwrap().to_string());
                    for c in chunks.iter().rev().skip(1) { s.push_str(&format!("{:09}", c)); }
                    write!(f, "{}", s)
                }
            }
        }
    }

    pub fn add(a: &Int, b: &Int) -> Int {
        if let (Int::S(x), Int::S(y)) = (a, b) { if let Some(v) = x.checked_add(*y) { return Int::S(v); } }
        add_parts(parts(a), parts(b))
    }
    pub fn sub(a: &Int, b: &Int) -> Int {
        if let (Int::S(x), Int::S(y)) = (a, b) { if let Some(v) = x.checked_sub(*y) { return Int::S(v); } }
        let (bn, bd) = parts(b);
        add_parts(parts(a), (!bn && !bd.is_empty(), bd))
    }
    pub fn mul(a: &Int, b: &Int) -> Int {
        if let (Int::S(x), Int::S(y)) = (a, b) { if let Some(v) = x.checked_mul(*y) { return Int::S(v); } }
        let (an, ad) = parts(a);
        let (bn, bd) = parts(b);
        make(an != bn, mul_mag(&ad, &bd))
    }
    pub fn neg(a: &Int) -> Int {
        if let Int::S(x) = a { if let Some(v) = x.checked_neg() { return Int::S(v); } }
        let (an, ad) = parts(a);
        make(!an && !ad.is_empty(), ad)
    }
    /// Euclidean, as in Quod: the remainder is never negative. b is not zero (proved).
    fn divmod(a: &Int, b: &Int) -> (Int, Int) {
        if let (Int::S(x), Int::S(y)) = (a, b) {
            if let (Some(q), Some(r)) = (x.checked_div_euclid(*y), x.checked_rem_euclid(*y)) { return (Int::S(q), Int::S(r)); }
        }
        let (an, ad) = parts(a);
        let (bn, bd) = parts(b);
        let (qm, rm) = divmod_mag(&ad, &bd);
        let q = make(an != bn, qm);
        let r = make(an, rm);
        if r.is_negative() {
            // r + |b|, and the quotient one step away from zero on b's side
            let abs_b = make(false, bd);
            if bn { (add(&q, &Int::S(1)), add(&r, &abs_b)) } else { (sub(&q, &Int::S(1)), add(&r, &abs_b)) }
        } else { (q, r) }
    }
    pub fn div(a: &Int, b: &Int) -> Int { divmod(a, b).0 }
    pub fn rem(a: &Int, b: &Int) -> Int { divmod(a, b).1 }
"""

/// The operations on sequences, maps and sets.
let private runtimeTail =
    """
    /// A sequence, a map and a set of Quod: shared until one is changed, so that a copy costs a pointer.
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Seq<T>(Rc<Vec<T>>);
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Map<K, V>(Rc<BTreeMap<K, V>>);
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Set<T>(Rc<BTreeSet<T>>);

    macro_rules! shared {
        ($name:ident<$($p:ident),*>, $inner:ty) => {
            impl<$($p),*> $name<$($p),*> {
                pub fn new() -> Self { $name(Rc::new(<$inner>::new())) }
            }
            impl<$($p),*> std::ops::Deref for $name<$($p),*> {
                type Target = $inner;
                fn deref(&self) -> &$inner { &self.0 }
            }
            /// A change copies it first when another holds it too.
            impl<$($p: Clone),*> std::ops::DerefMut for $name<$($p),*> {
                fn deref_mut(&mut self) -> &mut $inner { Rc::make_mut(&mut self.0) }
            }
            impl<$($p),*> From<$inner> for $name<$($p),*> {
                fn from(x: $inner) -> Self { $name(Rc::new(x)) }
            }
            impl<$($p: std::fmt::Debug),*> std::fmt::Debug for $name<$($p),*> {
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { self.0.fmt(f) }
            }
        };
    }
    shared!(Seq<T>, Vec<T>);
    shared!(Map<K, V>, BTreeMap<K, V>);
    shared!(Set<T>, BTreeSet<T>);
    impl<T> FromIterator<T> for Seq<T> {
        fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self { Seq(Rc::new(items.into_iter().collect())) }
    }
    impl<K: Ord, V> FromIterator<(K, V)> for Map<K, V> {
        fn from_iter<I: IntoIterator<Item = (K, V)>>(items: I) -> Self { Map(Rc::new(items.into_iter().collect())) }
    }
    impl<T: Ord> FromIterator<T> for Set<T> {
        fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self { Set(Rc::new(items.into_iter().collect())) }
    }
    impl<'a, T> IntoIterator for &'a Seq<T> {
        type Item = &'a T;
        type IntoIter = std::slice::Iter<'a, T>;
        fn into_iter(self) -> Self::IntoIter { self.0.iter() }
    }
    impl<T: Clone> IntoIterator for Seq<T> {
        type Item = T;
        type IntoIter = std::vec::IntoIter<T>;
        fn into_iter(self) -> Self::IntoIter { Rc::try_unwrap(self.0).unwrap_or_else(|v| (*v).clone()).into_iter() }
    }
    pub fn seq<T>(items: Vec<T>) -> Seq<T> { Seq(Rc::new(items)) }

    pub fn concat<T: Clone>(a: &[T], b: &[T]) -> Seq<T> {
        let mut r = Vec::with_capacity(a.len() + b.len());
        r.extend_from_slice(a);
        r.extend_from_slice(b);
        seq(r)
    }
    pub fn concat_in<T: Clone>(mut a: Seq<T>, b: &[T]) -> Seq<T> { a.extend_from_slice(b); a }
    pub fn slice<T: Clone>(a: &[T], lo: usize, hi: usize) -> Seq<T> { seq(a[lo..hi].to_vec()) }
    pub fn text(s: &str) -> Seq<char> { s.chars().collect() }

    /// Later entries win, as in Quod.
    pub fn map_of<K: Ord + Clone, V: Clone>(items: Seq<(K, V)>) -> Map<K, V> { items.iter().cloned().collect() }
    pub fn set_of<T: Ord + Clone>(items: Seq<T>) -> Set<T> { items.iter().cloned().collect() }
    pub fn put<K: Ord + Clone, V: Clone>(m: &Map<K, V>, k: K, v: V) -> Map<K, V> { let mut r = m.clone(); r.insert(k, v); r }
    pub fn map_remove<K: Ord + Clone, V: Clone>(m: &Map<K, V>, k: &K) -> Map<K, V> { let mut r = m.clone(); r.remove(k); r }
    /// The same, on a value the caller gives up: changed in place when nothing else holds it.
    pub fn put_in<K: Ord + Clone, V: Clone>(mut m: Map<K, V>, k: K, v: V) -> Map<K, V> { m.insert(k, v); m }
    pub fn map_remove_in<K: Ord + Clone, V: Clone>(mut m: Map<K, V>, k: &K) -> Map<K, V> { m.remove(k); m }
    pub fn set_add_in<T: Ord + Clone>(mut s: Set<T>, x: T) -> Set<T> { s.insert(x); s }
    pub fn set_remove_in<T: Ord + Clone>(mut s: Set<T>, x: &T) -> Set<T> { s.remove(x); s }
    pub fn set_add<T: Ord + Clone>(s: &Set<T>, x: T) -> Set<T> { let mut r = s.clone(); r.insert(x); r }
    pub fn set_remove<T: Ord + Clone>(s: &Set<T>, x: &T) -> Set<T> { let mut r = s.clone(); r.remove(x); r }
    pub fn keys<K: Ord + Clone, V>(m: &Map<K, V>) -> Set<K> { m.keys().cloned().collect() }
    pub fn union<T: Ord + Clone>(a: &Set<T>, b: &Set<T>) -> Set<T> { a.union(b).cloned().collect() }
    pub fn inter<T: Ord + Clone>(a: &Set<T>, b: &Set<T>) -> Set<T> { a.intersection(b).cloned().collect() }
    pub fn diff<T: Ord + Clone>(a: &Set<T>, b: &Set<T>) -> Set<T> { a.difference(b).cloned().collect() }
    pub fn sorted<T: Ord + Clone>(s: &Set<T>) -> Seq<T> { s.iter().cloned().collect() }
}
"""

/// A tail call made a loop passes each argument through a temporary: `let t = a; ... p = t;`. Where the
/// argument is the parameter itself, the two statements change nothing; in Rust they would make the
/// parameter a local of its own, copied whole at every call. They go.
let private dropSame (f: TFn) : TFn =
    let rec block (items: TStmt list) : TStmt list =
        let assigns p t = items |> List.exists (fun s -> match s.Kind with SAssign(x, { Kind = EVar y }) -> x = p && y = t | _ -> false)
        let lets t p = items |> List.exists (fun s -> match s.Kind with SLet(false, y, _, { Kind = EVar x }) -> y = t && x = p | _ -> false)
        items |> List.choose (fun s ->
            match s.Kind with
            | SLet(false, t, _, { Kind = EVar p }) when t.StartsWith "_quod_tail" && assigns p t -> None
            | SAssign(p, { Kind = EVar t }) when t.StartsWith "_quod_tail" && lets t p -> None
            | SIf(c, a, b) -> Some { s with Kind = SIf(c, block a, block b) }
            | SWhile(c, i, m, b) -> Some { s with Kind = SWhile(c, i, m, block b) }
            | _ -> Some s)
    match f.Body with
    | TStmtBody items -> { f with Body = TStmtBody(block items) }
    | TExprBody _ -> f

// ---------- what is read later: a local read for the last time is moved, not cloned ----------

let private children (e: TExpr) : TExpr list =
    match e.Kind with
    | EInt _ | EBool _ | EVar _ | EResult -> []
    | ESeq xs | ETuple xs | ECons(_, xs) | ECol(_, xs) | ECall(_, xs) -> xs
    | EIndex(a, b) | EConcat(a, b) | EArith(_, a, b) | ECmp(_, a, b) | EEq(a, b) | ELogic(_, a, b) -> [ a; b ]
    | ESlice(s, lo, hi) -> s :: Option.toList lo @ Option.toList hi
    | EProj(x, _) | EField(x, _, _) | ELen x | ENeg x | ENot x | EToNat x | EConvert x -> [ x ]
    | EQuantIn(_, _, c, b) -> [ c; b ]
    | EQuant(_, _, lo, hi, b) -> [ lo; hi; b ]
    | EIf(c, a, b) -> [ c; a; b ]
    | EMatch(x, arms) -> x :: (arms |> List.map (fun (_, _, b) -> b))

/// How many times an expression reads a name (a name bound inside it counts too: fewer moves, never a wrong one).
let rec private readCount (x: string) (e: TExpr) : int =
    match e.Kind with
    | EVar n -> if n = x then 1 else 0
    | _ -> children e |> List.sumBy (readCount x)

let rec private readsOf (e: TExpr) : Set<string> =
    match e.Kind with
    | EVar n -> Set.singleton n
    | _ -> children e |> List.fold (fun acc c -> Set.union acc (readsOf c)) Set.empty

/// The names a statement reads anywhere, its nested statements included.
let rec private stmtReads (s: TStmt) : Set<string> =
    match s.Kind with
    | SLet(_, _, _, v) | SAssign(_, v) | SAssert v | SReturn v -> readsOf v
    | SIf(c, a, b) -> Set.unionMany [ readsOf c; listReads a; listReads b ]
    | SWhile(c, invs, m, body) -> Set.unionMany [ readsOf c; Set.unionMany (List.map readsOf invs); readsOf m; listReads body ]

and private listReads (items: TStmt list) : Set<string> = items |> List.fold (fun acc s -> Set.union acc (stmtReads s)) Set.empty

/// The names whose value is read after the statements, given those read after them (`out`).
let rec private liveIn (items: TStmt list) (out: Set<string>) : Set<string> =
    List.foldBack liveStmt items out

and private liveStmt (s: TStmt) (out: Set<string>) : Set<string> =
    match s.Kind with
    | SLet(_, n, _, v) | SAssign(n, v) -> Set.union (Set.remove n out) (readsOf v)
    | SIf(c, a, b) -> Set.unionMany [ readsOf c; liveIn a out; liveIn b out ]
    | SWhile _ -> loopHead s out
    | SAssert e -> Set.union out (readsOf e)
    | SReturn e -> readsOf e

/// What is read from the head of a loop on: at most what the loop reads and what follows it; the body is
/// read once against that bound, which keeps every name the loop reads again (a fixpoint would be exact).
and private loopHead (s: TStmt) (out: Set<string>) : Set<string> =
    match s.Kind with
    | SWhile(c, invs, m, body) ->
        let bound = Set.union out (stmtReads s)
        Set.unionMany [ out; readsOf c; Set.unionMany (List.map readsOf invs); readsOf m; liveIn body bound ]
    | _ -> out

/// The names an expression reads once that are not read after it: moved where it owns them.
let private movable (e: TExpr) (after: Set<string>) : Set<string> =
    readsOf e |> Set.filter (fun x -> readCount x e = 1 && not (after.Contains x))

/// A code generator for one module.
type private Gen(std: bool, signatures: Map<string, Ty list>) =
    let vec = "quod_rt::Seq"
    let map = "quod_rt::Map"
    let set = "quod_rt::Set"
    // a field of a recursive type is shared, not boxed: a value is copied far more often than it is built,
    // and a copy of an Rc is a count (the interpreter of the compiler copies its trees at every step)
    let box = if std then "std::rc::Rc" else "::std::rc::Rc"
    /// The variables in scope that hold a reference (`&T`): the parameters and the names a match binds.
    let mutable refs: Set<string> = Set.empty
    /// The locals the expression being written reads for the last time, once: moved, not cloned.
    let mutable moves: Set<string> = Set.empty
    let mutable counter = 0
    /// The type of each variable in scope: an assignment converts its value to it.
    let mutable types: Map<string, Ty> = Map.empty
    /// The function being generated is checked at run time (--runtime-checks): its contracts, and what its proof
    /// would have kept in bounds.
    let mutable checking: TFn option = None

    member _.Std = std
    member _.Vec = vec
    member _.Map = map
    member _.Set = set

    member g.Type(t: Ty) : string =
        match t with
        | TyInt | TyNat when big.Value -> "quod_rt::Int"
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
    member _.Types with get () = types and set v = types <- v
    member _.Checking with get () = checking and set v = checking <- v

    /// A contract checked at run time: a panic that names the function, the property and the values.
    member g.Check(sb: StringBuilder, indent: string, e: TExpr, what: string, f: TFn) =
        let text = Printer.exprText (toSyntax e)
        // the model of a capability is not in the code: such a contract is the proofs' alone
        if [ "console.written("; "console.pending("; "files.contents("; "clock.last("; "net.sent("; "process.ran("; "process.started("; "process.sent(" ] |> List.exists text.Contains then
            sb.Append(indent).Append("// not checked: `").Append(text).Append("` reads the model of a capability\n") |> ignore
        else
        let shown =
            (f.Params |> List.filter (fun p -> not (holdsType (function TyData d -> List.contains d.DataName [ "console.Console"; "files.Files"; "clock.Clock"; "rand.Rand"; "net.Net"; "process.Process" ] | _ -> false) p.Ty)) |> List.map (fun p -> p.Name, rsName p.Name))
            @ (if what = "postcondition" then [ "result", "quod_result" ] else [])
        let message = f.Name + ": " + what + " `" + text + "` does not hold (not proved by quod: checked at run time)"
        let format = shown |> List.mapi (fun k (n, _) -> (if k = 0 then "; " else ", ") + n + " = {:?}") |> String.concat ""
        sb.Append(indent).Append("if !").Append(g.Place e).Append(" { panic!(\"{}").Append(format).Append("\", \"")
          .Append(escaped '"' [ for r in message.EnumerateRunes() -> r.Value ]).Append("\"")
          .Append(shown |> List.map (fun (_, v) -> ", " + v) |> String.concat "").Append("); }\n") |> ignore

    /// The value of e, owned, as a value of type t: Quod widens an integer where a wider one is expected
    /// (i32 to i64, a bounded integer to int) without a node; Rust does not.
    member g.As(e: TExpr, t: Ty) : string =
        if g.Type e.Ty = g.Type t then g.Own e
        else
            match e.Ty, t with
            | (TyI32 | TyI64), (TyInt | TyNat) when big.Value -> "quod_rt::Int::from((" + g.Value e + ") as i64)"
            | (TyI32 | TyI64 | TyInt | TyNat), (TyInt | TyNat | TyI64) -> "((" + g.Value e + ") as i64)"
            | _ -> g.Own e

    /// The same, as a reference.
    member g.RefAs(e: TExpr, t: Ty) : string = if g.Type e.Ty = g.Type t then g.Ref e else "&" + g.As(e, t)

    /// Two operands compared: as values of the same type.
    member g.Operands(a: TExpr, b: TExpr) : string * string =
        let common = if g.Type a.Ty = g.Type b.Ty then a.Ty elif isInteger a.Ty || isInteger b.Ty then TyInt else TyI64
        if isCopy common then g.As(a, common), g.As(b, common) else g.RefAs(a, common), g.RefAs(b, common)

    member _.Fresh(prefix: string) =
        counter <- counter + 1
        "quod_" + prefix + string counter

    /// A local read here for the last time: owned without a copy.
    member g.Moves(e: TExpr) : bool =
        match e.Kind with
        | EVar n -> moves.Contains n && not (refs.Contains n) && checking.IsNone
        | _ -> false

    /// The value can be had owned without a copy: a temporary, or a local read for the last time.
    member g.Ownable(e: TExpr) : bool =
        g.Moves e || (match e.Kind with EVar _ | EResult | EIndex _ | EProj _ | EField _ -> false | _ -> true)

    /// The value, owned.
    member g.Own(e: TExpr) : string =
        if isCopy e.Ty then g.Value e
        elif g.Moves e then g.Place e
        else
            match e.Kind with
            | EVar _ | EResult | EIndex _ | EProj _ | EField _ -> g.Place e + ".clone()"
            | _ -> g.Value e

    /// The value as a place to read: a variable, an element, a field; anything else is a temporary.
    member g.Place(e: TExpr) : string =
        match e.Kind with
        | EVar n -> rsName n
        | EResult -> "quod_result"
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
                let read = if holdsByValue d.DataName ft then "&**" + b elif isCopy ft then "*" + b else b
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
    member g.Index(i: TExpr) : string =
        if big.Value && isInteger i.Ty then g.Place i + ".to_usize()" else "(" + g.Value i + ") as usize"

    /// A string literal, or a string built from its characters.
    member _.Text(scalars: int list) = "quod_rt::text(\"" + escaped '"' scalars + "\")"

    /// The value of an expression; a variable or an element is read where it is (see Own).
    member g.Value(e: TExpr) : string =
        let own = g.Own
        let isInt = isInteger e.Ty
        match e.Kind with
        | EInt n when e.Ty = TyChar -> "'" + escaped ''' [ int n ] + "'"
        | EInt n ->
            let fits = n >= bigint Int64.MinValue && n <= bigint Int64.MaxValue
            if big.Value && isInt then
                if fits then "quod_rt::Int::from(" + n.ToString() + ")" else "quod_rt::Int::parse(\"" + n.ToString() + "\")"
            elif not fits then failwith ("the literal " + n.ToString() + " does not fit in 64 bits: build with --int big")
            elif n.Sign < 0 then "(" + n.ToString() + ")"
            else n.ToString()
        | EBool b -> if b then "true" else "false"
        | EVar n -> if refs.Contains n && isCopy e.Ty then "*" + rsName n else rsName n
        | EResult -> "quod_result"
        | ESeq xs when e.Ty = TySeq TyChar && not xs.IsEmpty && xs |> List.forall (fun x -> match x.Kind with EInt _ -> true | _ -> false) ->
            g.Text(xs |> List.map (fun x -> match x.Kind with EInt n -> int n | _ -> 0))
        | ESeq [] -> vec + "::new()"
        | ESeq xs ->
            let elem = match e.Ty with TySeq t -> t | _ -> TyError
            "quod_rt::seq(vec![" + (xs |> List.map (fun x -> g.As(x, elem)) |> String.concat ", ") + "])"
        | ETuple xs ->
            let ts = match e.Ty with TyTuple ts when ts.Length = xs.Length -> ts | _ -> xs |> List.map (fun x -> x.Ty)
            let parts = List.map2 (fun x t -> g.As(x, t)) xs ts
            if parts.Length = 1 then "(" + parts.Head + ",)" else "(" + String.concat ", " parts + ")"
        | EIndex _ | EProj _ | EField _ -> g.Place e
        | ESlice(s, lo, hi) ->
            let r = g.Ref s
            "quod_rt::slice(" + r + ", " + (lo |> Option.map g.Index |> Option.defaultValue "0") + ", "
            + (hi |> Option.map g.Index |> Option.defaultValue (g.Place s + ".len()")) + ")"
        | ECons(k, xs) ->
            match e.Ty with
            | TyData d ->
                let c = d.DataCases.[k]
                let fields =
                    List.map2 (fun (fname: string, ft: Ty) (x: TExpr) ->
                        let v = g.As(x, ft)
                        rsName fname + ": " + (if holdsByValue d.DataName ft then box + "::new(" + v + ")" else v)) c.Fields xs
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
                        // a struct is matched by its name alone
                        (if d.IsStruct then typeName d else typeName d + "::" + rsName (shortName c.CaseName))
                        + (if bound.IsEmpty then (if c.Fields.IsEmpty && not d.IsStruct then "" else " { .. }")
                           else " { " + (bound |> List.map (fun (n, (fname, _)) -> (if rsName fname = rsName n then "" else rsName fname + ": ") + rsName n) |> String.concat ", ") + ", .. }")
                    // a Copy field is read, a boxed one seen through its box, the rest borrowed
                    let lets =
                        bound |> List.map (fun (n, (_, ft)) ->
                            if isCopy ft then "let " + rsName n + " = *" + rsName n + "; "
                            elif holdsByValue d.DataName ft then "let " + rsName n + ": &" + g.Type ft + " = &**" + rsName n + "; "
                            else "")
                    let savedTypes = types
                    for n, (_, ft) in bound do
                        refs <- if isCopy ft then refs.Remove n else refs.Add n
                        types <- types.Add(n, ft)
                    let text = pattern + " => { " + String.concat "" lets + g.As(body, e.Ty) + " }"
                    refs <- saved
                    types <- savedTypes
                    text
                "(match " + g.Ref s + " { " + (arms |> List.map arm |> String.concat ", ") + " })"
            | _ -> failwith "a match on no data type"
        | ELen s when big.Value -> "quod_rt::Int::from(" + g.Place s + ".len() as i64)"
        | ELen s -> "(" + g.Place s + ".len() as i64)"
        | ECol(op, args) -> g.Collection(op, args)
        | EQuantIn(q, v, col, body) ->
            let saved, savedMoves = refs, moves
            moves <- Set.empty
            let elem = match col.Ty with TySet t -> t | TyMap(k, _) -> k | _ -> TyError
            refs <- if isCopy elem then refs.Remove v else refs.Add v
            let binder = if isCopy elem then "&" + rsName v else rsName v
            let iter = match col.Ty with TyMap _ -> ".keys()" | _ -> ".iter()"
            let text = "(" + g.Place col + iter + (match q with Syntax.Forall -> ".all" | Syntax.Exists -> ".any") + "(|" + binder + "| " + g.Value body + "))"
            refs <- saved
            moves <- savedMoves
            text
        | EQuant(q, v, lo, hi, body) ->
            let saved, savedMoves = refs, moves
            moves <- Set.empty
            refs <- refs.Remove v
            let range = if big.Value then "quod_rt::Int::range(" + g.RefAs(lo, TyInt) + ", " + g.RefAs(hi, TyInt) + ")" else "((" + g.As(lo, TyInt) + ")..(" + g.As(hi, TyInt) + "))"
            let text = range + (match q with Syntax.Forall -> ".all" | Syntax.Exists -> ".any") + "(|" + rsName v + "| " + g.Value body + ")"
            refs <- saved
            moves <- savedMoves
            text
        | ECall(f, args) ->
            let m, short = Quod.Modules.split f
            let owner = if m.IsNone then fst place.Value else m
            let full = match owner with Some o when m.IsNone -> o + "." + f | _ -> f
            let expected = match signatures.TryFind full with Some ts when ts.Length = args.Length -> ts | _ -> args |> List.map (fun a -> a.Ty)
            let passed = List.map2 (fun (a: TExpr) t -> if isCopy t then g.As(a, t) else g.RefAs(a, t)) args expected
            pathOf owner ("quod_f_" + short) + "(" + String.concat ", " passed + ")"
        | ENeg x when isInt && big.Value -> "quod_rt::neg(" + g.RefAs(x, e.Ty) + ")"
        | ENeg x when not isInt && checking.IsSome -> "(" + g.Value x + ").checked_neg().expect(\"" + g.Type e.Ty + " overflow (not proved by quod: checked at run time)\")"
        | ENeg x -> if isInt then "quod_rt::neg(" + g.As(x, e.Ty) + ")" else "(-" + g.Value x + ")"
        | ENot x -> "(!" + g.Value x + ")"
        | EArith(op, a, b) ->
            let x, y = (if isCopy e.Ty then g.As(a, e.Ty), g.As(b, e.Ty) else g.RefAs(a, e.Ty), g.RefAs(b, e.Ty))
            if isInt then
                let f = match op with OAdd -> "add" | OSub -> "sub" | OMul -> "mul" | ODiv -> "div" | OMod -> "rem"
                "quod_rt::" + f + "(" + x + ", " + y + ")"
            elif checking.IsSome then
                // not proved: Rust would wrap where Quod's type has no room
                let f = match op with OAdd -> "checked_add" | OSub -> "checked_sub" | OMul -> "checked_mul" | ODiv -> "checked_div_euclid" | OMod -> "checked_rem_euclid"
                "(" + x + ")." + f + "(" + y + ").expect(\"" + g.Type e.Ty + " overflow, or a division by zero (not proved by quod: checked at run time)\")"
            else
                // a bounded type: the proof says it stays in bounds
                match op with
                | OAdd -> "(" + x + " + " + y + ")"
                | OSub -> "(" + x + " - " + y + ")"
                | OMul -> "(" + x + " * " + y + ")"
                | ODiv -> "(" + x + ").div_euclid(" + y + ")"
                | OMod -> "(" + x + ").rem_euclid(" + y + ")"
        | EConcat(a, b) when g.Ownable a -> "quod_rt::concat_in(" + g.Own a + ", " + g.Ref b + ")"
        | EConcat(a, b) -> "quod_rt::concat(" + g.Ref a + ", " + g.Ref b + ")"
        | ECmp(op, a, b) ->
            let o = match op with OLt -> " < " | OLe -> " <= " | OGt -> " > " | OGe -> " >= "
            let x, y = g.Operands(a, b)
            "(" + x + o + y + ")"
        | EEq(a, b) ->
            let x, y = g.Operands(a, b)
            "(" + x + " == " + y + ")"
        | ELogic(op, a, b) ->
            match op with
            | OAnd -> "(" + g.Value a + " && " + g.Value b + ")"
            | OOr -> "(" + g.Value a + " || " + g.Value b + ")"
            | OImplies -> "(!" + g.Value a + " || " + g.Value b + ")"
            | OIff -> "(" + g.Value a + " == " + g.Value b + ")"
        | EIf(c, a, b) -> "(if " + g.Value c + " { " + g.As(a, e.Ty) + " } else { " + g.As(b, e.Ty) + " })"
        | EToNat x when checking.IsSome ->
            let test = if big.Value then "!quod_n.is_negative()" else "quod_n >= 0"
            "{ let quod_n = " + g.As(x, TyNat) + "; if !(" + test + ") { panic!(\"{:?} is not a nat (not proved by quod: checked at run time)\", quod_n) } quod_n }"
        | EToNat x -> g.As(x, TyNat)
        | EConvert x ->
            // the number, as a primitive (an Int proved to fit)
            let number = if big.Value && isInteger x.Ty then g.Place x + ".to_i64()" else "(" + g.Value x + ")"
            match e.Ty with
            | TyChar -> "char::from_u32(" + number + " as u32).unwrap()"
            | TyInt | TyNat when big.Value -> "quod_rt::Int::from(" + number + " as i64)"
            | (TyI32 | TyI64) as t when checking.IsSome && x.Ty <> TyI32 ->
                g.Type t + "::try_from(" + number + ").unwrap_or_else(|_| panic!(\"the value does not fit " + g.Type t + " (not proved by quod: checked at run time)\"))"
            | t -> "(" + number + " as " + g.Type t + ")"

    /// An operation on a map (a BTreeMap) or a set (a BTreeSet): each gives a new one.
    member g.Collection(op: ColOp, args: TExpr list) : string =
        match op, args with
        | MapOf, [ items ] -> "quod_rt::map_of(" + g.Own items + ")"
        | SetOf, [ items ] -> "quod_rt::set_of(" + g.Own items + ")"
        | Put, [ m; k; x ] ->
            let kt, vt = match m.Ty with TyMap(kt, vt) -> kt, vt | _ -> k.Ty, x.Ty
            if g.Ownable m then "quod_rt::put_in(" + g.Own m + ", " + g.As(k, kt) + ", " + g.As(x, vt) + ")"
            else "quod_rt::put(" + g.Ref m + ", " + g.As(k, kt) + ", " + g.As(x, vt) + ")"
        | MapRemove, [ m; k ] when g.Ownable m -> "quod_rt::map_remove_in(" + g.Own m + ", " + g.Ref k + ")"
        | MapRemove, [ m; k ] -> "quod_rt::map_remove(" + g.Ref m + ", " + g.Ref k + ")"
        | SetAdd, [ s; x ] when g.Ownable s -> "quod_rt::set_add_in(" + g.Own s + ", " + g.Own x + ")"
        | SetAdd, [ s; x ] -> "quod_rt::set_add(" + g.Ref s + ", " + g.Own x + ")"
        | SetRemove, [ s; x ] when g.Ownable s -> "quod_rt::set_remove_in(" + g.Own s + ", " + g.Ref x + ")"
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

    /// The statements, followed by code that reads `after`.
    member g.Stmts(sb: StringBuilder, indent: string, items: TStmt list, after: Set<string>) =
        // lemma calls are proof steps: erased
        let rec go (items: TStmt list) =
            match items with
            | [] -> ()
            | s :: rest ->
                let erased = match s.Kind with SLet(_, n, _, _) -> isLemmaBinding n | _ -> false
                if not erased then g.Stmt(sb, indent, s, liveIn rest after)
                go rest
        go items

    member g.Stmt(sb: StringBuilder, indent: string, s: TStmt, after: Set<string>) =
        let line (text: string) = sb.Append(indent).Append(text).Append('\n') |> ignore
        moves <-
            match s.Kind with
            | SLet(_, n, _, v) | SAssign(n, v) -> movable v (Set.remove n after)
            | SReturn e -> movable e Set.empty
            | SIf(c, a, b) -> movable c (Set.union (liveIn a after) (liveIn b after))
            | _ -> Set.empty
        match s.Kind with
        // a local is its own: it changes in place where Quod builds a new value from it
        | SAssign(n, { Kind = EConcat({ Kind = EVar n2 }, tail) }) when n2 = n && not (refs.Contains n) ->
            match tail.Kind with
            | ESeq [ x ] -> line ("{ let _quod_a = " + g.As(x, (match tail.Ty with TySeq t -> t | _ -> x.Ty)) + "; " + rsName n + ".push(_quod_a); }")
            | _ -> line ("{ let _quod_a = " + g.Own tail + "; " + rsName n + ".extend(_quod_a); }")
        | SAssign(n, { Kind = ECol(Put, [ { Kind = EVar n2 } as m; k; x ]) }) when n2 = n && not (refs.Contains n) ->
            let kt, vt = match m.Ty with TyMap(kt, vt) -> kt, vt | _ -> k.Ty, x.Ty
            line ("{ let _quod_k = " + g.As(k, kt) + "; let _quod_v = " + g.As(x, vt) + "; " + rsName n + ".insert(_quod_k, _quod_v); }")
        | SAssign(n, { Kind = ECol(MapRemove, [ { Kind = EVar n2 }; k ]) }) when n2 = n && not (refs.Contains n) ->
            line ("{ let _quod_k = (" + g.Ref k + ").clone(); " + rsName n + ".remove(&_quod_k); }")
        | SAssign(n, { Kind = ECol(SetAdd, [ { Kind = EVar n2 }; x ]) }) when n2 = n && not (refs.Contains n) ->
            line ("{ let _quod_a = " + g.Own x + "; " + rsName n + ".insert(_quod_a); }")
        | SAssign(n, { Kind = ECol(SetRemove, [ { Kind = EVar n2 }; x ]) }) when n2 = n && not (refs.Contains n) ->
            line ("{ let _quod_k = (" + g.Ref x + ").clone(); " + rsName n + ".remove(&_quod_k); }")
        | SLet(isMutable, n, t, v) ->
            let value = g.As(v, t)
            refs <- refs.Remove n
            types <- types.Add(n, t)
            line ("let " + (if isMutable then "mut " else "") + rsName n + ": " + g.Type t + " = " + value + ";")
        | SAssign(n, v) -> line (rsName n + " = " + g.As(v, defaultArg (types.TryFind n) v.Ty) + ";")
        | SIf(c, a, b) ->
            line ("if " + g.Value c + " {")
            let saved, savedTypes = refs, types
            g.Stmts(sb, indent + "    ", a, after)
            refs <- saved
            types <- savedTypes
            if not b.IsEmpty then
                line "} else {"
                g.Stmts(sb, indent + "    ", b, after)
                refs <- saved
                types <- savedTypes
            line "}"
        | SWhile(c, invs, _, body) ->
            line (match c.Kind with EBool true -> "loop {" | _ -> "while " + g.Value c + " {")
            let saved, savedTypes = refs, types
            // invariants hold before every iteration and after the last one
            match checking with Some f -> (for inv in invs do g.Check(sb, indent + "    ", inv, "invariant", f)) | None -> ()
            g.Stmts(sb, indent + "    ", body, loopHead s after)
            refs <- saved
            types <- savedTypes
            line "}"
            match checking with Some f -> (for inv in invs do g.Check(sb, indent, inv, "invariant", f)) | None -> ()
        | SAssert e -> match checking with Some f -> g.Check(sb, indent, e, "assertion", f) | None -> ()
        | SReturn e ->
            let ret = defaultArg (types.TryFind "quod result") e.Ty
            match checking with
            | Some f when not f.Ensures.IsEmpty ->
                line "{"
                line ("    let quod_result: " + g.Type ret + " = " + g.As(e, ret) + ";")
                for ens in f.Ensures do g.Check(sb, indent + "    ", ens, "postcondition", f)
                line "    return quod_result;"
                line "}"
            | _ -> line ("return " + g.As(e, ret) + ";")

    /// The implementation, `quod_f_name`, which Quod code calls with proved arguments; and, for a public
    /// function, `name`, which checks what is cheap to check of its requires, then calls it.
    member g.Function(sb: StringBuilder, f: TFn, d: TFn, checks: Set<string>) =
        // a function checked at run time runs as written; and a run_by whose loop is checked would call itself
        let isChecked = checks.Contains f.Name
        let f = if isChecked || (match f.RunBy with Some r -> checks.Contains r | None -> false) then f else dropSame (Codegen.tailToLoop f)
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
                    sb.Append("    assert!(").Append(if big.Value then "!" + rsName p.Name + ".is_negative()" else rsName p.Name + " >= 0").Append(", \"").Append(f.Name + ": argument " + p.Name + " must be >= 0").Append("\");\n") |> ignore
            for r in enforced do
                sb.Append("    assert!(").Append(g.Value r).Append(", \"").Append((f.Name + ": requires " + Printer.exprText (toSyntax r)).Replace("\\", "\\\\").Replace("\"", "\\\"").Replace("{", "{{").Replace("}", "}}")).Append("\");\n") |> ignore
            sb.Append("    quod_f_").Append(f.Name).Append("(").Append(f.Params |> List.map (fun p -> rsName p.Name) |> String.concat ", ").Append(")\n}\n\n") |> ignore
        // a function without parameters always gives the same value (every function of Quod is pure):
        // computed once, by `quod_v_name`, then shared
        let memo = f.Params.IsEmpty && not isChecked && not (isCopy f.Ret)
        // the other modules of the program call it too
        if memo then sb.Append(signature ("quod_v_" + f.Name)).Append(" {\n") |> ignore
        else sb.Append("pub(super) ").Append(signature ("quod_f_" + f.Name)).Append(" {\n") |> ignore
        refs <- f.Params |> List.filter (fun p -> not (isCopy p.Ty)) |> List.map (fun p -> p.Name) |> Set.ofList
        // "quod result" is no name of Quod: the type a return converts to
        types <- f.Params |> List.map (fun p -> p.Name, p.Ty) |> Map.ofList |> Map.add "quod result" f.Ret
        // a parameter the body changes (a tail call made a loop) becomes a local of its own
        for p in f.Params |> List.filter (fun p -> assigned.Contains p.Name) do
            let copy = if isCopy p.Ty then rsName p.Name else rsName p.Name + ".clone()"
            sb.Append("    let mut ").Append(rsName p.Name).Append(": ").Append(g.Type p.Ty).Append(" = ").Append(copy).Append(";\n") |> ignore
            refs <- refs.Remove p.Name
        checking <- if isChecked then Some f else None
        if isChecked then
            for r in f.Requires do g.Check(sb, "    ", r, "precondition", f)
        match f.Body with
        | TExprBody e when isChecked && not f.Ensures.IsEmpty -> g.Stmt(sb, "    ", { Kind = SReturn e; Span = e.Span }, Set.empty)
        | TExprBody e -> sb.Append("    ").Append(g.As(e, f.Ret)).Append('\n') |> ignore
        | TStmtBody items ->
            g.Stmts(sb, "    ", items, Set.empty)
            // every path returned: Rust does not know it of a loop or of an if whose branches return
            match List.tryLast items with
            | Some { Kind = SReturn _ } -> ()
            | _ -> sb.Append("    unreachable!()\n") |> ignore
        checking <- None
        moves <- Set.empty
        sb.Append("}\n") |> ignore
        if memo then
            let t = g.Type f.Ret
            sb.Append("pub(super) ").Append(signature ("quod_f_" + f.Name)).Append(" {\n")
              .Append("    thread_local! { static QUOD_ONCE: ::std::cell::OnceCell<").Append(t).Append("> = ::std::cell::OnceCell::new(); }\n")
              .Append("    QUOD_ONCE.with(|c| c.get_or_init(quod_v_").Append(f.Name).Append(").clone())\n}\n") |> ignore

/// Generate the Rust module of one Quod module (`m`, None for the root file, whose Rust module is `root`) from
/// its view (Codegen.moduleView). The modules of a program are declared side by side (`mod app; mod option;`).
/// Error when the program uses what the Rust backend does not have yet: capabilities, an integer literal past
/// 64 bits, runtime checks.
let generateIn (sourceFile: string) (prog: TProgram) (whole: TProgram) (checks: Set<string>) (m: string option) (root: string) (bigIntegers: bool) : Result<string, string> =
    place.Value <- (m, root)
    big.Value <- bigIntegers
    try
        let declared =
            (prog.Types |> List.collect (fun d -> shortName d.DataName :: (d.DataCases |> List.map (fun c -> shortName c.CaseName))))
            @ (prog.Fns |> List.map (fun f -> f.Name))
            |> Set.ofList
        let signatures = whole.Fns |> List.map (fun f -> f.Name, f.Params |> List.map (fun p -> p.Ty)) |> Map.ofList
        let g = Gen(Set.intersect declared stdNames |> Set.isEmpty, signatures)
        let sb = StringBuilder()
        sb.Append("// Generated by quod ").Append(Quod.Diagnostics.quodVersion).Append(" from ").Append(IO.Path.GetFileName sourceFile).Append(". Do not edit.\n")
          .Append(if checks.IsEmpty then "// Every contract below was proved; none is checked at run time.\n"
                  else "// WARNING: not fully proved (--runtime-checks): " + String.Join(", ", checks) + "\n") |> ignore
        let lemmas = prog.Fns |> List.filter (fun f -> f.IsLemma) |> List.map (fun f -> f.Name)
        if not lemmas.IsEmpty then
            sb.Append("// Lemmas are proofs, not code, and are not generated: ").Append(String.Join(", ", lemmas)).Append("\n") |> ignore
        sb.Append("#![allow(unused, non_snake_case, non_camel_case_types, unused_parens, unreachable_code, clippy::all)]\n") |> ignore
        // one runtime for the program, in the module of the root file: an Int of one module is an Int of the others
        match m with
        | None ->
            sb.Append(runtimeHead).Append(if bigIntegers then runtimeBig else runtimeI64).Append(runtimeTail) |> ignore
            if bigIntegers then sb.Append("\n/// Quod's int, exact at any size.\npub use quod_rt::Int;\n") |> ignore
        | Some _ -> sb.Append("use super::").Append(rsName root).Append("::quod_rt;\n") |> ignore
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
            g.Function(sb, f, f, checks)
        Ok(sb.ToString())
    with Failure why -> Result.Error why

/// The body of each function of a capability module, by module and name: written by hand, not generated from the
/// Quod text, which is the model. `INT(x)` makes Quod's int of an i64, `I64(x)` the reverse, `OPTION` is the type
/// of `option.Option<string>`.
let private capabilityBodies : Map<string, string * Map<string, string>> =
    Map.ofList [
        "console",
        ("""use std::cell::RefCell;
use std::io::{BufRead, Write};
use std::rc::Rc;

/// Where a program writes and reads. `Console::new()` is the standard output, input and error output;
/// `Console::with(out, input)` and `Console::with_error(out, input, err)` any (a test gives its own). say, say_error
/// ready and read_line hand back the same Console: the proofs call it the next one, because a Console is used once.
#[derive(Clone)]
pub struct Console {
    out: Rc<RefCell<dyn Write>>,
    input: Rc<RefCell<Input>>,
    err: Rc<RefCell<dyn Write>>,
}

impl Console {
    pub fn new() -> Console { Console { out: Rc::new(RefCell::new(std::io::stdout())), input: Input::of(None), err: Rc::new(RefCell::new(std::io::stderr())) } }
    pub fn with(out: Rc<RefCell<dyn Write>>, input: Rc<RefCell<dyn BufRead>>) -> Console { Console::with_error(out, input, Rc::new(RefCell::new(std::io::stderr()))) }
    pub fn with_error(out: Rc<RefCell<dyn Write>>, input: Rc<RefCell<dyn BufRead>>, err: Rc<RefCell<dyn Write>>) -> Console { Console { out, input: Input::of(Some(input)), err } }
}

/// What was written, or lost because nobody reads it any more (`program | head`): the program goes on to its end, so that
/// its exit code stays the true one. Any other failure is a panic.
fn written(done: std::io::Result<()>, failure: &str) {
    match done { Err(e) if e.kind() != std::io::ErrorKind::BrokenPipe => panic!("{}: {}", failure, e), _ => {} }
}

/// Where the lines come from: what was given, or the standard input (None). Once `ready` is asked of it, a thread
/// reads it, so that the question does not wait; `next` is the line that it found there ("" at the end).
struct Input { given: Option<Rc<RefCell<dyn BufRead>>>, lines: Option<std::sync::mpsc::Receiver<String>>, next: Option<String> }

impl Input {
    fn of(given: Option<Rc<RefCell<dyn BufRead>>>) -> Rc<RefCell<Input>> { Rc::new(RefCell::new(Input { given, lines: None, next: None })) }
    fn line(&mut self) -> String {
        if let Some(l) = self.next.take() { return l; }
        if let Some(r) = &self.lines { return r.recv().unwrap_or_default(); }
        let mut text = String::new();
        match &self.given { Some(i) => i.borrow_mut().read_line(&mut text), None => std::io::stdin().read_line(&mut text) }.expect("the console cannot be read");
        text
    }
    fn ready(&mut self) -> bool {
        if self.given.is_some() || self.next.is_some() { return true; }
        let lines = self.lines.get_or_insert_with(|| {
            let (send, lines) = std::sync::mpsc::channel();
            std::thread::spawn(move || loop {
                let mut text = String::new();
                match std::io::stdin().read_line(&mut text) { Ok(n) if n > 0 => if send.send(text).is_err() { break; }, _ => break }
            });
            lines
        });
        match lines.try_recv() {
            Ok(l) => { self.next = Some(l); true }
            Err(std::sync::mpsc::TryRecvError::Empty) => false,
            Err(_) => true,
        }
    }
}
""",
         Map.ofList [
             "say", """    let text: String = line.iter().collect();
    written(writeln!(c.out.borrow_mut(), "{}", text), "the console cannot be written");
    written(c.out.borrow_mut().flush(), "the console cannot be written");
    c.clone()"""
             "say_error", """    let text: String = line.iter().collect();
    written(writeln!(c.err.borrow_mut(), "{}", text), "the error output cannot be written");
    written(c.err.borrow_mut().flush(), "the error output cannot be written");
    c.clone()"""
             "ready", """    let there = c.input.borrow_mut().ready();
    (c.clone(), there)"""
             "read_line", """    let mut text = c.input.borrow_mut().line();
    if text.is_empty() { return (c.clone(), OPTION::None); }
    if text.ends_with('\n') { text.pop(); if text.ends_with('\r') { text.pop(); } }
    (c.clone(), OPTION::Some { f0: text.chars().collect() })""" ])
        "files",
        ("""use std::path::{Component, Path, PathBuf};

/// The files under a directory, read and written as UTF-8 text without any change of the line ends. A path that
/// is empty, absolute or that leaves the directory is refused (a panic). Files::unrooted() is the whole disk: any
/// path but the empty one, a relative one from the current directory. The functions hand back the same Files:
/// the proofs call it the next one, because a Files is used once.
#[derive(Clone)]
pub struct Files {
    root: Option<PathBuf>,
}

impl Files {
    pub fn new(root: impl AsRef<Path>) -> Files { Files { root: Some(std::path::absolute(root.as_ref()).expect("no such root for a Files")) } }
    pub fn unrooted() -> Files { Files { root: None } }

    fn resolve(&self, path: &[char]) -> PathBuf {
        let text: String = path.iter().collect();
        fn refused(text: &str) -> ! { panic!("the path '{}' is not a file under the root of this Files", text) }
        let root = match &self.root {
            Some(root) => root,
            None => { if text.is_empty() { refused(&text) } return PathBuf::from(text); }
        };
        let mut parts: Vec<std::ffi::OsString> = Vec::new();
        for c in Path::new(&text).components() {
            match c {
                Component::Normal(x) => parts.push(x.to_os_string()),
                Component::CurDir => {}
                Component::ParentDir => { if parts.pop().is_none() { refused(&text) } }
                Component::RootDir | Component::Prefix(_) => refused(&text),
            }
        }
        if parts.is_empty() { refused(&text) }
        let mut full = root.clone();
        for x in parts { full.push(x); }
        full
    }
}
""",
         Map.ofList [
             "read_file", """    let full = f.resolve(path);
    if !full.is_file() { return (f.clone(), OPTION::None); }
    let text = std::fs::read_to_string(&full).expect("the file cannot be read as UTF-8 text");
    (f.clone(), OPTION::Some { f0: text.chars().collect() })"""
             "write_file", """    let full = f.resolve(path);
    if let Some(dir) = full.parent() { std::fs::create_dir_all(dir).expect("the directory cannot be made"); }
    std::fs::write(&full, text.iter().collect::<String>()).expect("the file cannot be written");
    f.clone()"""
             "delete_file", """    let full = f.resolve(path);
    if full.is_file() { std::fs::remove_file(&full).expect("the file cannot be deleted"); }
    f.clone()"""
             "try_write", """    let full = f.resolve(path);
    // written beside, then put in place: a write that fails half way leaves the file as it was
    let mut beside = full.clone().into_os_string();
    beside.push(format!(".{}.tmp", std::process::id()));
    let written = full.parent().map_or(Ok(()), |dir| std::fs::create_dir_all(dir))
        .and_then(|_| std::fs::write(&beside, text.iter().collect::<String>()))
        .and_then(|_| std::fs::rename(&beside, &full));
    if written.is_err() { let _ = std::fs::remove_file(&beside); }
    (f.clone(), written.is_ok())"""
             "try_read", """    let full = f.resolve(path);
    match std::fs::read_to_string(&full) {
        Ok(text) => (f.clone(), OPTION::Some { f0: text.chars().collect() }),
        Err(_) => (f.clone(), OPTION::None),
    }"""
             "try_delete", """    let full = f.resolve(path);
    if full.is_file() { let _ = std::fs::remove_file(&full); }
    (f.clone(), !full.is_file())"""
             "list_files", """    let mut text: Vec<char> = dir.iter().copied().collect();
    if text.last() == Some(&'/') { panic!("list_files requires a directory that does not end with /") }
    let full = if text.is_empty() { f.root.clone().unwrap_or_else(|| PathBuf::from(".")) } else { text.push('/'); f.resolve(&text) };
    let mut names: Vec<String> = Vec::new();
    if let Ok(entries) = std::fs::read_dir(&full) {
        // a name that is not text cannot be said in Quod
        for e in entries.flatten() { if e.path().is_file() { if let Ok(name) = e.file_name().into_string() { names.push(name); } } }
    }
    names.sort();
    (f.clone(), names.into_iter().map(|x| x.chars().collect()).collect())""" ])
        "clock",
        ("""use std::cell::Cell;
use std::rc::Rc;

/// What a program reads the time with. `Clock::new()` is the host's clocks; `Clock::with(ticks, unix)` any functions
/// (a test gives its own). ticks and unix hand back the same Clock: the proofs call it the next one, because a
/// Clock is used once.
#[derive(Clone)]
pub struct Clock {
    ticks: Rc<dyn Fn() -> i64>,
    unix: Rc<dyn Fn() -> i64>,
    last: Rc<Cell<i64>>,
}

impl Clock {
    pub fn new() -> Clock {
        let origin = std::time::Instant::now();
        Clock::with(
            Rc::new(move || origin.elapsed().as_millis() as i64),
            Rc::new(|| match std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
                Ok(d) => d.as_secs() as i64,
                Err(e) => -(e.duration().as_secs() as i64),
            }))
    }
    pub fn with(ticks: Rc<dyn Fn() -> i64>, unix: Rc<dyn Fn() -> i64>) -> Clock { Clock { ticks, unix, last: Rc::new(Cell::new(i64::MIN)) } }
}
""",
         Map.ofList [
             // never less than the reading before, whatever the function returns: the proofs rely on it
             "ticks", """    let t = (c.ticks)().max(c.last.get());
    c.last.set(t);
    (c.clone(), INT(t))"""
             "unix", """    (c.clone(), INT((c.unix)()))""" ])
        "rand",
        ("""use std::cell::Cell;
use std::rc::Rc;

/// Where a program draws random numbers. `Rand::new()` is seeded by the system (std's hash keys, which it draws
/// from the system's entropy); `Rand::seeded(seed)` by a seed (a test). below hands back the same Rand: the proofs
/// call it the next one, because a Rand is used once. Not for secrets: the generator is SplitMix64.
#[derive(Clone)]
pub struct Rand {
    state: Rc<Cell<u64>>,
}

impl Rand {
    pub fn new() -> Rand {
        use std::hash::{BuildHasher, Hasher};
        let mut h = std::collections::hash_map::RandomState::new().build_hasher();
        h.write_u64(0x5175_6f64);
        Rand::seeded(h.finish())
    }
    pub fn seeded(seed: u64) -> Rand { Rand { state: Rc::new(Cell::new(seed)) } }
    fn next(&self) -> u64 {
        let s = self.state.get().wrapping_add(0x9E37_79B9_7F4A_7C15);
        self.state.set(s);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}
""",
         Map.ofList [
             // no bias: draws above the largest multiple of n are drawn again
             "below", """    let n = I64(n);
    assert!(n > 0, "below needs n > 0");
    let un = n as u64;
    let bound = u64::MAX - (u64::MAX % un + 1) % un;
    let mut v = r.next();
    while v > bound { v = r.next(); }
    (r.clone(), INT((v % un) as i64))""" ])
        "net",
        ("""// Needs, in the Cargo.toml of the crate: ureq = "2" (an HTTP client over rustls: https with the certificates of
// webpki-roots, no OpenSSL).
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// What sends a request: (method, url, header lines `Name: value`, body or None for a GET) -> (status, text).
pub type Send = Rc<dyn Fn(&str, &str, &[String], Option<&str>) -> (i64, String)>;

/// What a program sends requests through. `Net::new(hosts)` contacts those hosts only (http and https, no redirect
/// followed, 30 s, 10 MB); `Net::with_send(hosts, send)` sends through a function (a test gives its own). A request to
/// another host, or to an address that is not http or https, is refused (a panic). get and post hand back the same
/// Net: the proofs call it the next one, because a Net is used once.
#[derive(Clone)]
pub struct Net {
    allowed: HashSet<String>,
    send: Send,
    headers: HashMap<String, Vec<String>>,
}

impl Net {
    pub fn new(hosts: &[&str]) -> Net { Net::with_send(hosts, Rc::new(send)) }
    pub fn with_send(hosts: &[&str], send: Send) -> Net {
        Net { allowed: hosts.iter().map(|h| h.to_lowercase()).collect(), send, headers: HashMap::new() }
    }
    /// The header lines that the host adds to every request to `host`: a secret that the program never sees (over
    /// https only, or to a server of this machine; they replace a line of the same name).
    pub fn with_headers(mut self, host: &str, lines: &[&str]) -> Net {
        self.headers.insert(host.to_lowercase(), lines.iter().map(|l| l.to_string()).collect());
        self
    }
}

/// The scheme and the host of an http or https address; None for anything else.
fn scheme_host(url: &str) -> Option<(&str, String)> {
    let (scheme, rest) = url.split_once("://")?;
    let scheme = if scheme.eq_ignore_ascii_case("http") { "http" } else if scheme.eq_ignore_ascii_case("https") { "https" } else { return None };
    let authority = &rest[..rest.find(|c| c == '/' || c == '?' || c == '#').unwrap_or(rest.len())];
    let authority = match authority.rfind('@') { Some(k) => &authority[k + 1..], None => authority };
    let host = if authority.starts_with('[') { &authority[..authority.find(']')? + 1] } else { authority.split(':').next().unwrap_or("") };
    if host.is_empty() { None } else { Some((scheme, host.to_lowercase())) }
}

fn header_name(line: &str) -> String { line.split(':').next().unwrap_or("").trim().to_lowercase() }

/// The lines of a request: the program's, without those that the host sets itself, then the host's.
fn lines(n: &Net, url: &str, headers: &[quod_rt::Seq<char>]) -> Vec<String> {
    let mine: Vec<String> = headers.iter().map(|l| l.iter().collect()).collect();
    let (scheme, host) = match scheme_host(url) {
        Some(x) => x,
        None => panic!("the url '{}' is not an http or https address", url),
    };
    if !n.allowed.contains(&host) { panic!("the host '{}' is not one that this Net may contact", host) }
    match n.headers.get(&host) {
        Some(set) if !set.is_empty() => {
            if scheme != "https" && !["localhost", "127.0.0.1", "[::1]"].contains(&host.as_str()) {
                panic!("the headers set for '{}' hold a secret: they go over https only (or to a server of this machine)", host)
            }
            let names: HashSet<String> = set.iter().map(|l| header_name(l)).collect();
            mine.into_iter().filter(|l| !names.contains(&header_name(l))).chain(set.iter().cloned()).collect()
        }
        _ => mine,
    }
}

/// The request, over the network.
fn send(method: &str, url: &str, headers: &[String], body: Option<&str>) -> (i64, String) {
    // one connection per request: a pooled one that the server has closed would fail a POST, which is not tried again
    let agent = ureq::AgentBuilder::new().redirects(0).timeout(std::time::Duration::from_secs(30)).max_idle_connections(0).build();
    let mut request = agent.request(method, url);
    for line in headers {
        if let Some((name, value)) = line.split_once(':') {
            if !name.trim().is_empty() { request = request.set(name.trim(), value.trim()); }
        }
    }
    let reply = match body { Some(b) => request.send_string(b), None => request.call() };
    match reply {
        Ok(r) | Err(ureq::Error::Status(_, r)) => {
            let status = r.status() as i64;
            match r.into_string() { Ok(text) => (status, text), Err(e) => (0, e.to_string()) }
        }
        Err(e) => (0, e.to_string()),
    }
}

/// The proofs rely on a status that is 0 or an HTTP status, whatever the function given returns.
fn reply(r: (i64, String)) -> (i64, quod_rt::Seq<char>) {
    if r.0 != 0 && (r.0 < 100 || r.0 > 599) { return (0, format!("status {} is not an HTTP status", r.0).chars().collect()); }
    (r.0, r.1.chars().collect())
}
""",
         Map.ofList [
             "get", """    let url: String = url.iter().collect();
    let lines = lines(n, &url, headers);
    let (status, text) = reply((n.send)("GET", &url, &lines, None));
    (n.clone(), INT(status), text)"""
             "post", """    let url: String = url.iter().collect();
    let lines = lines(n, &url, headers);
    let body: String = body.iter().collect();
    let (status, text) = reply((n.send)("POST", &url, &lines, Some(&body)));
    (n.clone(), INT(status), text)""" ])
        "hash",
        ("""/// SHA-256 of the bytes, in upper-case hexadecimal.
fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2];
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut m = data.to_vec();
    m.push(0x80);
    while m.len() % 64 != 56 { m.push(0); }
    m.extend_from_slice(&((data.len() as u64) * 8).to_be_bytes());
    for block in m.chunks(64) {
        let mut w = [0u32; 64];
        for t in 0..16 { w[t] = u32::from_be_bytes([block[4 * t], block[4 * t + 1], block[4 * t + 2], block[4 * t + 3]]); }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for t in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K[t]).wrapping_add(w[t]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v = [t1.wrapping_add(t2), v[0], v[1], v[2], v[3].wrapping_add(t1), v[4], v[5], v[6]];
        }
        for k in 0..8 { h[k] = h[k].wrapping_add(v[k]); }
    }
    h.iter().map(|x| format!("{:08X}", x)).collect()
}
""",
         Map.ofList [
             "sha256", """    let t: String = s.iter().collect();
    sha256_hex(t.as_bytes()).chars().collect()""" ])
        "process",
        ("""use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;
use std::rc::Rc;

/// What runs a program: (path of the executable, arguments, input) -> (exit code, output, error output).
pub type Run = Rc<dyn Fn(&str, &[String], &str) -> (i64, String, String)>;

/// A program in a dialogue: `write` gives it text, `read_line` the next line of its output (None at its end or past
/// the wait, in milliseconds), `stop` ends it and returns its exit code.
pub trait Session {
    fn write(&mut self, text: &str);
    fn read_line(&mut self, ms: u64) -> Option<String>;
    fn stop(&mut self) -> i64;
}

/// What starts a session: (path of the executable, arguments) -> the session, or None if it does not start.
pub type Open = Rc<dyn Fn(&str, &[String]) -> Option<Box<dyn Session>>>;

/// What a program runs other programs through. `Process::new(programs)` runs those of the list, by name (name, path
/// of the executable): a name that is not there does not run (exit code -1); `Process::with_run(programs, run)` runs
/// them through a function, and `with_start(open)` starts the sessions through one (a test gives its own). The
/// functions hand back the same Process: the proofs call it the next one, because a Process is used once.
#[derive(Clone)]
pub struct Process {
    programs: HashMap<String, String>,
    run: Run,
    open: Open,
    sessions: Rc<RefCell<(i64, HashMap<i64, Box<dyn Session>>)>>,
}

impl Process {
    /// In WebAssembly there is no process: the page gives the programs (see `page`).
    pub fn new(programs: &[(&str, &str)]) -> Process {
        #[cfg(target_arch = "wasm32")]
        return Process::with_run(programs, Rc::new(page::run)).with_start(Rc::new(page::open));
        #[cfg(not(target_arch = "wasm32"))]
        Process::with_run(programs, Rc::new(run_whole))
    }
    pub fn with_run(programs: &[(&str, &str)], run: Run) -> Process {
        Process {
            programs: programs.iter().map(|(n, p)| (n.to_string(), p.to_string())).collect(),
            run,
            open: Rc::new(open),
            sessions: Rc::new(RefCell::new((0, HashMap::new()))),
        }
    }
    pub fn with_start(self, open: Open) -> Process { Process { open, ..self } }
}

/// In WebAssembly, the programs are the page's: it answers four imports of the module "quod_process", start(path)
/// (a session number, or -1 if it has no such program), write(id, text), read_line(id, ms) (the length of the line it
/// wrote into the buffer quod_process_line gives, or -1 for none) and stop(id) (the exit code). The arguments are
/// not passed. A run is a session: its input written, its output read to the end.
#[cfg(target_arch = "wasm32")]
mod page {
    use super::Session;
    use std::cell::RefCell;
    #[link(wasm_import_module = "quod_process")]
    extern "C" {
        #[link_name = "start"]
        fn page_start(path: *const u8, len: usize) -> i32;
        #[link_name = "write"]
        fn page_write(id: i32, text: *const u8, len: usize);
        #[link_name = "read_line"]
        fn page_read_line(id: i32, ms: u32) -> i32;
        #[link_name = "stop"]
        fn page_stop(id: i32) -> i32;
    }
    thread_local! { static LINE: RefCell<Vec<u8>> = RefCell::new(Vec::new()); }
    /// The buffer the page writes a line into, of n bytes.
    #[no_mangle]
    pub extern "C" fn quod_process_line(n: usize) -> *mut u8 { LINE.with(|l| { *l.borrow_mut() = vec![0u8; n]; l.borrow_mut().as_mut_ptr() }) }
    struct Page(i32);
    impl Session for Page {
        fn write(&mut self, text: &str) { unsafe { page_write(self.0, text.as_ptr(), text.len()) } }
        fn read_line(&mut self, ms: u64) -> Option<String> {
            let n = unsafe { page_read_line(self.0, ms.min(u32::MAX as u64) as u32) };
            if n < 0 { None } else { Some(LINE.with(|l| String::from_utf8_lossy(&l.borrow()[..n as usize]).into_owned())) }
        }
        fn stop(&mut self) -> i64 { unsafe { page_stop(self.0) as i64 } }
    }
    pub fn open(path: &str, _args: &[String]) -> Option<Box<dyn Session>> {
        let id = unsafe { page_start(path.as_ptr(), path.len()) };
        if id < 0 { None } else { Some(Box::new(Page(id))) }
    }
    pub fn run(path: &str, args: &[String], input: &str) -> (i64, String, String) {
        match open(path, args) {
            None => (-1, String::new(), format!("the page has no program '{}'", path)),
            Some(mut s) => {
                s.write(input);
                let mut out = String::new();
                while let Some(l) = s.read_line(0) { out.push_str(&l); out.push('\n'); }
                (s.stop(), out, String::new())
            }
        }
    }
}

/// A program started for a dialogue: a thread reads its output, line by line, into a channel, so that read_line waits
/// no longer than it is told to.
struct Child {
    child: std::process::Child,
    input: Option<std::process::ChildStdin>,
    lines: std::sync::mpsc::Receiver<String>,
    ended: bool,
}

fn open(path: &str, args: &[String]) -> Option<Box<dyn Session>> {
    use std::io::BufRead;
    use std::process::{Command, Stdio};
    let mut child = Command::new(path).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().ok()?;
    let input = child.stdin.take();
    let output = child.stdout.take()?;
    let (send, lines) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut reader = std::io::BufReader::new(output);
        let mut buf = Vec::new();
        loop {
            buf.clear();
            match reader.read_until(b'\n', &mut buf) {
                Ok(0) | Err(_) => break,
                Ok(_) => {
                    let line = String::from_utf8_lossy(&buf);
                    if send.send(line.trim_end_matches(|c: char| c == '\r' || c == '\n').to_string()).is_err() { break; }
                }
            }
        }
    });
    Some(Box::new(Child { child, input, lines, ended: false }))
}

/// The programs that the program `id` started are stopped with it.
fn end_tree(id: u32) {
    use std::process::{Command, Stdio};
    let id = id.to_string();
    let mut c = if cfg!(windows) { let mut c = Command::new("taskkill"); c.args(["/T", "/F", "/PID", &id]); c }
        else { let mut c = Command::new("pkill"); c.args(["-KILL", "-P", &id]); c };
    let _ = c.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status();
}

impl Session for Child {
    fn write(&mut self, text: &str) {
        if let Some(i) = self.input.as_mut() { let _ = i.write_all(text.as_bytes()).and_then(|_| i.flush()); }
    }
    fn read_line(&mut self, ms: u64) -> Option<String> {
        if self.ended { return None; }
        match self.lines.recv_timeout(std::time::Duration::from_millis(ms)) {
            Ok(l) => Some(l),
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => None,
            Err(_) => { self.ended = true; None }
        }
    }
    fn stop(&mut self) -> i64 {
        self.input = None;
        let until = std::time::Instant::now() + std::time::Duration::from_secs(2);
        loop {
            match self.child.try_wait() {
                Ok(Some(s)) => return s.code().map_or(-1, |c| c as i64),
                Ok(None) if std::time::Instant::now() < until => std::thread::sleep(std::time::Duration::from_millis(10)),
                _ => { end_tree(self.child.id()); let _ = self.child.kill(); let _ = self.child.wait(); return -1; }
            }
        }
    }
}

/// The program, run: its input is written while its outputs are read, so that none of them waits on a full pipe.
fn run_whole(path: &str, args: &[String], input: &str) -> (i64, String, String) {
    use std::process::{Command, Stdio};
    let mut child = match Command::new(path).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn() {
        Ok(c) => c,
        Err(e) => return (-1, String::new(), format!("the program cannot start: {}", e)),
    };
    let mut stdin = child.stdin.take().expect("the input of the program");
    let text = input.to_string();
    let feed = std::thread::spawn(move || { let _ = stdin.write_all(text.as_bytes()); });
    let done = match child.wait_with_output() {
        Ok(o) => o,
        Err(e) => return (-1, String::new(), format!("the program cannot be waited for: {}", e)),
    };
    let _ = feed.join();
    (done.status.code().map_or(-1, |c| c as i64), String::from_utf8_lossy(&done.stdout).into_owned(), String::from_utf8_lossy(&done.stderr).into_owned())
}
""",
         Map.ofList [
             "run", """    let name: String = name.iter().collect();
    let path = match p.programs.get(&name) {
        Some(x) => x.clone(),
        None => return (p.clone(), INT(-1), "".chars().collect(), format!("the program '{}' is not one that this Process may run", name).chars().collect()),
    };
    let args: Vec<String> = args.iter().map(|a| a.iter().collect()).collect();
    let input: String = input.iter().collect();
    let (code, out, err) = (p.run)(&path, &args, &input);
    (p.clone(), INT(code), out.chars().collect(), err.chars().collect())"""
             "start", """    let name: String = name.iter().collect();
    let path = match p.programs.get(&name) {
        Some(x) => x.clone(),
        None => return (p.clone(), INT(-1)),
    };
    let args: Vec<String> = args.iter().map(|a| a.iter().collect()).collect();
    match (p.open)(&path, &args) {
        Some(s) => {
            let mut all = p.sessions.borrow_mut();
            all.0 += 1;
            let id = all.0;
            all.1.insert(id, s);
            (p.clone(), INT(id))
        }
        None => (p.clone(), INT(-1)),
    }"""
             "write", """    let text: String = text.iter().collect();
    let id = I64(id);
    if let Some(s) = p.sessions.borrow_mut().1.get_mut(&id) { s.write(&text); }
    p.clone()"""
             "read_line", """    let id = I64(id);
    let ms = I64(ms).max(0) as u64;
    let line = match p.sessions.borrow_mut().1.get_mut(&id) { Some(s) => s.read_line(ms), None => None };
    match line {
        Some(l) => (p.clone(), OPTION::Some { f0: l.chars().collect() }),
        None => (p.clone(), OPTION::None),
    }"""
             "stop", """    let id = I64(id);
    let s = p.sessions.borrow_mut().1.remove(&id);
    match s {
        Some(mut s) => (p.clone(), INT(s.stop())),
        None => (p.clone(), INT(-1)),
    }""" ]) ]

/// The Rust module of a capability (console, files, clock, rand, net, process): its type and functions written by hand, with
/// the signatures of the typed module, so that the program calls them as any other module's.
let capabilityModule (sourceFile: string) (prog: TProgram) (m: string) (root: string) (bigIntegers: bool) : Result<string, string> =
    match capabilityBodies.TryFind m with
    | None -> Result.Error ("not built: the Rust backend has no runtime for the module '" + m + "' yet")
    | Some(head, bodies) ->
    place.Value <- (Some m, root)
    big.Value <- bigIntegers
    try
        let g = Gen(true, Map.empty)
        let option =
            prog.Fns |> List.tryPick (fun f ->
                match f.Ret with
                | TyTuple [ _; TyData d ] when d.DataName.StartsWith "option." -> Some(typeName d)
                | _ -> None)
        let sb = StringBuilder()
        sb.Append("// Written by quod ").Append(Quod.Diagnostics.quodVersion).Append(" with the program: the ").Append(if m = "hash" then "module " else "capability ").Append(m)
          .Append(" (stdlib/").Append(m).Append(".quod), by hand, not generated from Quod.\n")
          .Append("#![allow(unused, non_snake_case, non_camel_case_types, unused_parens, clippy::all)]\n")
          .Append("use super::").Append(rsName root).Append("::quod_rt;\n\n").Append(head) |> ignore
        for f in prog.Fns |> List.filter (fun f -> bodies.ContainsKey f.Name) do
            let ps = f.Params |> List.map (fun p -> rsName p.Name + ": " + g.ParamType p.Ty) |> String.concat ", "
            let body =
                bodies.[f.Name]
                    .Replace("OPTION", defaultArg option "")
                    .Replace("INT(", if bigIntegers then "quod_rt::Int::from(" else "(")
                    .Replace("I64(", if bigIntegers then "quod_rt::Int::to_i64(" else "(")
            sb.Append("\npub fn quod_f_").Append(f.Name).Append("(").Append(ps).Append(") -> ").Append(g.Type f.Ret).Append(" {\n")
              .Append(body).Append("\n}\n")
              .Append("pub fn ").Append(rsName f.Name).Append("(").Append(ps).Append(") -> ").Append(g.Type f.Ret).Append(" { quod_f_").Append(f.Name)
              .Append("(").Append(f.Params |> List.map (fun p -> rsName p.Name) |> String.concat ", ").Append(") }\n") |> ignore
        Ok(sb.ToString())
    with Failure why -> Result.Error why

/// The Rust module of a program of one file.
let generateWith (sourceFile: string) (prog: TProgram) (checks: Set<string>) (bigIntegers: bool) : Result<string, string> =
    generateIn sourceFile prog prog checks None (IO.Path.GetFileNameWithoutExtension sourceFile) bigIntegers

let generate (sourceFile: string) (prog: TProgram) (checks: Set<string>) : Result<string, string> = generateWith sourceFile prog checks false

/// The file the module is written to: `name.rs`.
let outputFile (sourceFile: string) = IO.Path.GetFileNameWithoutExtension sourceFile + ".rs"
