"""The types of the expressions of a program, as far as they can be told; None when they cannot."""
import interp
import lang

CMP = ("==", "!=", "<", "<=", ">", ">=", "in", "&&", "||", "==>", "<==>")
STR = ("seq", "char")


def norm(t):
    return STR if t == "string" else t


def join(a, b):
    """The type of two branches, or of an operation on numbers."""
    a, b = norm(a), norm(b)
    if a == b or b is None:
        return a
    if a is None:
        return b
    if {a, b} == {"i32", "i64"}:
        return "i64"
    if isinstance(a, str) and isinstance(b, str):
        return "int"
    if isinstance(a, tuple) and isinstance(b, tuple) and a[0] == b[0] and len(a) == len(b) and a[0] != "named":
        return (a[0], *(join(x, y) for x, y in zip(a[1:], b[1:])))
    return a


def subst(t, s):
    if isinstance(t, tuple):
        if t[0] == "named" and t[1] in s:
            return s[t[1]]
        return (t[0], *(t[1:2] if t[0] == "named" else ()), *(subst(x, s) for x in t[2 if t[0] == "named" else 1:]))
    return t


def unify(t, got, s):
    """Fills the type parameters of t from the type of an argument."""
    if isinstance(t, tuple) and got is not None:
        if t[0] == "named" and t[1] in s:
            s[t[1]] = s[t[1]] or got
        elif isinstance(got, tuple) and got[0] == norm(t)[0] and len(got) == len(t):
            k = 2 if t[0] == "named" else 1
            for a, b in zip(t[k:], got[k:]):
                unify(a, b, s)


class Typer:
    def __init__(self, it, see=None):
        self.it, self.see = it, see

    def qual(self, t, m):
        """A type of another module, as the root names it."""
        if isinstance(t, tuple):
            if t[0] == "named":
                n = t[1]
                known = n in m.structs or n in m.enums or n in m.interfaces
                return ("named", m.name + "." + n if m.name and known else n, *(self.qual(x, m) for x in t[2:]))
            return (t[0], *(self.qual(x, m) for x in t[1:]))
        return norm(t)

    def fn(self, m, f, decl=None, tn=None):
        """Visits a function: see(node, type, variables in scope, whether it is code)."""
        env = {}
        for (n, _), (_, t) in zip(f.params, (decl or f).params):
            env[n] = ("named", tn) if t == "self" else self.qual(t, m)
        self.ret = self.qual((decl or f).ret, m) if (decl or f).ret else None
        for c in f.clauses:
            e2 = {**env, "result": self.ret} if c[0] in ("ensures", "property") else env
            if c[0] == "loose":
                e2 = {**env, c[2]: self.ret, c[3]: self.ret}
            self.ex(c[1], e2, m, False)
        if f.body is not None:
            self.block(f.body, dict(env), m, f.kind != "lemma" and f.kind != "law")

    def block(self, ss, env, m, code):
        t = None
        for s in ss:
            k = s[0]
            if k == "let":
                t0 = self.ex(s[4], env, m, code)
                env[s[2]] = self.qual(s[3], m) if s[3] else t0
            elif k == "assign":
                self.ex(s[2], env, m, code)
            elif k == "assert":
                self.ex(s[1], env, m, False)
            elif k in ("return", "final"):
                t = self.ex(s[1], env, m, code)
            elif k == "do":
                self.ex(s[1], env, m, False)
            elif k == "ifs":
                self.ex(s[1], env, m, code)
                self.block(s[2], dict(env), m, code)
                if s[3] is not None:
                    self.block(s[3], dict(env), m, code)
            elif k == "while":
                self.ex(s[1], env, m, code)
                for i in s[2] + ([s[3]] if s[3] else []):
                    self.ex(i, env, m, False)
                self.block(s[4], dict(env), m, code)
            elif k == "matchs":
                u = self.ex(s[1], env, m, code)
                for c, bs, b in s[2]:
                    self.block(b, {**env, **self.binders(u, c, bs, m)}, m, code)
        return t

    def decl(self, name, table, m):
        if "." in name:
            a, n = name.split(".", 1)
            mm = self.it.mods.get(a)
            return (mm, getattr(mm, table).get(n)) if mm else (None, None)
        return m, getattr(m, table).get(name) or (getattr(self.it.root, table).get(name) if m is not self.it.root else None)

    def binders(self, t, case, bs, m):
        if isinstance(t, tuple) and t[0] == "named" and case != "_":
            mm, x = self.decl(t[1], "enums", m)
            if x:
                s = dict(zip(x[1], t[2:]))
                fs = dict((c, f) for c, f in x[2]).get(case, [])
                return {b: self.qual(subst(ft, s), mm) for b, (_, ft) in zip(bs, fs) if b != "_"}
        return {b: None for b in bs if b != "_"}

    def ex(self, e, env, m, code):
        t = self.ex0(e, env, m, code)
        if self.see:
            self.see(e, t, env, code)
        return t

    def ex0(self, e, env, m, code):
        k = e[0]
        go = lambda x, c=code: self.ex(x, env, m, c)
        if k in ("int", "bool", "char"):
            return {"int": "lit", "bool": "bool", "char": "char"}[k]
        if k == "str":
            return STR
        if k == "result":
            return env.get("result")
        if k == "var":
            return env[e[1]] if e[1] in env else self.made(e[1], [], m)
        if k == "bin":
            a, b = go(e[2]), go(e[3])
            if e[1] in CMP:
                return "bool"
            if "lit" in (a, b):
                a = b if a == "lit" else a
                return "lit" if a == "lit" else a
            return join(a, b) if a != "nat" and b != "nat" or isinstance(a, tuple) or e[1] in "+*/%" and a == b else "int"
        if k == "not":
            go(e[1])
            return "bool"
        if k == "neg":
            t = go(e[1])
            return "int" if t == "nat" else t
        if k == "if":
            go(e[1])
            a, b = go(e[2]), go(e[3])
            return b if a == "lit" else a if b == "lit" else join(a, b)
        if k == "idx":
            a = go(e[1])
            go(e[2])
            return a[-1] if isinstance(a, tuple) and a[0] in ("seq", "map") else None
        if k == "slice":
            a = go(e[1])
            for x in e[2:]:
                if x:
                    go(x)
            return a
        if k == "list":
            t = None
            for x in e[1]:
                u = go(x)
                t = join(t, "int" if u == "lit" else u)
            return ("seq", t)
        if k == "tup":
            return ("tup", *["int" if (u := go(x)) == "lit" else u for x in e[1]])
        if k == "field":
            a = go(e[1])
            if isinstance(e[2], int):
                return a[1 + e[2]] if isinstance(a, tuple) and a[0] == "tup" and len(a) > e[2] + 1 else None
            if isinstance(a, tuple) and a[0] == "named":
                mm, x = self.decl(a[1], "structs", m)
                if x:
                    return self.qual(subst(dict(x[2]).get(e[2]), dict(zip(x[1], a[2:]))), mm)
            return None
        if k == "with":
            for v in e[3]:
                go(v)
            return go(e[1])
        if k == "match":
            u, t = go(e[1]), None
            for c, bs, b in e[2]:
                v = self.ex(b, {**env, **self.binders(u, c, bs, m)}, m, code)
                t = v if t in (None, "lit") else t if v == "lit" else join(t, v)
            return t
        if k == "quant":
            go(e[3]), go(e[4])
            self.ex(e[5], {**env, e[2]: "int"}, m, False)
            return "bool"
        if k == "quantin":
            s = go(e[3])
            self.ex(e[4], {**env, e[2]: s[1] if isinstance(s, tuple) else None}, m, False)
            return "bool"
        if k == "method":
            u = go(e[1])
            for a in e[3]:
                go(a)
            if isinstance(u, tuple) and u[0] == "named":
                mm, x = self.decl(u[1], "interfaces", m)
                for f in x[1] if x else []:
                    if f.name == e[2]:
                        return self.qual(f.ret, mm) if f.ret else None
                r = self.it.methods.get((u[1], e[2]))
                return self.qual(r[2].ret, r[3]) if r and r[2].ret else None
            return None
        if k == "call":
            ts = [go(a) for a in e[2]]
            mm, f = self.decl(e[1], "fns", m)
            if f:
                s = {p: None for p in f.tparams}
                for (_, t), u in zip(f.params, ts):
                    unify(t, "int" if u == "lit" else u, s)
                return self.qual(subst(f.ret, s), mm) if f.ret else None
            return self.made(e[1], ts, m)
        return None

    def made(self, n, ts, m):
        ts = ["int" if t == "lit" else t for t in ts]
        if n in interp.BUILTIN:
            one = ts[0] if ts else None
            elt = one[1] if isinstance(one, tuple) and len(one) > 1 else None
            return {"len": "nat", "subset": "bool", "to_i32": "i32", "to_i64": "i64", "code": "int", "char_of": "char",
                    "keys": ("set", elt), "sorted": ("seq", elt), "sorted_keys": ("seq", elt),
                    "map_of": ("map", *(elt[1:] if isinstance(elt, tuple) and len(elt) == 3 else (None, None))),
                    "set_of": ("set", elt)}.get(n, one)
        mm, x = self.decl(n, "structs", m)
        if x:
            return ("named", mm.name + "." + x[0] if mm.name else x[0], *ts[:len(x[1])])
        mm, c = self.decl(n, "cases", m)
        if c:
            s = {p: None for p in c[0][1]}
            for (_, t), u in zip(c[1], ts):
                unify(t, u, s)
            return ("named", mm.name + "." + c[0][0] if mm.name else c[0][0], *s.values())
        return None


def annotate(it):
    """Notes, for the interpreter, the operations of the code whose result must fit in 32 or 64 bits."""
    def see(e, t, env, code):
        if code and t in ("i32", "i64") and (e[0] == "neg" or e[0] == "bin" and e[1] in interp.ARITH):
            it.arith[id(e)] = t
    for m in it.mods.values():
        if m.name in interp.CAPS:
            continue
        for f in m.fns.values():
            Typer(it, see).fn(m, f)
    for (tn, n), (m, f, decl, im) in it.methods.items():
        Typer(it, see).fn(m, f, decl, tn)


