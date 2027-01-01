"""A reader and a printer of Quod, written apart from the compiler: the fuzzer changes programs as trees.

A node is a list whose first item is its kind, so that a change is a change of a list. Expressions:
  [int n] [bool b] [char c] [str s] [result] [var name] [call name args] [method obj name args] [field e name]
  [tup items] [list items] [idx e i] [slice e lo hi] [bin op a b] [not e] [neg e] [if c a b]
  [quant q v lo hi body] [quantin q v set body] [match e arms] [with e names values]      arm: [case binders body]
Statements:
  [let mut name type e] [assign name e] [ifs c then else] [while c invariants measure body] [assert e] [return e]
  [do e] (a lemma call) [final e] [matchs e arms]
Types: 'int', ('seq', T), ('set', T), ('map', K, V), ('tup', T...), ('named', name, T...).
"""
import re

TOKEN = re.compile(r"""\s+|//[^\n]*|(?P<num>\d+)|(?P<id>[A-Za-z_][A-Za-z0-9_]*)|(?P<chr>'(?:\\u\{[0-9A-Fa-f]+\}|\\.|[^\\'])')"""
                   r"""|(?P<str>"(?:\\u\{[0-9A-Fa-f]+\}|\\.|[^\\"])*")"""
                   r"""|(?P<sym><==>|==>|==|!=|<=|>=|&&|\|\||->|=>|\.\.|[(){}\[\]<>,:;=+\-*/%!.])""", re.X)
ESC = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "\\": "\\", "'": "'", '"': '"'}
BASE = {"int", "nat", "bool", "char", "string", "i32", "i64"}


class Bad(Exception):
    pass


def unescape(s):
    return re.sub(r"\\u\{([0-9A-Fa-f]+)\}|\\(.)", lambda m: chr(int(m[1], 16)) if m[1] else ESC[m[2]], s, flags=re.S)


def escape(s, q):
    out = ""
    for c in s:
        if c == "\\" or c == q:
            out += "\\" + c
        elif c == "\n":
            out += "\\n"
        elif ord(c) < 32 or ord(c) > 126:
            out += "\\u{%X}" % ord(c)
        else:
            out += c
    return q + out + q


def tokens(text):
    out, i = [], 0
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m:
            raise Bad("character " + repr(text[i]))
        if m.lastgroup:
            out.append((m.lastgroup, m.group()))
        i = m.end()
    return out + [("end", "")]


class Fn:
    """A function, a lemma, a law or a spec fn. `clauses` keeps their order: [(kind, expression)]."""
    def __init__(self, kind, name):
        self.kind, self.name = kind, name
        self.private = self.open = False
        self.tparams, self.params, self.ret, self.clauses, self.run_by, self.body = [], [], None, [], None, None

    def of(self, kind):
        return [c[1] for c in self.clauses if c[0] == kind]


class Program:
    def __init__(self):
        self.imports, self.items = [], []       # items: ('fn', Fn), ('struct', ...), ('enum', ...), ...

    def fns(self):
        return [x for k, x in self.items if k == "fn"]


class Parser:
    def __init__(self, text):
        self.t, self.i, self.imports = tokens(text), 0, []

    def peek(self, k=0):
        return self.t[min(self.i + k, len(self.t) - 1)][1]

    def kind(self, k=0):
        return self.t[min(self.i + k, len(self.t) - 1)][0]

    def next(self):
        self.i += 1
        return self.t[self.i - 1][1]

    def eat(self, s):
        if self.peek() == s and self.kind() in ("sym", "id"):
            self.i += 1
            return True
        return False

    def need(self, s):
        if not self.eat(s):
            raise Bad("expected " + s + ", found " + self.peek() + " near " + " ".join(x[1] for x in self.t[max(0, self.i - 6):self.i]))

    def ident(self):
        if self.kind() != "id":
            raise Bad("expected a name, found " + self.peek())
        return self.next()

    # --- declarations
    def program(self):
        p = Program()
        while self.kind() != "end":
            if self.eat("import"):
                p.imports.append(self.ident())
                self.imports = p.imports
            elif self.peek() == "struct":
                self.next()
                name, tps = self.ident(), self.tparams()
                p.items.append(("struct", [name, tps, self.fields("}", "{")]))
            elif self.peek() == "enum":
                self.next()
                name, tps = self.ident(), self.tparams()
                self.need("{")
                cases = []
                while not self.eat("}"):
                    c, fs = self.ident(), []
                    if self.eat("("):
                        while not self.eat(")"):
                            if self.kind() == "id" and self.peek(1) == ":":
                                f = self.next()
                                self.next()
                            else:
                                f = None
                            fs.append((f, self.type()))
                            self.eat(",")
                    cases.append((c, fs))
                    self.eat(",")
                p.items.append(("enum", [name, tps, cases]))
            elif self.peek() == "interface":
                self.next()
                name, fns = self.ident(), []
                self.need("{")
                while not self.eat("}"):
                    fns.append(self.fn())
                p.items.append(("interface", [name, fns]))
            elif self.peek() == "implement":
                self.next()
                i, fns = self.dotted(), []
                self.need("for")
                t = self.dotted()
                self.need("{")
                while not self.eat("}"):
                    fns.append(self.fn())
                p.items.append(("implement", [i, t, fns]))
            else:
                p.items.append(("fn", self.fn()))
        return p

    def dotted(self):
        n = self.ident()
        while self.eat("."):
            n += "." + self.ident()
        return n

    def tparams(self):
        out = []
        if self.eat("<"):
            while not self.eat(">"):
                out.append(self.ident())
                self.eat(",")
        return out

    def fields(self, close, open_):
        self.need(open_)
        out = []
        while not self.eat(close):
            f = self.ident()
            self.need(":")
            out.append((f, self.type()))
            self.eat(",")
        return out

    def fn(self):
        private, open_ = self.eat("private"), self.eat("open")
        if self.eat("spec"):
            self.need("fn")
            kind = "spec"
        else:
            kind = self.ident()
        if kind not in ("fn", "lemma", "law", "spec"):
            raise Bad("expected a declaration, found " + kind)
        f = Fn(kind, self.ident())
        f.private, f.open = private, open_
        f.tparams = self.tparams()
        self.need("(")
        while not self.eat(")"):
            n = self.ident()
            f.params.append((n, self.type() if self.eat(":") else "self"))
            self.eat(",")
        if self.eat("->"):
            f.ret = self.type()
        while True:
            if self.peek() in ("requires", "ensures", "property"):
                k = self.next()
                f.clauses.append((k, self.expr()))
            elif self.eat("loose"):
                self.need("(")
                a = self.ident()
                self.need(",")
                b = self.ident()
                self.need(")")
                self.need("=>")
                f.clauses.append(("loose", self.expr(), a, b))
            elif self.eat("decreases"):
                f.clauses.append(("decreases", self.measure()))
            elif self.eat("run_by"):
                f.run_by = self.ident()
            else:
                break
        if self.peek() == "{" and self.kind() == "sym":
            f.body = self.block()
        return f

    def measure(self):
        es = [self.expr()]
        while self.eat(","):
            es.append(self.expr())
        return es[0] if len(es) == 1 else ["tup", es]

    def type(self):
        if self.eat("("):
            ts = [self.type()]
            while self.eat(","):
                ts.append(self.type())
            self.need(")")
            return ts[0] if len(ts) == 1 else ("tup", *ts)
        n = self.dotted()
        args = []
        if self.eat("<"):
            while not self.eat(">"):
                args.append(self.type())
                self.eat(",")
        if n in ("seq", "set", "map"):
            return (n, *args)
        return n if n in BASE else ("named", n, *args)

    # --- statements
    def block(self):
        self.need("{")
        out = []
        while not self.eat("}"):
            out.append(self.stmt())
        return out

    def stmt(self):
        p = self.peek()
        if p == "let":
            self.next()
            mut = self.eat("mut")
            n = self.ident()
            t = self.type() if self.eat(":") else None
            self.need("=")
            e = self.expr()
            self.need(";")
            return ["let", mut, n, t, e]
        if p in ("assert", "return"):
            self.next()
            e = self.expr()
            self.need(";")
            return [p, e]
        if p == "while":
            self.next()
            c, inv, dec = self.expr(), [], None
            while True:
                if self.eat("invariant"):
                    inv.append(self.expr())
                elif self.eat("decreases"):
                    dec = self.measure()
                else:
                    break
            return ["while", c, inv, dec, self.block()]
        if p in ("if", "match"):
            start = self.i
            try:
                s = self.if_stmt() if p == "if" else self.match_stmt()
                return s
            except Bad:
                self.i = start
        if self.kind() == "id" and self.peek(1) == "=" and self.kind(1) == "sym":
            n = self.next()
            self.next()
            e = self.expr()
            self.need(";")
            return ["assign", n, e]
        e = self.expr()
        return ["do", e] if self.eat(";") else ["final", e]

    def if_stmt(self):
        """As an expression when both branches are one expression and it ends its block: the printer writes the same."""
        self.need("if")
        c = self.expr()
        a, b = self.block(), None
        if self.eat("else"):
            b = [self.if_stmt()] if self.peek() == "if" else self.block()
        if self.peek() not in ("}", "let", "if", "while", "assert", "return", "match") and self.kind() != "id":
            raise Bad("an expression")
        if b is not None and len(a) == len(b) == 1 and a[0][0] == b[0][0] == "final":
            return ["final", ["if", c, a[0][1], b[0][1]]]
        return ["ifs", c, a, b]

    def match_stmt(self):
        self.need("match")
        e, arms = self.expr(), []
        self.need("{")
        while not self.eat("}"):
            c, bs = self.arm_head()
            if self.peek() != "{":
                raise Bad("an expression")
            arms.append([c, bs, self.block()])
            self.eat(",")
        return ["matchs", e, arms]

    def arm_head(self):
        c, bs = self.ident(), []
        if self.eat("("):
            while not self.eat(")"):
                bs.append(self.ident())
                self.eat(",")
        self.need("=>")
        return c, bs

    # --- expressions
    def expr(self):
        a = self.implies()
        while self.eat("<==>"):
            a = ["bin", "<==>", a, self.implies()]
        return a

    def implies(self):
        a = self.or_()
        return ["bin", "==>", a, self.implies()] if self.eat("==>") else a

    def or_(self):
        a = self.and_()
        while self.eat("||"):
            a = ["bin", "||", a, self.and_()]
        return a

    def and_(self):
        a = self.cmp()
        while self.eat("&&"):
            a = ["bin", "&&", a, self.cmp()]
        return a

    def cmp(self):
        a = self.add()
        if self.eat("in"):
            return ["bin", "in", a, self.add()]
        out = None
        while self.kind() == "sym" and self.peek() in ("==", "!=", "<", "<=", ">", ">="):
            op = self.next()
            b = self.add()
            c = ["bin", op, a, b]
            out = c if out is None else ["bin", "&&", out, c]
            a = b
        return out or a

    def add(self):
        a = self.mul()
        while self.kind() == "sym" and self.peek() in "+-":
            a = ["bin", self.next(), a, self.mul()]
        return a

    def mul(self):
        a = self.unary()
        while self.kind() == "sym" and self.peek() in "*/%":
            a = ["bin", self.next(), a, self.unary()]
        return a

    def unary(self):
        if self.kind() == "sym":
            if self.eat("!"):
                return ["not", self.unary()]
            if self.eat("-"):
                e = self.unary()
                return ["int", -e[1]] if e[0] == "int" and e[1] > 0 else ["neg", e]
        return self.postfix()

    def postfix(self):
        e = self.primary()
        while True:
            if self.kind() == "sym" and self.peek() == "[":
                self.next()
                if self.eat(".."):
                    hi = self.expr()
                    self.need("]")
                    e = ["slice", e, None, hi]
                    continue
                a = self.expr()
                if self.eat(".."):
                    hi = None if self.peek() == "]" else self.expr()
                    self.need("]")
                    e = ["slice", e, a, hi]
                else:
                    self.need("]")
                    e = ["idx", e, a]
            elif self.kind() == "sym" and self.peek() == ".":
                self.next()
                if self.kind() == "num":
                    e = ["field", e, int(self.next())]
                    continue
                n = self.ident()
                module = e[0] == "var" and e[1] in self.imports
                if self.kind() == "sym" and self.peek() == "(":
                    args = self.args(")")
                    e = ["call", e[1] + "." + n, args] if module else ["method", e, n, args]
                else:
                    e = ["var", e[1] + "." + n] if module else ["field", e, n]
            elif self.kind() == "id" and self.peek() == "with" and self.peek(1) == "{":
                self.next()
                self.next()
                ns, vs = [], []
                while not self.eat("}"):
                    ns.append(self.ident())
                    self.need(":")
                    vs.append(self.expr())
                    self.eat(",")
                e = ["with", e, ns, vs]
            else:
                return e

    def args(self, close):
        self.next()
        out = []
        while not self.eat(close):
            out.append(self.expr())
            if not self.eat(",") and self.peek() != close:
                raise Bad("expected , or " + close + ", found " + self.peek())
        return out

    def primary(self):
        k, p = self.t[self.i]
        if k == "num":
            return ["int", int(self.next())]
        if k == "chr":
            return ["char", unescape(self.next()[1:-1])]
        if k == "str":
            return ["str", unescape(self.next()[1:-1])]
        if k == "sym":
            if p == "[":
                return ["list", self.args("]")]
            if p == "(":
                es = self.args(")")
                if not es:
                    raise Bad("()")
                return es[0] if len(es) == 1 else ["tup", es]
            raise Bad("expected an expression, found " + p)
        if k == "end":
            raise Bad("the end")
        if p in ("true", "false"):
            self.next()
            return ["bool", p == "true"]
        if p == "result":
            self.next()
            return ["result"]
        if p in ("forall", "exists"):
            self.next()
            v = self.ident()
            self.need("in")
            lo = self.add()
            if self.eat(".."):
                hi = self.add()
                self.need(":")
                return ["quant", p, v, lo, hi, self.expr()]
            self.need(":")
            return ["quantin", p, v, lo, self.expr()]
        if p == "if":
            self.next()
            c = self.expr()
            self.need("{")
            a = self.expr()
            self.need("}")
            self.need("else")
            if self.peek() == "if":
                return ["if", c, a, self.primary()]
            self.need("{")
            b = self.expr()
            self.need("}")
            return ["if", c, a, b]
        if p == "match" and not (self.kind(1) == "sym" and self.peek(1) in "(.,;)=" and self.peek(1) != "("):
            self.next()
            e, arms = self.expr(), []
            self.need("{")
            while not self.eat("}"):
                c, bs = self.arm_head()
                arms.append([c, bs, self.expr()])
                self.eat(",")
            return ["match", e, arms]
        if p in ("let", "fn", "requires", "ensures", "while", "return", "assert", "else", "in"):
            raise Bad("expected an expression, found " + p)
        self.next()
        if self.kind() == "sym" and self.peek() == "(":
            return ["call", p, self.args(")")]
        return ["var", p]


def parse(text):
    return Parser(text).program()


# --- printing ---------------------------------------------------------------------------------------

def ty(t):
    if isinstance(t, str):
        return t
    if t[0] == "tup":
        return "(" + ", ".join(map(ty, t[1:])) + ")"
    name, args = (t[1], t[2:]) if t[0] == "named" else (t[0], t[1:])
    return name + ("<" + ", ".join(map(ty, args)) + ">" if args else "")


def ex(e):
    """An expression, with a parenthesis around each operation."""
    k = e[0]
    if k == "int":
        return str(e[1]) if e[1] >= 0 else "(" + str(e[1]) + ")"
    if k == "bool":
        return "true" if e[1] else "false"
    if k == "char":
        return escape(e[1], "'")
    if k == "str":
        return escape(e[1], '"')
    if k == "result":
        return "result"
    if k == "var":
        return e[1]
    if k == "call":
        return e[1] + "(" + ", ".join(map(ex, e[2])) + ")"
    if k == "method":
        return ex(e[1]) + "." + e[2] + "(" + ", ".join(map(ex, e[3])) + ")"
    if k == "field":
        return ex(e[1]) + "." + str(e[2])
    if k == "tup":
        return "(" + ", ".join(map(ex, e[1])) + ")"
    if k == "list":
        return "[" + ", ".join(map(ex, e[1])) + "]"
    if k == "idx":
        return ex(e[1]) + "[" + ex(e[2]) + "]"
    if k == "slice":
        return ex(e[1]) + "[" + (ex(e[2]) if e[2] else "") + ".." + (ex(e[3]) if e[3] else "") + "]"
    if k == "bin":
        return "(" + ex(e[2]) + " " + e[1] + " " + ex(e[3]) + ")"
    if k == "not":
        return "(!" + ex(e[1]) + ")"
    if k == "neg":
        return "(-" + ex(e[1]) + ")"
    if k == "if":
        return "(if " + ex(e[1]) + " { " + ex(e[2]) + " } else { " + ex(e[3]) + " })"
    if k == "quant":
        return "(" + e[1] + " " + e[2] + " in " + ex(e[3]) + ".." + ex(e[4]) + ": " + ex(e[5]) + ")"
    if k == "quantin":
        return "(" + e[1] + " " + e[2] + " in " + ex(e[3]) + ": " + ex(e[4]) + ")"
    if k == "match":
        return "(match " + ex(e[1]) + " { " + ", ".join(head(a) + ex(a[2]) for a in e[2]) + " })"
    if k == "with":
        return "(" + ex(e[1]) + " with { " + ", ".join(n + ": " + ex(v) for n, v in zip(e[2], e[3])) + " })"
    raise Bad("no expression " + str(k))


def bare(e):
    """Without the outer parenthesis: the body of an expression function is told from a statement by its form."""
    s = ex(e)
    return s[1:-1] if e[0] in ("bin", "if", "match", "not", "neg", "quant", "quantin", "with") else s


def head(a):
    return a[0] + ("(" + ", ".join(a[1]) + ")" if a[1] else "") + " => "


def measure(m):
    return ", ".join(map(bare, m[1])) if m[0] == "tup" else bare(m)


def st(s, pad):
    k = s[0]
    if k == "let":
        return pad + "let " + ("mut " if s[1] else "") + s[2] + (": " + ty(s[3]) if s[3] else "") + " = " + bare(s[4]) + ";\n"
    if k == "assign":
        return pad + s[1] + " = " + bare(s[2]) + ";\n"
    if k in ("assert", "return"):
        return pad + k + " " + bare(s[1]) + ";\n"
    if k == "do":
        return pad + ex(s[1]) + ";\n"
    if k == "final":
        return pad + bare(s[1]) + "\n"
    if k == "ifs":
        return pad + "if " + bare(s[1]) + " {\n" + sts(s[2], pad + "  ") + pad + "}" + (
            " else {\n" + sts(s[3], pad + "  ") + pad + "}" if s[3] is not None else "") + "\n"
    if k == "while":
        return (pad + "while " + bare(s[1]) + "\n" + "".join(pad + "  invariant " + bare(i) + "\n" for i in s[2])
                + (pad + "  decreases " + measure(s[3]) + "\n" if s[3] else "") + pad + "{\n" + sts(s[4], pad + "  ") + pad + "}\n")
    if k == "matchs":
        return (pad + "match " + bare(s[1]) + " {\n" + "".join(
            pad + "  " + head(a) + "{\n" + sts(a[2], pad + "    ") + pad + "  }\n" for a in s[2]) + pad + "}\n")
    raise Bad("no statement " + str(k))


def sts(ss, pad):
    return "".join(st(s, pad) for s in ss)


def fn(f, pad=""):
    out = pad + ("private " if f.private else "") + ("open " if f.open else "") + ("spec fn" if f.kind == "spec" else f.kind) + " " + f.name
    out += "<" + ", ".join(f.tparams) + ">" if f.tparams else ""
    out += "(" + ", ".join(n if t == "self" else n + ": " + ty(t) for n, t in f.params) + ")"
    out += " -> " + ty(f.ret) if f.ret else ""
    for c in f.clauses:
        if c[0] == "loose":
            out += "\n" + pad + "  loose (" + c[2] + ", " + c[3] + ") => " + bare(c[1])
        else:
            out += "\n" + pad + "  " + c[0] + " " + (measure(c[1]) if c[0] == "decreases" else bare(c[1]))
    out += "\n" + pad + "  run_by " + f.run_by if f.run_by else ""
    return out + "\n" + (pad + "{\n" + sts(f.body, pad + "  ") + pad + "}\n" if f.body is not None else "")


def show(p):
    out = "".join("import " + i + "\n" for i in p.imports)
    for k, x in p.items:
        if k == "fn":
            out += fn(x)
        elif k == "struct":
            out += "struct " + x[0] + ("<" + ", ".join(x[1]) + ">" if x[1] else "") + " { " + ", ".join(n + ": " + ty(t) for n, t in x[2]) + " }\n"
        elif k == "enum":
            out += "enum " + x[0] + ("<" + ", ".join(x[1]) + ">" if x[1] else "") + " { " + ", ".join(
                c + ("(" + ", ".join((n + ": " if n else "") + ty(t) for n, t in fs) + ")" if fs else "") for c, fs in x[2]) + " }\n"
        elif k == "interface":
            out += "interface " + x[0] + " {\n" + "".join(fn(f, "  ") for f in x[1]) + "}\n"
        elif k == "implement":
            out += "implement " + x[0] + " for " + x[1] + " {\n" + "".join(fn(f, "  ") for f in x[2]) + "}\n"
    return out


def nodes(x, path=()):
    """Every expression node under x (a node, or a list of nodes and of lists), with the path to it."""
    if isinstance(x, list):
        if x and isinstance(x[0], str) and x[0] in KINDS:
            yield path, x
        for i, y in enumerate(x):
            if isinstance(y, list):
                yield from nodes(y, path + (i,))


KINDS = {"int", "bool", "char", "str", "result", "var", "call", "method", "field", "tup", "list", "idx", "slice", "bin", "not",
         "neg", "if", "quant", "quantin", "match", "with"}
