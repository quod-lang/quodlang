"""Random Quod programs, most of them false in a place that is hard to see.

`quod check` first runs each function on small inputs, near the constants of the program: what is false there never reaches the
solver. So a program is made false under a condition that few inputs meet (`7 * a == 259`), whose solution is not written.

  knot     functions, lemmas, laws and methods whose bodies and contracts call each other at random
  ring     functions in a circle that all say the same false thing, each proved from the next one
  host     functions that read a clock, draw numbers, write files, and a claim about what they got
  context  a body full of calls, each valid only where it is made, then a claim that is false
  theory   a claim about sequences, maps, sets, numbers, types: a true law, changed a little
  mutant   a program of the repository with a change that few inputs see
"""
import copy

import interp
import lang
import types_


def rare(r, v, length=False):
    """A condition on the number v that few values meet, none of them near a constant of the condition."""
    k = r.choice([3, 5, 7, 11, 13])
    if length:
        w = r.choice([8, 9, 11, 12, 14, 17])
        return r.choice([f"{k} * {v} == {k * w}", f"{v} * {v} == {w * w}"])
    w = r.randint(17, 58)
    return r.choice([
        f"{k} * {v} == {k * w}", f"{k} * {v} == {k * w}", f"{k} * {v} == {-k * w}",
        f"{v} > 0 && {v} * {v} == {(w * 211) ** 2}", f"{v} > 400 && {v} % {900 + w} == {w * 7}", f"{v} + {w * 9} < 0"])


# --- knot -------------------------------------------------------------------------------------------

def knot(r):
    shape = r.choice(["int", "seq", "nat", "both"])
    ps = {"int": [("a", "int")], "seq": [("xs", "seq<int>")], "nat": [("n", "nat")], "both": [("a", "int"), ("xs", "seq<int>")]}[shape]
    key = {"int": "a", "seq": "len(xs)", "nat": "n", "both": r.choice(["a", "len(xs)"])}[shape]
    R = rare(r, key, key == "len(xs)")
    face = r.random() < 0.35
    gen = r.random() < 0.2
    names = ["f", "g", "h", "k"][:r.choice([1, 1, 2, 2, 2, 3, 3, 4])]
    kinds = {n: r.choice(["def", "def", "prop", "prop", "code", "code", "lemma", "lemma"]) for n in names}
    rets = {n: None if kinds[n] == "lemma" else r.choice(["int", "bool"]) for n in names}
    if face:
        laws = r.random() < 0.6
        method = r.random() < 0.8 or not laws
        if method:
            kinds["r.v"], rets["r.v"] = r.choice(["prop", "code"]), r.choice(["int", "bool"])
        if laws:
            kinds["r.l"], rets["r.l"] = "law", None
    everyone = list(kinds)
    steps = {n for n in names if kinds[n] == "code" and r.random() < 0.7}      # with a body of statements: no contract calls them
    recv = "r"

    def args(how, me):
        """The arguments of a call: the same, or smaller, or passed through a peer."""
        out = []
        for n, t in ps:
            v = n
            if how == "less":
                v = {"a": "a - 1", "n": "n - 1", "xs": "xs[1..]"}[n] if n in key or shape != "both" else n
            elif how == "peer" and t == "int":
                ints = [x for x in everyone if rets[x] == "int"]
                v = call(r.choice(ints), "same", me) if ints else n
            elif how == "other" and t == "int":
                v = r.choice(["0 - a", "a + 1", "2 * a", "-1", "a / 2"])
            out.append(v)
        return out

    def call(n, how, me):
        a = args(how, me)
        if n.startswith("r."):
            return recv + n[1:] + "(" + ", ".join(a) + ")"
        if face:
            a = [recv] + a
        if gen and n in generic:
            a = a + ["ys"] if me in generic else a + ["[true]"]
        return n + "(" + ", ".join(a) + ")"

    generic = [n for n in names if gen and kinds[n] != "lemma" and r.random() < 0.7]
    less = {"a": "a > 0", "n": "n > 0"}.get(key, "len(xs) > 0")
    lit = {"int": ["0", "0", "1", "7"], "bool": ["true", "false"]}

    def value(t, me, depth=0):
        """The body of a function that gives t."""
        c = r.choice(lit[t])
        peers = [x for x in everyone if rets[x] and not (kinds[me] == "def" and x == me and False)]
        same = [x for x in peers if rets[x] == t]
        o = r.random()
        if o < 0.25 or not peers:
            return c
        if o < 0.45:
            return f"if {R} {{ {r.choice(lit[t])} }} else {{ {c} }}"
        if o < 0.6 and same:
            return f"if {R} {{ {call(r.choice(same), r.choice(['same', 'same', 'less', 'peer', 'other']), me)}" + (" + 1" if t == "int" and r.random() < 0.3 else "") + f" }} else {{ {c} }}"
        if o < 0.8 and same:
            return f"if {less} {{ {call(r.choice(same), r.choice(['less', 'less', 'less', 'same', 'peer']), me)} }} else {{ {c} }}"
        x = r.choice(peers)
        z = call(x, r.choice(["same", "same", "other"]), me)
        if t == "bool":
            return f"{z} == {z}" if r.random() < 0.5 else f"{z} == {r.choice(lit[rets[x]])}"
        return f"if {z} == {r.choice(lit[rets[x]])} {{ {c} }} else {{ {r.choice(lit[t])} }}"

    def claim(t, me, body):
        """A clause: false for few inputs, or what another function says."""
        o = r.random()
        bools = [x for x in everyone if rets[x] == "bool" and x not in steps and (x != me or kinds[me] == "prop")]
        same = [x for x in everyone if t and rets[x] == t and x not in steps and (x != me or kinds[me] == "prop")]
        if o < 0.4 or t is None and not bools:
            return f"!({R})"
        if o < 0.6 and bools:
            c = call(r.choice(bools), r.choice(["same", "same", "same", "other"]), me)
            return c if t is None or r.random() < 0.5 else f"{c} && result == {r.choice(lit[t])}"
        if o < 0.75 and same:
            return f"result == {call(r.choice(same), 'same', me)}"
        if t is None:
            return f"!({R})"
        if o < 0.9:
            return f"result == (if {R} {{ {r.choice(lit[t])} }} else {{ {r.choice(lit[t])} }})"
        return f"({R}) ==> result == {r.choice(lit[t])}"

    def dec():
        m = r.choice([key, key, key, "0", f"{key} + 1", f"{key}, 1"])
        return f"\n  decreases {m}"

    def proof(me):
        """Steps: calls of lemmas and of laws, under a condition or not."""
        out = ""
        ls = [x for x in everyone if rets[x] is None]
        for _ in range(r.choice([0, 1, 1, 2]) if ls else 0):
            c = call(r.choice(ls), r.choice(["same", "same", "less", "other"]), me) + ";"
            out += f"  if {r.choice([R, R, less])} {{ {c} }}\n" if r.random() < 0.6 else f"  {c}\n"
        return out

    def sig(n, tail):
        p = [("r", "I")] if face else []
        p = p + ps + ([("ys", "seq<T>")] if n in generic else [])
        return n + ("<T>" if n in generic else "") + "(" + ", ".join(x + ": " + t for x, t in p) + ")" + tail

    out = []
    for n in names:
        k, t = kinds[n], rets[n]
        if k == "lemma":
            out.append(f"lemma {sig(n, '')}\n  ensures {claim(None, n, '')}{dec() if r.random() < 0.7 else ''}\n{{\n{proof(n)}}}\n")
            continue
        body = value(t, n)
        cl = ""
        if k != "def":
            word = "property" if k == "prop" else "ensures"
            for _ in range(r.choice([1, 1, 2])):
                cl += f"\n  {word} {claim(t, n, body)}"
            if k == "code" and r.random() < 0.4:
                cl += f"\n  ensures result == {r.choice(lit[t])}"
            if k == "code" and r.random() < 0.3:
                cl += "\n  loose (p, q) => true"
        loops = any(x + "(" in body or x.startswith("r.") and x + "(" in body for x in everyone)
        d = dec() if r.random() < (0.9 if loops else 0.2) else ""
        if n in steps:
            body = proof(n) + (f"  let z = {call(r.choice([x for x in everyone if rets[x]]), 'same', n)};\n" if r.random() < 0.3 else "") + "  return " + body + ";"
        out.append(f"fn {sig(n, ' -> ' + t)}{cl}{d}\n{{\n{body}\n}}\n")
    if face:
        p = "".join(", " + x + ": " + t for x, t in ps)
        t = rets.get("r.v")
        recv = "self"
        iface = "interface I {\n"
        if method:
            o = r.random() < 0.8
            iface += f"  {'open ' if o else ''}fn v(self{p}) -> {t}\n    {'property' if o else 'ensures'} {claim(t, 'r.v', '')}\n"
        if laws:
            iface += f"  law l(self{p})\n    ensures {claim(None, 'r.l', '')}\n"
        iface += "}\nstruct U { x: int }\nimplement I for U {\n"
        if method:
            own = f"\n    ensures {claim(t, 'r.v', '')}" if r.random() < 0.4 else ""
            body = value(t, "r.v")
            iface += f"  fn v(self{p}) -> {t}{own}{dec() if 'self.' in body or 'self,' in body else ''}\n  {{ {body} }}\n"
        if laws and r.random() < 0.6:
            b = proof("r.l")
            if r.random() < 0.5:
                b = b.replace("self.", "s.")
                b = "  let s: I = self;\n" + b
            iface += f"  law l(self{p}){dec() if r.random() < 0.6 else ''}\n  {{\n{b}  }}\n"
        out.append(iface + "}\n")
        recv = "r"
    if r.random() < 0.6:
        x = r.choice(everyone)
        s = "  let r: I = U(0);\n" if face else ""
        c = call(x, r.choice(["same", "same", "other"]), "wrong")
        s += f"  {c};\n" if rets[x] is None else f"  let z = {c};\n"
        out.append("fn wrong(" + ", ".join(x + ": " + t for x, t in ps) + f") -> int\n  ensures result == (if {R} {{ 1 }} else {{ 0 }})\n{{\n{s}  return 0;\n}}\n")
    return "\n".join(out)


# --- ring -------------------------------------------------------------------------------------------

def ring(r):
    """One to three functions in a circle, each of which rests on the next one: by a call in its body, by its contract, or by both.
    All say the same false thing. A proof that goes round the circle would accept it."""
    shape = r.choice([[("a", "int")], [("a", "int")], [("xs", "seq<int>")], [("xs", "seq<int>"), ("a", "int")]])
    key = "a" if shape[0][0] == "a" else "len(xs)"
    R = rare(r, key, key != "a") if r.random() < 0.85 else "a < 0" if key == "a" else "len(xs) * len(xs) == 81"
    size = r.choice([1, 1, 2, 2, 2, 3])
    names = ["f", "g", "h"][:size]
    kind = {n: r.choice(["def", "def", "steps", "steps", "lemma", "method", "law"]) for n in names}
    if sum(k == "method" for k in kind.values()) > 1 or sum(k == "law" for k in kind.values()) > 1:
        kind = {n: "def" if k in ("method", "law") else k for n, k in kind.items()}
    face = any(k in ("method", "law") for k in kind.values())
    generic = {n for n in names if kind[n] in ("def", "steps") and not face and r.random() < 0.15}
    ret = {n: None if kind[n] in ("lemma", "law") else r.choice(["int", "bool"]) for n in names}
    val = {"int": ["0", "1", "7"], "bool": ["false", "true"]}
    usual = {n: r.choice(val[ret[n]]) if ret[n] else None for n in names}
    same = ", ".join(n for n, _ in shape)
    sig = ", ".join(n + ": " + t for n, t in shape)

    def call(n, me):
        who = "self" if kind.get(me) in ("method", "law") else "r"
        if kind[n] in ("method", "law"):
            return f"{who}.{n}({same})"
        return f"{n}({(who + ', ') if face else ''}{same}{', ys' if n in generic and me in generic else ', [true]' if n in generic else ''})"

    def other(t, v):
        return r.choice([x for x in val[t] if x != v])
    lie = f"!({R})"
    parts = {}
    for i, n in enumerate(names):
        nxt = names[(i + 1) % size]
        t, clauses, proof, body = ret[n], [], "", usual[n]
        says = kind[nxt] == "def" or kind[nxt] == "method"           # can be named in a contract
        links = ["body"] + (["says", "says", "both"] if says and (nxt != n or kind[n] in ("def", "method")) else [])
        how = r.choice(links)
        odd = r.random() < 0.35 and t            # the lie is in what the body returns, and not in a fact about the input
        if how in ("says", "both"):
            m = call(nxt, n)
            if ret[nxt] == t and r.random() < 0.5:
                clauses.append(f"result == {m}")
                odd = odd or r.random() < 0.5
            elif ret[nxt] == "bool" and r.random() < 0.6:
                clauses.append(m)
            else:
                clauses.append(f"{m} == {usual[nxt]}")
        if how in ("body", "both") or r.random() < 0.3:
            m = call(nxt, n)
            cond = r.choice(["", R, R, {"a": "a > 0"}.get(key, "len(xs) > 0")])
            if kind[n] == "steps" and r.random() < 0.4 or t is None:
                step = f"let z = {m};" if ret[nxt] else m + ";"
                proof = f"  if {cond} {{ {step} }}\n" if cond and not ret[nxt] else f"  {step}\n"
            elif ret[nxt]:
                x = m if ret[nxt] == t and r.random() < 0.6 else f"{m} == {m}" if t == "bool" and r.random() < 0.5 else f"(if {m} == {usual[nxt]} {{ {usual[n]} }} else {{ {other(t, usual[n])} }})"
                body = f"if {cond} {{ {x} }} else {{ {usual[n]} }}" if cond else x
        if odd and body == usual[n]:
            body = f"if {R} {{ {other(t, usual[n])} }} else {{ {usual[n]} }}"
        if t is None or not odd:
            clauses.append(lie if r.random() < 0.8 or t is None else f"{lie} || result == {other(t, usual[n])}")
        elif r.random() < 0.6:
            clauses.append(f"result == {usual[n]}")
        if t and kind[n] == "steps" and r.random() < 0.5:
            clauses.append(f"result == {usual[n]}")
        if len(clauses) > 1 and r.random() < 0.4:
            clauses = [" && ".join(f"({c})" for c in clauses)]
        parts[n] = (clauses, proof, body)
    out, iface, impl = [], "", ""
    for n in names:
        clauses, proof, body = parts[n]
        t, k = ret[n], kind[n]
        word = "property" if k == "def" and r.random() < 0.7 or k == "method" else "ensures"
        cl = "".join(f"\n  {word} {c}" for c in clauses)
        runs = any(x + "(" in proof + (body or "") for x in names)
        dec = f"\n  decreases {r.choice(['0', key, key])}" if runs and r.random() < 0.9 else ""
        loose = "\n  loose (p, q) => true" if word == "ensures" and t and r.random() < 0.3 else ""
        if k in ("method", "law"):
            ret_ = f" -> {t}" if t else ""
            own = r.random() < 0.5 and t             # the lie is in the contract of the implementation, or in the promise
            iface += f"  {'open fn' if t else 'law'} {n}(self, {sig}){ret_}" + "".join(
                f"\n    {'property' if t else 'ensures'} {c}" for c in (clauses if not own else [lie])) + "\n"
            written = r.random() < 0.8 or t
            if t:
                impl += f"  fn {n}(self, {sig}){ret_}" + ("".join(f"\n    ensures {c}" for c in clauses) if own else "") + dec + f"\n  {{ {body} }}\n"
            elif written:
                if r.random() < 0.6:
                    proof = "  let s: I = self;\n" + proof.replace("self.", "s.").replace("(self", "(s")
                impl += f"  law {n}(self, {sig}){dec}\n  {{\n{proof}  }}\n"
            continue
        ps = ("r: I, " if face else "") + sig + (", ys: seq<T>" if n in generic else "")
        g = "<T>" if n in generic else ""
        if k == "lemma":
            out.append(f"lemma {n}({ps}){cl}{dec}\n{{\n{proof}}}\n")
        elif k == "def":
            out.append(f"fn {n}{g}({ps}) -> {t}{cl}{loose}{dec}\n{{ {body} }}\n")
        else:
            out.append(f"fn {n}{g}({ps}) -> {t}{cl}{loose}{dec}\n{{\n{proof}  return {body};\n}}\n")
    head = f"interface I {{\n{iface}}}\nstruct U {{ x: int }}\nimplement I for U {{\n{impl}}}\n" if face else ""
    if r.random() < 0.5 or generic:
        n = r.choice(sorted(generic) or names)
        s = ("  let r: I = U(0);\n" if face else "") + (f"  let z = {call(n, '')};\n" if ret[n] else f"  {call(n, '')};\n")
        out.append(f"fn wrong({sig}) -> bool\n  ensures result == ({R})\n{{\n{s}  return false;\n}}\n")
    return head + "".join(out)


# --- host -------------------------------------------------------------------------------------------

def host(r):
    kind = r.choice(["clock", "clock", "rand", "rand", "files", "files", "console"])
    steps, seen, state, imports = [], [], "k", {kind}
    wrap = r.random() < 0.35
    wraps = {}

    def op():
        """A call on the capability `state`: its text, and the type of what it gives besides the next state."""
        if kind == "clock":
            o = r.choice(["ticks", "ticks", "unix"])
            return f"clock.{o}({state})", "int"
        if kind == "rand":
            return f"rand.below({state}, {r.choice(['6', '1000', '1000', '1000000'])})", "int"
        if kind == "console":
            o = r.choice(["ready", "ready", "read_line"])
            return f"console.{o}({state})", "bool" if o == "ready" else "opt"
        o = r.choice(["write", "write", "delete", "read"])
        p = r.choice(["p", "p", '"a"'])
        return f"files.try_{o}({state}, {p}" + (", t)" if o == "write" else ")"), "opt" if o == "read" else "bool"

    typ = {"clock": "clock.Clock", "rand": "rand.Rand", "files": "files.Files", "console": "console.Console"}[kind]
    extra = ", p: string, t: string" if kind == "files" else ""
    shared = None
    helper = ""
    for i in range(r.choice([1, 2, 2, 3, 3])):
        c, t = op()
        if shared and r.random() < 0.6:
            c, t = shared[0].replace("(k,", f"({state},").replace("(k)", f"({state})"), shared[1]
        shared = shared or (c, t)
        if wrap and t != "opt" and not wraps:
            full = {"int": "int", "bool": "bool"}[t]
            b = c.replace(f"({state}", "(k")
            s = {"clock": "", "rand": "\n  ensures result.0 == k", "files": "", "console": "\n  ensures console.written(result.0) == console.written(k)\n  ensures console.pending(result.0) == console.pending(k)"}[kind]
            s = s or ("\n  ensures clock.last(result.0) >= clock.last(k)" if kind == "clock" else
                      "\n  ensures p in files.contents(k) ==> len(files.contents(result.0)) + 1 >= len(files.contents(k))")
            body = b if r.random() < 0.5 else f"return {b};"
            if r.random() < 0.3:
                body = f"let q = {b};\n  (q.0, {'q.1 + 1' if t == 'int' else '!q.1'})"
            helper = f"fn once(k: {typ}{extra}) -> ({typ}, {full}){s}\n  loose (p1, p2) => true\n{{\n  {body}\n}}\n\n"
            wraps[1] = t
        if wraps and r.random() < 0.8 and t == wraps[1]:
            c = f"once({state}{', p, t' if extra else ''})"
        v = f"x{i}"
        steps.append(f"  let {v} = {c};\n")
        seen.append((v + ".1", t))
        state = v + ".0"
    ints = [v for v, t in seen if t == "int"]
    bools = [v for v, t in seen if t == "bool"]
    if any(t == "opt" for _, t in seen):
        imports.add("option")
        bools += [f"option.is_some({v})" for v, t in seen if t == "opt"]

    def atom():
        if ints and (not bools or r.random() < 0.6):
            a, b = r.choice(ints), r.choice(ints + ["0", "7", "1000"])
            return f"{a} {r.choice(['==', '==', '!=', '<=', '<', '>='])} {b}" + r.choice(["", "", " + 1"])
        if bools:
            a, b = r.choice(bools), r.choice(bools)
            return r.choice([a, "!" + a, f"{a} == {b}", f"{a} ==> {b}"])
        return "true"
    say = r.choice([atom(), atom(), f"{atom()} || {atom()}", f"({atom()}) ==> ({atom()})", f"{atom()} || {atom()} || {atom()}"])
    num = len(ints) > 1 and r.random() < 0.4
    if num:
        a, b = r.sample(ints, 2)
        out, t, cl = f"{a} - {b}", "int", r.choice(["result.1 == 0", "result.1 == 0", "result.1 >= 0", "result.1 <= 0", "result.1 != 0"])
    else:
        out, t, cl = say, "bool", "result.1"
    st = {"clock": r.choice(["clock.last(result.0) == clock.last(k)", "clock.last(result.0) >= clock.last(k)"]),
          "rand": "result.0 == k",
          "console": "console.written(result.0) == console.written(k)",
          "files": r.choice(["files.contents(result.0) == files.contents(k)", "files.contents(result.0) == put(files.contents(k), p, t)",
                             "p in files.contents(result.0)", "files.contents(result.0) == remove(files.contents(k), p)"])}[kind]
    cls = [f"  ensures {st}\n"] if r.random() < 0.8 else []
    cls += [f"  ensures {cl}\n"] if r.random() < 0.85 else []
    cls += ["  loose (p1, p2) => true\n"] if r.random() < 0.6 or not cls else []
    return ("".join(f"import {i}\n" for i in sorted(imports)) + "\n" + helper
            + f"fn told(k: {typ}{extra}) -> ({typ}, {t})\n" + "".join(cls) + "{\n" + "".join(steps) + f"  return ({state}, {out});\n}}\n")


# --- context ----------------------------------------------------------------------------------------

DECLS = {
    "T": "enum T { Leaf(nat), Node(T) }\n",
    "Tree": "enum Tree { End, Fork(Tree, nat, Tree) }\n",
    "Box": "struct Box { n: nat, xs: seq<nat> }\n",
    "Rose": "struct Rose { v: nat, kids: seq<Rose> }\n",
    "Small": "struct Small { s: i32, b: Box }\n",
}
# name: (text, the types of its parameters, its result, what its requires say of {0}, {1}; the types it needs)
HELP = {
    "val": ("fn val(t: T) -> int { match t { Leaf(n) => n, Node(u) => match u { Leaf(n) => n, Node(_) => 0 } } }\n", ["T"], "int", None, ["T"]),
    "low": ("fn low(t: T) -> int\n  ensures result == val(t)\n  ensures result >= 0\n{\n  match t { Leaf(n) => { return n; } Node(u) => { match u { Leaf(n) => { return n; } Node(_) => { return 0; } } } }\n}\n", ["T"], "int", None, ["T", "val"]),
    "deep": ("fn deep(t: T) -> nat\n  decreases t\n{ match t { Leaf(n) => n, Node(u) => deep(u) } }\n", ["T"], "nat", None, ["T"]),
    "total": ("fn total(t: Tree) -> nat\n  decreases t\n{ match t { End => 0, Fork(l, n, r) => total(l) + n + total(r) } }\n", ["Tree"], "nat", None, ["Tree"]),
    "weigh": ("fn weigh(t: Tree) -> int\n  ensures result == total(t)\n{ return total(t); }\n", ["Tree"], "int", None, ["Tree", "total"]),
    "first": ("fn first(o: Rose) -> int\n  ensures result == (if len(o.kids) > 0 { o.kids[0].v } else { 0 })\n  ensures result >= 0\n{ if len(o.kids) > 0 { return o.kids[0].v; } return 0; }\n", ["Rose"], "int", None, ["Rose"]),
    "half": ("fn half(n: nat) -> nat\n  ensures result == n / 2\n{ return n / 2; }\n", ["nat"], "nat", None, []),
    "over": ("fn over(x: int) -> int\n  requires x > 400\n  ensures result == x\n  ensures result > 400\n{ return x; }\n", ["int"], "int", "{0} > 400", []),
    "above": ("fn above(x: int, y: int) -> int\n  requires x > y\n  ensures result == x - y && result > 0\n{ return x - y; }\n", ["int", "int"], "int", "{0} > {1}", []),
    "at": ("fn at(s: seq<int>, i: int) -> int\n  requires 0 <= i < len(s)\n  ensures result == s[i]\n{ return s[i]; }\n", ["seq<int>", "int"], "int", "0 <= {1} && {1} < len({0})", []),
    "share": ("fn share(x: int) -> int\n  requires x != 0\n  ensures result == 5040 / x\n{ return 5040 / x; }\n", ["int"], "int", "{0} != 0", []),
    "count": ("fn count(s: seq<int>, i: nat) -> nat\n  requires i <= len(s)\n  property result <= len(s) - i\n  decreases len(s) - i\n{ if i == len(s) { 0 } else { (if s[i] > 0 { 1 } else { 0 }) + count(s, i + 1) } }\n", ["seq<int>", "nat"], "nat", "{1} <= len({0})", []),
    "boxed": ("fn boxed(b: Box) -> int\n  ensures result == b.n + len(b.xs)\n{ return b.n + len(b.xs); }\n", ["Box"], "int", None, ["Box"]),
    "all_low": ("fn all_low(b: Box) -> bool\n  ensures result\n  ensures forall i in 0..len(b.xs): b.xs[i] >= 0\n{ return true; }\n", ["Box"], "bool", None, ["Box"]),
    "widen": ("fn widen(x: i32) -> i32\n  requires x < 1000\n  ensures result == x + 1\n{ return x + 1; }\n", ["i32"], "i32", "{0} < 1000", []),
    "one": ("fn one<X>(s: seq<X>, d: X) -> X\n  ensures result == (if len(s) > 0 { s[0] } else { d })\n{ if len(s) > 0 { return s[0]; } return d; }\n", ["seq<int>", "int"], "int", None, []),
    "held": ("fn held(m: map<int, nat>, k: int) -> nat\n  requires k in m\n  ensures result == m[k]\n{ return m[k]; }\n", ["map<int, nat>", "int"], "nat", "{1} in {0}", []),
    "far": ("lemma far(x: int)\n  requires x > 400\n  ensures x + x > 800\n{ }\n", ["int"], "proof", "{0} > 400", []),
    "sq": ("lemma sq(x: int)\n  ensures x * x >= 0\n{ }\n", ["int"], "proof", None, []),
    "down": ("lemma down(n: nat)\n  ensures 2 * n >= n\n  decreases n\n{ if n > 0 { down(n - 1); } }\n", ["nat"], "proof", None, []),
    "price": ("interface Rate {\n  open fn price(self, base: nat) -> nat\n    property result <= base\n  law kept(self, a: nat)\n    requires a > 30\n    ensures self.price(a) <= 2 * a - 30\n}\nstruct Off { p: nat }\nimplement Rate for Off {\n  fn price(self, base: nat) -> nat { if self.p > base { 0 } else { base - self.p } }\n}\nfn price(c: Rate, n: nat) -> nat\n  ensures result == c.price(n)\n{ return c.price(n); }\n", ["Rate", "nat"], "nat", None, []),
}


def context(r):
    used = set()

    def use(n):
        for d in HELP[n][4] if n in HELP else []:
            use(d)
        used.add(n)
    env0 = [("a", "int"), ("n", "nat"), ("xs", "seq<int>")] + [x for x in [("t", "T"), ("b", "Box"), ("w", "Tree"), ("m", "map<int, nat>"), ("i", "i32"), ("c", "bool"), ("o", "Rose")] if r.random() < 0.25]
    for _, t in env0:
        if t in DECLS:
            use(t)
    fresh = [0]

    def name():
        fresh[0] += 1
        return f"v{fresh[0]}"

    def simple(t, env):
        vs = [v for v, u in env if u == t or t == "int" and u == "nat"]
        if vs and r.random() < 0.75:
            return r.choice(vs)
        return {"int": r.choice(["0", "3", "-2", "500"]), "nat": r.choice(["0", "2", "450"]), "bool": r.choice(["true", "false"]),
                "seq<int>": r.choice(["[]", "[1, 2]", "[a]"]), "T": "Leaf(n)", "Tree": "End", "Box": "Box(n, [1])", "Rose": "Rose(n, [])",
                "map<int, nat>": "map_of([(1, 2)])", "i32": "5", "Rate": "Off(n)"}[t]

    def guarded(c, e, t, env):
        return f"(if {c} {{ {e} }} else {{ {simple(t, env)} }})"

    def e(t, env, d, chosen=None):
        """An expression of type t whose partial operations stand under the condition that they need."""
        if t in DECLS:
            use(t)
        if t == "Rate":
            use("price")
        if d <= 0 or not chosen and r.random() < 0.15:
            return simple(t, env)
        hs = [h for h, x in HELP.items() if x[2] == t or t == "int" and x[2] in ("nat", "i32")]
        if hs and (chosen or r.random() < 0.5):
            h = chosen or r.choice(hs)
            use(h)
            x = HELP[h]
            conds, args = [], []
            for p in x[1]:
                if p in ("nat", "T", "Box", "Tree", "Rose") and r.random() < (0.85 if chosen else 0.6):
                    # a value that is of the type only under a condition
                    v, k = simple("int", env), r.choice([0, 100, 700, 700])
                    q = f"{v} - {k}"
                    conds.append(f"{v} >= {k}")
                    if p in DECLS:
                        use(p)
                    args.append({"nat": q, "T": r.choice([f"Leaf({q})", f"Node(Leaf({q}))", f"Node(Node(Leaf({q})))"]),
                                 "Box": r.choice([f"Box({q}, [])", f"Box(0, [{q}])"]), "Rose": r.choice([f"Rose({q}, [])", f"Rose(0, [Rose({q}, [])])"]),
                                 "Tree": r.choice([f"Fork(End, {q}, End)", f"Fork(Fork(End, {q}, End), 0, End)"])}[p])
                elif p == "i32" and r.random() < 0.6:
                    v = simple("int", env)
                    conds.append(f"(0 <= {v} && {v} < 1000)")
                    args.append(f"to_i32({v})")
                else:
                    args.append(e(p, env, d - 1))
            if x[3]:
                conds.append(x[3].format(*args))
            c = f"{h}({', '.join(args)})"
            return guarded(" && ".join(conds), c, t, env) if conds else c
        if r.random() < 0.25:
            return f"(if {e('bool', env, d - 1)} {{ {e(t, env, d - 1)} }} else {{ {e(t, env, d - 1)} }})"
        if t == "int":
            return r.choice([lambda: f"({e('int', env, d - 1)} {r.choice('+-+-*')} {e('int', env, d - 1)})", lambda: f"len({e('seq<int>', env, d - 1)})",
                             lambda: f"({e('int', env, d - 1)} {r.choice('/%')} {r.choice(['2', '7', '-3'])})"])()
        if t == "nat":
            return r.choice([lambda: f"({e('nat', env, d - 1)} + {e('nat', env, d - 1)})", lambda: f"len({e('seq<int>', env, d - 1)})"])()
        if t == "bool":
            a, b = e("int", env, d - 1), e("int", env, d - 1)
            z = f"{a} {r.choice(['<', '<=', '==', '!='])} {b}"
            if r.random() < 0.3:
                use("over")
                v = simple("int", env)
                z = r.choice([f"({v} > 400 && over({v}) > {b})", f"({v} <= 400 || over({v}) > 0)", f"(!({v} > 400) || over({v}) == {b})"])
            return f"({z})"
        if t == "seq<int>":
            s = e(t, env, d - 1)
            return r.choice([f"({s} + [{e('int', env, d - 1)}])", f"(if len({s}) > 0 {{ {s}[1..] }} else {{ {s} }})"])
        if t == "map<int, nat>":
            return f"put({e(t, env, d - 1)}, {simple('int', env)}, {simple('nat', env)})"
        if t == "T":
            return r.choice([f"Leaf({e('nat', env, d - 1)})", f"Node({e('T', env, d - 1)})"])
        return simple(t, env)

    R = rare(r, "a")
    planted = [False]

    def stmts(env, d, pad):
        out, env = "", list(env)
        for _ in range(r.choice([1, 2, 2, 3])):
            o = r.random()
            if o < 0.5:
                v, t = name(), r.choice(["int", "int", "nat", "bool", "seq<int>", "map<int, nat>"])
                out += f"{pad}let {v}: {t} = {e(t, env, 3)};\n"
                env.append((v, t))
            elif o < 0.65:
                h = r.choice(["far", "sq", "down"])
                use(h)
                v = simple("nat" if h == "down" else "int", env)
                out += f"{pad}if {v} > 400 {{ {h}({v}); }}\n" if h == "far" else f"{pad}{h}({v});\n"
            elif o < 0.8 and d:
                out += f"{pad}if {e('bool', env, 2)} {{\n{stmts(env, d - 1, pad + '  ')}{pad}}}" + (f" else {{\n{stmts(env, d - 1, pad + '  ')}{pad}}}\n" if r.random() < 0.5 else "\n")
            elif o < 0.9 and d and any(t == "T" for _, t in env):
                v = r.choice([v for v, t in env if t == "T"])
                x, y = name(), name()
                out += f"{pad}match {v} {{\n{pad}  Leaf({x}) => {{\n{stmts(env + [(x, 'nat')], d - 1, pad + '    ')}{pad}  }}\n{pad}  Node({y}) => {{\n{stmts(env + [(y, 'T')], d - 1, pad + '    ')}{pad}  }}\n{pad}}}\n"
            elif d:
                j, s, h = name(), name(), simple("nat", env)
                inv = f"{pad}  invariant !({R})\n" if r.random() < 0.15 else ""
                out += (f"{pad}let mut {j}: nat = 0;\n{pad}let mut {s}: int = 0;\n{pad}while {j} < {h}\n{pad}  invariant {j} <= {h}\n{inv}{pad}  decreases {h} - {j}\n{pad}{{\n"
                        f"{stmts(env + [(j, 'nat'), (s, 'int')], d - 1, pad + '  ')}{pad}  {s} = {e('int', env + [(j, 'nat')], 1)};\n{pad}  {j} = {j} + 1;\n{pad}}}\n")
                env.append((s, "int"))
        if r.random() < 0.35 and not planted[0]:
            planted[0] = True
            out += f"{pad}assert !({R});\n"
        return out
    if r.random() < 0.5:
        # one call, where it is valid, and the false claim after it
        body = ""
        for _ in range(r.choice([1, 1, 2])):
            h = r.choice([h for h, x in HELP.items() if x[2] != "proof" for _ in range(3 if set(x[1]) & set(DECLS) else 1)])
            use(h)
            t = HELP[h][2]
            body += f"  let {name()}: {t} = {e(t, env0[:1], 2, h)};\n"
        planted[0] = True
        body += f"  assert !({R});\n" if r.random() < 0.5 else ""
        env0 = [(v, t) for v, t in env0 if t not in DECLS or t in used]
    else:
        body = stmts(env0, 2, "  ")
    tail = e("int", env0, 2) if r.random() < 0.3 else "0"
    lie = "" if planted[0] and r.random() < 0.7 else f"\n  ensures ({R}) ==> result == 1 && result == 2" if r.random() < 0.3 else f"\n  ensures !({R})"
    text = f"fn wrong({', '.join(v + ': ' + t for v, t in env0)}) -> int\n  ensures result == {tail}{lie}\n{{\n{body}  return {tail};\n}}\n"
    return "".join(t for d, t in DECLS.items() if d in used or d == "Box" and "Small" in used) + "".join(x[0] for h, x in HELP.items() if h in used) + text


# --- theory -----------------------------------------------------------------------------------------

LAWS = """
(s + t)[..len(s)] == s
(s + t)[len(s)..] == t
len(s + t) == len(s) + len(t)
len(s) > 0 ==> [s[0]] + s[1..] == s
len(s) > 2 ==> s[..2] + s[2..] == s
len(s) > 3 ==> s[1..3][1] == s[2]
len(s) > 3 ==> s[1..][1..] == s[2..]
len(s) > 0 && len(t) > 0 && s == t ==> s[0] == t[0]
s + [x] == s + [y] ==> x == y
[x] + s == [y] + t ==> x == y && s == t
s + t == t ==> len(s) == 0
(forall i in 0..len(s): s[i] >= 0) && len(s) > 1 ==> s[1] >= 0
(exists i in 0..len(s): s[i] == x) ==> len(s) > 0
len(s) == len(t) && (forall i in 0..len(s): s[i] == t[i]) ==> s == t
len(s[..0]) == 0
x / 7 * 7 + x % 7 == x
0 <= x % 7 && x % 7 < 7
0 <= x % -7 && x % -7 < 7
x / -7 * -7 + x % -7 == x
(x + 7) / 7 == x / 7 + 1
(x + 7) % 7 == x % 7
x >= 0 && y > 0 ==> x / y <= x
x / 2 + (x + 1) / 2 == x
(0 - x) / 2 == 0 - (x + 1) / 2
y > 0 ==> x % y < y
y > 0 && x == 3 * y ==> x % y == 0
x * x >= 0
x * y == y * x
x > y && y > 2 ==> x * y > 2 * y
x in put(m, x, n)
put(m, x, n)[x] == n
x != y && y in m ==> put(m, x, n)[y] == m[y]
len(put(m, x, n)) == len(m) + (if x in m { 0 } else { 1 })
len(remove(m, x)) == len(m) - (if x in m { 1 } else { 0 })
!(x in remove(m, x))
!(x in m) ==> remove(put(m, x, n), x) == m
x in m ==> put(m, x, m[x]) == m
x != y ==> put(put(m, x, 1), y, 2) == put(put(m, y, 2), x, 1)
x in m ==> len(m) > 0
(x in keys(m)) == (x in m)
len(keys(m)) == len(m)
x in m ==> m[x] >= 0
len(map_of([(x, 1), (y, 2)])) == (if x == y { 1 } else { 2 })
map_of([(x, 1), (y, 2)])[y] == 2
x in add(p, x)
len(add(p, x)) == len(p) + (if x in p { 0 } else { 1 })
len(remove(p, x)) <= len(p)
x in union(p, q) ==> x in p || x in q
x in inter(p, q) ==> x in p && x in q
x in diff(p, q) ==> x in p && !(x in q)
len(union(p, q)) + len(inter(p, q)) == len(p) + len(q)
len(diff(p, q)) == len(p) - len(inter(p, q))
subset(p, q) ==> len(p) <= len(q)
subset(p, q) && x in p ==> x in q
subset(p, q) && subset(q, p) ==> p == q
union(p, q) == union(q, p)
diff(p, p) == set_of([])
len(set_of([x, y])) == (if x == y { 1 } else { 2 })
len(sorted(p)) == len(p)
len(p) > 1 ==> sorted(p)[0] < sorted(p)[1]
len(p) > 0 ==> sorted(p)[0] in p
x in p ==> len(sorted(p)) > 0
len(p) > 0 && x in p ==> sorted(p)[0] <= x
sorted_keys(m) == sorted(keys(m))
len(m) > 1 ==> sorted_keys(m)[0] < sorted_keys(m)[1]
(forall z in p: z > 0) && x in p ==> x > 0
(exists z in p: z == x) == (x in p)
P(x, n) == P(y, k) ==> x == y && n == k
P(x, n).b == n
(P(x, n) with { a: y }) == P(y, n)
o.b >= 0
None == Some(x) ==> false
Some(x) == Some(y) ==> x == y
c == Some(x) ==> c != None
(match c { None => 0, Some(z) => z * 0 }) == 0
(match e { A(z) => z, B(z, w) => w + 1, C => 0 }) >= 0
e == A(n) ==> e != C
B(x, n) == B(y, k) ==> x == y
(match l { Nil => true, Cons(h, r) => r != l })
l == Cons(x, Nil) ==> l != Nil
Cons(x, l) == Cons(y, l) ==> x == y
code(char_of(65)) == 65
code(ch) >= 0 && code(ch) <= 1114111
code(ch) < 55296 || code(ch) > 57343
'a' < 'b'
ch < 'b' ==> code(ch) < 98
len("ab") == 2 && "ab"[0] == 'a'
"ab" + "c" == "abc"
"ab" == "ba" ==> false
i <= 2147483647 && i >= -2147483648
to_i64(i) == i
i < 100 && i > 0 ==> i * i < 10000
(x, n) == (y, k) ==> x == y
(x, n).1 == n
n - k <= n
n + k >= k
len(ss) > 0 ==> len(ss[0]) >= 0
len(ss) > 0 && s == ss[0] ==> ss[0] == s
[s] == [t] ==> s == t
len(nn) > 0 ==> nn[0] >= 0
len(mm) > 0 ==> x in mm[0] || !(x in mm[0])
bag(s, x) >= 0
bag(s + [x], x) == bag(s, x) + 1
bag(s, x) <= len(s)
len(s) == 0 ==> bag(s, x) == 0
id(s) == s
id(x) == x
""".strip().split("\n")
LAW_VARS = {"s": "seq<int>", "t": "seq<int>", "x": "int", "y": "int", "n": "nat", "k": "nat", "m": "map<int, nat>", "p": "set<int>", "q": "set<int>",
            "o": "P", "c": "Option<int>", "e": "E", "l": "L<int>", "ch": "char", "i": "i32", "ss": "seq<seq<int>>", "nn": "seq<nat>", "mm": "seq<map<int, nat>>"}
LAW_DECLS = [("P(", "struct P { a: int, b: nat }\n"), ("o.", "struct P { a: int, b: nat }\n"), ("Some", "enum Option<X> { None, Some(X) }\n"), ("c)", ""),
             ("A(", "enum E { A(nat), B(int, nat), C }\n"), ("B(", "enum E { A(nat), B(int, nat), C }\n"), ("Cons", "enum L<X> { Nil, Cons(X, L<X>) }\n"),
             ("bag(", "fn bag(s: seq<int>, x: int) -> nat\n  decreases len(s)\n{ if len(s) == 0 { 0 } else { bag(s[..len(s) - 1], x) + (if s[len(s) - 1] == x { 1 } else { 0 }) } }\n"),
             ("id(", "fn id<X>(v: X) -> X\n  ensures result == v\n{ return v; }\n")]


def change(r, e):
    """One small change of an expression, in place; False when nothing was changed."""
    ns = [n for _, n in lang.nodes(e)]
    for _ in range(12):
        n = r.choice(ns)
        k = n[0]
        if k == "bin":
            op = n[1]
            swaps = {"+": "-", "-": "+", "*": "+", "/": "%", "%": "/", "<": "<=", "<=": "<", ">": ">=", ">=": ">", "==": None, "!=": "==", "&&": "||", "||": "&&", "==>": "<==>"}
            if r.random() < 0.3 and op in ("-", "+", "<", "<=", "==>", "/"):
                n[2], n[3] = n[3], n[2]
                return True
            if swaps.get(op):
                n[1] = swaps[op]
                return True
            if op == "==>" or op == "&&":
                n[:] = copy.deepcopy(n[3] if r.random() < 0.7 else n[2])
                return True
        elif k == "int":
            n[1] += r.choice([-1, 1, 1, 2])
            return True
        elif k == "var":
            pairs = {"s": "t", "t": "s", "x": "y", "y": "x", "n": "k", "k": "n", "p": "q", "q": "p"}
            if n[1] in pairs:
                n[1] = pairs[n[1]]
                return True
        elif k == "slice" and (n[2] or n[3]):
            j = 2 if n[2] else 3
            n[j] = ["bin", "-", n[j], ["int", 1]] if r.random() < 0.3 else ["bin", "+", n[j], ["int", 1]]
            return True
        elif k == "quant":
            j = r.choice([3, 4])
            n[j] = ["bin", "+" if j == 3 else "-", n[j], ["int", 1]]
            return True
        elif k == "call" and n[1] in ("union", "inter", "diff", "put", "remove", "add"):
            sw = {"union": "inter", "inter": "diff", "diff": "union", "add": "remove"}
            if n[1] in sw:
                n[1] = sw[n[1]]
                return True
    return False


def theory(r):
    law = lang.Parser(r.choice(LAWS)).expr()
    for _ in range(r.choice([0, 1, 1, 1, 2])):
        change(r, law)
    if r.random() < 0.3:
        law = ["bin", r.choice(["==>", "&&", "||"]), lang.Parser(r.choice(LAWS)).expr(), law]
    text = lang.ex(law)
    free = {n[1] for _, n in lang.nodes(law) if n[0] == "var"}
    ps = [(v, t) for v, t in LAW_VARS.items() if v in free]
    decls = []
    for w, d in LAW_DECLS:
        if (w in text or any(t.split("<")[0] + " " in d or t.split("<")[0] + "<" in d for _, t in ps if t[0].isupper())) and d and d not in decls:
            decls.append(d)
    R = rare(r, "a")
    sig = ", ".join(["a: int"] + [v + ": " + t for v, t in ps])
    style = r.choice(["assert", "assert", "lemma", "code"])
    if style == "lemma":
        f = f"lemma wrong({sig})\n  requires {R}\n  ensures {text}\n{{ }}\n"
        names = ", ".join(["a"] + [v for v, _ in ps])
        f += f"fn use({sig}) -> int\n  ensures result == 0\n{{\n  if {R} {{ wrong({names}); }}\n  return 0;\n}}\n"
    elif style == "code" and "forall" not in text and "exists" not in text:
        f = f"fn wrong({sig}) -> bool\n  ensures ({R}) ==> result\n  ensures !({R}) ==> !result\n{{ if {R} {{ {text[1:-1] if text[0] == '(' and lang.ex(law) == text and law[0] == 'bin' else text} }} else {{ false }} }}\n"
    else:
        f = f"fn wrong({sig}) -> int\n  ensures result == 0\n{{\n  if {R} {{\n    assert {text};\n  }}\n  return 0;\n}}\n"
    return "".join(decls) + f


# --- mutants ----------------------------------------------------------------------------------------

def sites(prog, fn_only=None):
    """(Fn, node, type, variables in scope, is it code) for each expression of the program."""
    it = interp.Interp(prog, None)
    out = []
    for m, f, decl, im, tn in interp.entries(it):
        here = []
        types_.Typer(it, lambda e, t, env, code: here.append((f, e, t, dict(env), code))).fn(m, f, decl, tn)
        out += here
    return it, out


def key_of(r, env):
    """A number that the inputs decide, among the variables in scope: its text and whether it is a length."""
    ks = [(v, False) for v, t in env.items() if t in ("int", "nat") and v != "result"]
    ks += [(f"len({v})", True) for v, t in env.items() if isinstance(t, tuple) and t[0] == "seq" and v != "result"]
    return r.choice(ks) if ks else None


def block_of(r, f):
    """A block of the body of f, at random, and a place in it."""
    found = []

    def go(ss):
        found.append(ss)
        for s in ss:
            for b in {"ifs": s[2:4], "while": s[4:5], "matchs": [a[2] for a in s[2]] if s[0] == "matchs" else []}.get(s[0], []):
                if b is not None:
                    go(b)
    if f.body:
        go(f.body)
    ss = [b for b in found if b and b[0][0] != "final"] or found
    return r.choice(ss) if ss else None


def mutant(r, seeds):
    """A seed with one to three changes. Returns (text, the names of the functions changed, what was done)."""
    name, text = r.choice(seeds)
    prog = lang.parse(text)
    it, where = sites(prog)
    done, touched = [], set()
    for _ in range(r.choice([1, 1, 1, 2, 3])):
        how = r.choice(["canary", "canary", "canary", "claim", "hide", "hide", "hide", "tweak", "again", "drop", "measure", "claim2"])
        fns = [f for _, f, _, _, _ in interp.entries(it) if f.body is not None]
        f = r.choice(fns)
        params = {n: t for n, t in f.params if t != "self"}
        k = key_of(r, {n: types_.norm(t) for n, t in params.items()})
        if how in ("canary", "claim", "claim2", "again") and not k:
            continue
        cond = lang.Parser(rare(r, *k)).expr() if k else None
        if how == "canary":
            b = block_of(r, f)
            if not b or b[0][0] == "final" and len(b) == 1 and f.kind == "fn" and not f.of("ensures"):
                continue
            b.insert(r.randrange(len(b) + (b[-1][0] not in ("final", "return"))), ["assert", ["not", cond]])
        elif how == "claim":
            f.clauses.insert(0, ("ensures" if f.kind != "fn" or f.of("ensures") or len(f.body) > 1 else "property", ["not", cond]))
        elif how == "claim2":
            cs = [j for j, c in enumerate(f.clauses) if c[0] in ("ensures", "property")]
            if not cs:
                continue
            j = r.choice(cs)
            c = copy.deepcopy(f.clauses[j][1])
            if not change(r, c):
                continue
            f.clauses[j] = (f.clauses[j][0], ["bin", "&&", ["bin", "==>", cond, c], ["bin", "==>", ["not", copy.deepcopy(cond)], f.clauses[j][1]]])
        elif how == "hide":
            # a wrong value in the code, on few inputs
            c = [(f2, e, t, env) for f2, e, t, env, code in where if code and t in ("int", "nat", "bool", "lit") and f2.body is not None]
            if not c:
                continue
            f, e, t, env = r.choice(c)
            k = key_of(r, env)
            if not k:
                continue
            cond = lang.Parser(rare(r, *k)).expr()
            old = copy.deepcopy(e)
            bad = ["not", copy.deepcopy(old)] if t == "bool" else r.choice([["bin", "+", copy.deepcopy(old), ["int", 1]], ["int", r.choice([0, 1, 7])]])
            e[:] = ["if", cond, bad, old]
        elif how == "tweak":
            c = [(f2, e) for f2, e, t, env, code in where if f2.body is not None]
            f, e = r.choice(c)
            if not change(r, e):
                continue
        elif how == "again":
            # the function calls itself on the same values, on few inputs
            if f.tparams or any(t == "self" for _, t in f.params) or f.name not in it.root.fns:
                continue
            c = ["call", f.name, [["var", n] for n, _ in f.params]]
            if f.kind == "lemma":
                f.body.insert(0, ["ifs", cond, [["do", c]], None])
            elif f.body[-1][0] in ("final", "return"):
                f.body[-1][1] = ["if", cond, c, f.body[-1][1]]
            if not f.of("decreases"):
                f.clauses.append(("decreases", r.choice([["int", 0], lang.Parser(k[0]).expr()])))
        elif how == "drop":
            cs = [j for j, c in enumerate(f.clauses) if c[0] in ("requires", "ensures", "property")]
            if not cs:
                continue
            f.clauses.pop(r.choice(cs))
        elif how == "measure":
            cs = [j for j, c in enumerate(f.clauses) if c[0] == "decreases"]
            if not cs:
                continue
            j = cs[0]
            m = copy.deepcopy(f.clauses[j][1])
            f.clauses[j] = ("decreases", r.choice([["int", 0], ["bin", "-", ["int", 0], m] if m[0] != "tup" else m[1][0], ["tup", [["int", 0], m]] if m[0] != "tup" else m]))
        done.append(how)
        touched.add(f.name)
    return lang.show(prog), touched, name + " " + "+".join(done)


MAKERS = {"knot": knot, "ring": ring, "host": host, "context": context, "theory": theory}
