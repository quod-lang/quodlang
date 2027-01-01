"""Makes a program smaller while a test of it holds."""
import copy
import time

import lang


def bodies(prog):
    """Every function of the program, those of interfaces and implementations included."""
    for k, x in prog.items:
        if k == "fn":
            yield x
        elif k in ("interface", "implement"):
            yield from x[-1]


def blocks(f):
    todo = [f.body] if f.body is not None else []
    while todo:
        ss = todo.pop()
        yield ss
        for s in ss:
            if s[0] == "ifs":
                todo += [b for b in s[2:4] if b is not None]
            elif s[0] == "while":
                todo.append(s[4])
            elif s[0] == "matchs":
                todo += [a[2] for a in s[2]]


def changes(prog):
    """Smaller programs, the boldest first: functions that change a copy in place, and say if they could."""
    for i in range(len(prog.items) - 1, -1, -1):
        yield lambda p, i=i: p.items.pop(i)
    for i in range(len(prog.imports)):
        yield lambda p, i=i: p.imports.pop(i)
    for j, f in enumerate(bodies(prog)):
        at = lambda p, j=j: list(bodies(p))[j]
        for i in range(len(f.clauses) - 1, -1, -1):
            yield lambda p, i=i, at=at: at(p).clauses.pop(i)
        for b, ss in enumerate(blocks(f)):
            for i in range(len(ss) - 1, -1, -1):
                yield lambda p, b=b, i=i, at=at: list(blocks(at(p)))[b].pop(i)
                if ss[i][0] == "ifs":
                    for w in (2, 3):
                        if ss[i][w] is not None:
                            def lift(p, b=b, i=i, w=w, at=at):
                                x = list(blocks(at(p)))[b]
                                x[i:i + 1] = x[i][w]
                            yield lift
    for j, f in enumerate(bodies(prog)):
        for root in ["body"] + list(range(len(f.clauses))):
            tree = f.body if root == "body" else f.clauses[root][1]
            if tree is None:
                continue
            for path, n in list(lang.nodes(tree)):
                for new in smaller(n):
                    def put(p, j=j, root=root, path=path, new=new):
                        g = list(bodies(p))[j]
                        t = g.body if root == "body" else g.clauses[root][1]
                        for i in path:
                            t = t[i]
                        t[:] = copy.deepcopy(new)
                    yield put


def smaller(n):
    k = n[0]
    if k == "if":
        yield n[2]
        yield n[3]
    if k == "bin" and n[1] in ("+", "-", "*", "&&", "||", "==>"):
        yield n[3]
        yield n[2]
    if k in ("bin", "not", "quant", "quantin") and (k != "bin" or n[1] not in ("+", "-", "*", "/", "%")):
        yield ["bool", True]
    if k == "bin" and n[1] in ("+", "-", "*", "/", "%"):
        yield ["int", 0]
    if k in ("call", "method", "idx", "match"):
        yield ["int", 0]
        yield ["bool", True]
    if k == "list" and n[1]:
        yield ["list", []]


def reduce(prog, holds, seconds=90, log=None):
    """The smallest program found for which `holds`, a test that may be slow."""
    end, tried, seen = time.time() + seconds, 0, set()
    again = True
    while again and time.time() < end:
        again = False
        todo = list(changes(prog))
        i = 0
        while i < len(todo) and time.time() < end:
            p = copy.deepcopy(prog)
            i += 1
            try:
                todo[i - 1](p)
                text = lang.show(p)
                if text in seen:
                    continue
                seen.add(text)
                p = lang.parse(text)
            except (lang.Bad, IndexError, TypeError):
                continue
            tried += 1
            if holds(p):
                prog, again = p, True
                todo, i = list(changes(prog)), max(0, i - 2)
    return prog, tried
