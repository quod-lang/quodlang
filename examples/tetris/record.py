"""Plays games and writes them down in games.txt, for replay by the three languages: a seed, then the keys.

Two players: one at random, and one that looks for the best place (it fills rows; chance alone never does).
"""
import os, random, sys, time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen"))
import tetris, pieces

EVENTS = {"L": tetris.Left, "R": tetris.Right, "T": tetris.Turn, "D": tetris.Down, "S": tetris.Drop, "P": tetris.Pause, "N": tetris.Restart}


def worth(board, p):
    p = pieces.landed(board, p)
    full = {(p.x + c.x, p.y + c.y) for c in (lambda s: (s.a, s.b, s.c, s.d))(pieces.shape(p.kind, p.turn))}
    rows = [[board[y][x] != 0 or (x, y) in full for x in range(10)] for y in range(20)]
    lines = sum(all(r) for r in rows)
    rows = [[False] * 10] * lines + [r for r in rows if not all(r)]
    tops = [next((y for y in range(20) if rows[y][x]), 20) for x in range(10)]
    holes = sum(not rows[y][x] for x in range(10) for y in range(tops[x], 20))
    return 8 * lines - 8 * holes - sum(20 - t for t in tops) * 0.5 - 2 * sum(abs(a - b) for a, b in zip(tops, tops[1:]))


def best(g):
    found = []
    for turns in range(4):
        p = g.piece
        for _ in range(turns):
            q = pieces.Piece(p.kind, (p.turn + 1) % 4, p.x, p.y)
            p = q if pieces.fits(g.board, q) else p
        for way in (-1, 1):
            q, k = p, 0
            while pieces.fits(g.board, q):
                found.append((worth(g.board, q), "T" * turns + ("L" if way < 0 else "R") * k + "S"))
                q, k = pieces.Piece(q.kind, q.turn, q.x + way, q.y), k + 1
    return max(found)[1]


if __name__ == "__main__":
    rnd, out, start, lines, overs, steps = random.Random(7), [], time.time(), 0, 0, 0
    n = 0
    while time.time() - start < 40:
        n += 1
        seed, clever, keys = rnd.randrange(2 ** 31), n % 3 != 0, ""
        g, high = tetris.begin(seed), 0
        while len(keys) < 700 and not g.over:
            # the good player still presses a wrong key now and then
            todo = best(g) if clever and not g.paused and rnd.random() < 0.97 else rnd.choice("LLRRTTDDDDSPN" if rnd.random() < 0.1 else "LLRRTTDDDDDDS")
            if g.paused:
                todo = rnd.choice(["P", "LRTDS" + "P"])
            for k in todo:
                g = tetris.step(g, EVENTS[k]()).game
                high = max(high, g.score)
            keys += todo
        keys += "LRTDSPLN"    # after the end nothing moves, then a new game
        lines, overs, steps = lines + high // 100, overs + g.over, steps + len(keys)
        out.append(f"{seed} {keys}")
    with open("games.txt", "w", newline="\n") as f:
        f.write("\n".join(out) + "\n")
    print(f"{n} games, {steps} keys, {lines} lines cleared, {overs} games over")
