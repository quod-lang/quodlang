"""Plants a bug in the rules, one at a time, and asks quod whether it still proves the lemma concerned."""
import concurrent.futures as cf, os, shutil, subprocess, tempfile

BUGS = [
    ("a full row is counted at nine cells", "board", "filled(r, len(r)) == len(r)", "filled(r, len(r)) + 1 >= len(r)", "board", "kept_is_right"),
    ("a full row stays", "board", "if is_full(b[k - 1]) { [] } else { [b[k - 1]] }", "[b[k - 1]]", "board", "kept_is_right"),
    ("a piece may leave by the left", "board", "0 <= y && y < len(b) && 0 <= x && x < len(b[y]) && b[y][x] == 0", "0 <= y && y < len(b) && x < len(b[y]) && (x < 0 || b[y][x] == 0)", "pieces", "put_is_right"),
    ("two cells of the T are the same", "pieces", "if turn == 0 { Four(board_At(1, 0), board_At(0, 1), board_At(1, 1), board_At(2, 1)) }", None, "pieces", "four_cells"),
    ("the J turns the wrong way", "pieces", None, None, "pieces", "quarter_turns"),
    ("the last cell is not tested when a piece moves", "pieces", " && board.free(b, p.x + s.d.x, p.y + s.d.y)", "", "pieces", "placing_is_right"),
    ("a turn is not checked", "tetris", "Turn => Step(tried(g, g.piece with { turn: (g.piece.turn + 1) % 4 }), Silent)", "Turn => Step(g with { piece: g.piece with { turn: (g.piece.turn + 1) % 4 } }, Silent)", "tetris", "step_is_right"),
    ("the end is not seen", "tetris", "g.score + 100 * lines, !pieces.fits(b, at_top(g.next)), false", "g.score + 100 * lines, false, false", "tetris", "settling_is_right"),
    ("a line gives 10 points", "tetris", "g.score + 100 * lines", "g.score + 10 * lines", "tetris", "settling_is_right"),
    ("a move wins a point", "tetris", "g with { piece: p }", "g with { piece: p, score: g.score + 1 }", "tetris", "only_landing_changes_the_board"),
    ("the screen shows the piece in the next one's colour", "tetris", "{ g.piece.kind + 1 }", "{ g.next + 1 }", "tetris", "colour_is_true"),
    ("the next piece shown is not the one that comes", "tetris", "pieces.shape(g.next, 0), g.next + 1, s", "pieces.shape(g.piece.kind, 0), g.next + 1, s", "tetris", "next_shown"),
]
TS = "if turn == 0 { Four(At(1, 0), At(0, 1), At(1, 1), At(2, 1)) }"
BUGS[3] = BUGS[3][:2] + (TS, TS.replace("At(2, 1)", "At(1, 1)")) + BUGS[3][4:]
JS = "else if turn == 1 { Four(At(1, 0), At(2, 0), At(1, 1), At(1, 2)) }"
BUGS[4] = BUGS[4][:2] + (JS, "else if turn == 1 { Four(At(1, 0), At(1, 1), At(0, 2), At(1, 2)) }") + BUGS[4][4:]


def one(bug):
    what, module, old, new, where, lemma = bug
    with tempfile.TemporaryDirectory() as d:
        for f in ("board", "pieces", "tetris"):
            shutil.copy(f + ".quod", d)
        if old:
            p = os.path.join(d, module + ".quod")
            t = open(p, encoding="utf-8").read()
            assert t.count(old) == 1, (what, t.count(old))
            open(p, "w", encoding="utf-8", newline="\n").write(t.replace(old, new))
        r = subprocess.run(["quod", "check", where + ".quod", "--function", lemma, "--timeout", "4"], cwd=d, capture_output=True, text=True, encoding="utf-8")
        out = r.stdout + r.stderr
        return what, lemma, "accepted" if r.returncode == 0 else "REFUSED" if "proof obligation" in out else "?? " + out[:200]


if __name__ == "__main__":
    with cf.ThreadPoolExecutor(4) as pool:
        # without a bug, each of these lemmas is proved: else a refusal would say nothing
        for r in pool.map(one, [("no bug", None, None, None, w, l) for w, l in sorted({b[4:] for b in BUGS})]):
            assert r[2] == "accepted", r
        for r in pool.map(one, BUGS):
            print("%-52s %-32s %s" % r)
