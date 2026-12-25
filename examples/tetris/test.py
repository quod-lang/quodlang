"""The tkinter window against `view`, then the three languages against each other, on the games of games.txt.

    python test.py --web      the page of the site only (web/build.sh first; needs node)
    python test.py            (build first: dotnet build cs -c Release, cargo build --release --manifest-path rust/Cargo.toml)
"""
import hashlib, os, subprocess, sys, threading, time
from record import EVENTS, tetris

HERE = os.path.dirname(os.path.abspath(__file__))
CS = ["dotnet", os.path.join(HERE, "cs", "bin", "Release", "net10.0", "Tetris.dll")]
RUST = [os.path.join(HERE, "rust", "target", "release", "tetris" + (".exe" if os.name == "nt" else ""))]
WASM = os.path.join(HERE, "..", "..", "site", "tetris", "tetris.wasm")
WEB = ["node", os.path.join(HERE, "web", "replay.mjs"), WASM, "games.txt"]
NAMES = {"L": "Left", "R": "Right", "T": "Up", "D": "Down", "S": "space", "P": "p", "N": "r"}


def games():
    with open("games.txt") as f:
        return [(int(s), k) for s, k in (l.split() for l in f)]


def line(s, sound):
    at = "".join(f"{c.x}{c.y}" for c in (s.next.a, s.next.b, s.next.c, s.next.d))
    return "|".join(["".join(chr(97 + c) for r in s.rows for c in r), at, str(s.next_colour), s.score, s.title, s.hint, type(sound).__name__])


def python_lines():
    out = []
    for seed, keys in games():
        g = tetris.begin(seed)
        for k in keys:
            step = tetris.step(g, EVENTS[k]())
            g = step.game
            out.append(line(tetris.view(g), step.sound))
    return out


def test_window(seconds):
    import tkinter as tk
    import window as W
    root, start, screens = tk.Tk(), time.time(), 0
    root.withdraw()
    for seed, keys in games():
        w, g = W.Window(root, seed), tetris.begin(seed)
        c = w.canvas
        for k in keys:
            if time.time() - start > seconds:
                break
            w.key(NAMES[k])
            g = tetris.step(g, EVENTS[k]()).game
            s = tetris.view(g)
            for y in range(20):
                for x in range(10):
                    assert c.itemcget(w.cells[y][x], "fill") == W.COLOURS[s.rows[y][x]], (seed, screens, x, y)
            assert [c.itemcget(i, "text") for i in (w.score, w.title, w.hint)] == [s.score, s.title, s.hint]
            assert all(c.itemcget(i, "fill") == W.COLOURS[s.next_colour] for i in w.next)
            screens += 1
        c.destroy()
    root.destroy()
    assert screens > 0
    print(f"tkinter: {screens} screens, each one what view says")


if __name__ == "__main__":
    os.chdir(HERE)
    if sys.argv[1:] == ["--window"]:
        test_window(35)
        sys.exit()
    # everything at once: the replays and the windows
    run = lambda c: subprocess.Popen(c, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    web = sys.argv[1:] == ["--web"]
    jobs = {} if web else {"C#": run(CS + ["--replay", "games.txt"]), "Rust": run(RUST + ["--replay", "games.txt"])}
    if web or os.path.exists(WASM):
        jobs["WebAssembly"] = run(WEB)
    tests = [] if web else [run([sys.executable, "test.py", "--window"]), run(CS + ["--test", "games.txt"]), run(RUST + ["--test", "games.txt"])]
    got = {}
    readers = [threading.Thread(target=lambda n=n, j=j: got.__setitem__(n, j.communicate()[0].decode().splitlines())) for n, j in jobs.items()]
    for t in readers: t.start()
    mine, bad = python_lines(), 0
    for t in readers: t.join()
    for name, theirs in got.items():
        n = sum(a != b for a, b in zip(mine, theirs)) + abs(len(mine) - len(theirs))
        bad += n
        print(f"Python and {name}: {len(mine)} screens, {n} different")
    for t in tests:
        text = t.communicate()[0].decode(errors="replace").strip()
        bad += t.returncode != 0
        print(text[-600:])
    sys.exit(bad > 0)
