"""Tetris in a tkinter window (Windows, macOS, Linux). It decides nothing: it draws `view`, and passes the keys to `step`.

    python window.py
"""
import os, sys, threading, time
import tkinter as tk

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen"))
import tetris

CELL, BEAT = 30, 400
# 0 nothing, 1..7 the pieces (the colours of Pseudo.NET), 8..14 where the piece would land
COLOURS = ["#14161c", "#22d3ee", "#facc15", "#a855f7", "#22c55e", "#ef4444", "#3b82f6", "#f97316",
           "#1a3a42", "#403a1c", "#33234a", "#1a3a28", "#421f22", "#1d2c4a", "#422a1a"]
KEYS = {"Left": tetris.Left, "Right": tetris.Right, "Up": tetris.Turn, "Down": tetris.Down, "space": tetris.Drop,
        "p": tetris.Pause, "P": tetris.Pause, "r": tetris.Restart, "R": tetris.Restart}
TONES = {tetris.Line: [(800, 100)], tetris.End: [(150, 500)], tetris.Begin: [(440, 100), (660, 150)]}


class Window:
    def __init__(self, root, seed, play=lambda tones: None):
        self.root, self.game, self.play = root, tetris.begin(seed), play
        self.canvas = tk.Canvas(root, width=10 * CELL + 170, height=20 * CELL, bg="#0b0c10", highlightthickness=0)
        self.canvas.pack(padx=12, pady=12)
        self.cells = [[self.square(x * CELL, y * CELL, CELL) for x in range(10)] for y in range(20)]
        side = 10 * CELL + 24
        self.write(side, 14, "Score", 12, "#9ca3af")
        self.score = self.write(side, 34, "", 22, "white")
        self.write(side, 96, "Next", 12, "#9ca3af")
        self.next = [self.square(0, 0, 24) for _ in range(4)]
        self.write(side, 240, "← →  move\n↑  turn\n↓  down\nspace  drop\nP  pause\nR  restart", 11, "#9ca3af")
        self.title = self.canvas.create_text(5 * CELL, 9 * CELL, fill="white", font=("Segoe UI", 24, "bold"))
        self.hint = self.canvas.create_text(5 * CELL, 10 * CELL + 8, fill="#d1d5db", font=("Segoe UI", 12))
        self.show()

    def square(self, x, y, size):
        return self.canvas.create_rectangle(x + 1, y + 1, x + size - 1, y + size - 1, width=0)

    def write(self, x, y, text, size, colour):
        return self.canvas.create_text(x, y, text=text, anchor="nw", fill=colour, font=("Segoe UI", size))

    def key(self, name):
        if name in KEYS:
            self.on(KEYS[name]())

    def on(self, event):
        after = tetris.step(self.game, event)
        self.game = after.game
        self.show()
        if type(after.sound) in TONES:
            self.play(TONES[type(after.sound)])

    def show(self):
        s = tetris.view(self.game)
        for y, row in enumerate(s.rows):
            for x, colour in enumerate(row):
                self.canvas.itemconfigure(self.cells[y][x], fill=COLOURS[colour])
        for item, at in zip(self.next, (s.next.a, s.next.b, s.next.c, s.next.d)):
            x, y = 10 * CELL + 24 + at.x * 24, 126 + at.y * 24
            self.canvas.coords(item, x + 1, y + 1, x + 23, y + 23)
            self.canvas.itemconfigure(item, fill=COLOURS[s.next_colour])
        self.canvas.itemconfigure(self.score, text=s.score)
        self.canvas.itemconfigure(self.title, text=s.title)
        self.canvas.itemconfigure(self.hint, text=s.hint)


if __name__ == "__main__":
    root = tk.Tk()
    root.title("Tetris, proved in Quod (Python, tkinter)")
    root.configure(bg="#0b0c10")
    root.resizable(False, False)

    def play(tones):
        try:
            import winsound
            threading.Thread(target=lambda: [winsound.Beep(*t) for t in tones], daemon=True).start()
        except ImportError:
            root.bell()

    window = Window(root, time.time_ns() % 2147483648, play)
    root.bind("<Key>", lambda e: window.key(e.keysym))

    def beat():
        window.on(tetris.Down())
        root.after(BEAT, beat)
    root.after(BEAT, beat)
    # in the middle of the screen, before the other windows when it opens
    root.update_idletasks()
    w, h = root.winfo_reqwidth(), root.winfo_reqheight()
    root.geometry(f"+{(root.winfo_screenwidth() - w) // 2}+{max(0, (root.winfo_screenheight() - h) // 2 - 30)}")
    root.attributes("-topmost", True)
    root.after(1000, lambda: root.attributes("-topmost", False))
    root.focus_force()
    root.mainloop()
