# Tetris, with its rules proved

The rules, the draw and what the screen shows are written once in Quod, proved, then built to Python, C# and Rust.
Three small windows draw what `view` gives and pass the keys to `step`. They decide nothing.

- `board.quod`, `pieces.quod`, `tetris.quod`: every rule of the game.
- `window.py` (tkinter), `cs/` (Avalonia), `rust/` (egui): the windows. `gen/`, `cs/gen/` and `rust/src/` hold the generated code.
- `web/`: the same Rust as WebAssembly, for [the page where you can play it](https://quod-lang.github.io/quodlang/tetris/).
- `test.py`: drives the three windows, and compares the three languages on the games of `games.txt` (played by `record.py`).
- `bugs.py`: plants twelve bugs in the rules, one at a time; the proof refuses each of them.

## Who does what

Quod decides everything that happens in the game; the window draws and passes on. When you press the left arrow:

1. the window receives the key and calls it `Left`;
2. Quod (`step`) takes the game and `Left`, sees whether a wall or a filled cell is in the way, and returns the new game;
3. Quod (`view`) describes the screen: 20 rows of 10 colour numbers, the next piece, the score, the messages;
4. the window paints one square for each number.

Every 400 ms the window also sends `Down` by itself: that is the fall.

| Quod: written once, proved | The window: written in each language, tested |
|---|---|
| The shapes of the pieces and their turns | Which key does what |
| Walls, collisions, falls, laying a piece | The pace of 400 ms |
| The rows that go, and the score | The exact shades, the sizes, the fonts |
| The draw of the next piece | The number the draw starts from, taken from the clock |
| The end of the game, the pause, a new game | The tones themselves (Quod only says "a row" or "the end") |
| Which cell has which colour, the shadow included | Opening the window, and painting |

So a piece cannot go through a wall, whatever the game; a window can still swap left and right, or paint in the wrong
place. What Quod does not prove is kept to a thin layer that takes no decision about the game.

## Play

From this folder; the generated code is here, so `quod` is not needed to play.

    python window.py
    dotnet run --project cs -c Release
    cargo run --release --manifest-path rust/Cargo.toml

Arrows to move and turn, space to drop, P to pause, R to restart.

## Prove, and build again

    quod check tetris.quod --timeout 15
    quod build tetris.quod --target python -o gen
    quod build tetris.quod --target csharp -o cs/gen
    quod build tetris.quod --target rust -o rust/src

The check takes a few minutes the first time.

## What is proved, for every game, however long

- The piece never leaves the board and never covers a filled cell (`every_game`).
- Laying a piece adds exactly four cells and changes none of those already laid (`placing_is_right`).
- No full row is left, and exactly ten cells go for each full row (`clearing_is_right`).
- The score goes up by 100 for each row; moving, turning and pausing do not touch it.
- When a piece is laid, the game ends if, and only if, the next one has no room to enter (`settling_is_right`).
- A fall always stops, where the piece cannot go lower (`landed`).
- T, J and L turn by a true quarter; every piece is always four different cells.
- The computed screen tells the truth: every laid cell in its colour, the piece in its place, and the piece announced is
  the one that comes (`the_screen_is_true`, `the_next_is_true`).

## What is not

- **What the eye sees.** The windows and their libraries are tested, not proved: each cell drawn is compared with `view`.
  A test without a screen does not notice a missing font or a hidden window.
- **The pace and the keys** (400 ms, which key does what) are in the windows.
- **A fair draw.** Each draw is proved to be one of the seven pieces, not to give each of them as often.
- **That the shapes are the ones you expect.** They are a table, to be read.
- **The generated code and the solver** are part of what is trusted; this is why the three languages are compared.

Tried on Windows. The three libraries support macOS and Linux too, where these windows have not been tried. The tones are
for Windows, in Python and C#; elsewhere Python rings the system bell. The Rust window is silent.
