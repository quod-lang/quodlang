//! The rules of Tetris as WebAssembly: the Rust that quod generated for `../rust`, and three calls for the page.
#[allow(warnings)] #[path = "../../rust/src/board.rs"] mod board;
#[allow(warnings)] #[path = "../../rust/src/pieces.rs"] mod pieces;
#[allow(warnings)] #[path = "../../rust/src/strings.rs"] mod strings;
#[allow(warnings)] #[path = "../../rust/src/tetris.rs"] mod tetris;

use std::cell::RefCell;
use tetris::{Event, Game, Sound};

thread_local! {
    static GAME: RefCell<Game> = RefCell::new(tetris::begin(0));
    static SCREEN: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[unsafe(no_mangle)]
pub extern "C" fn begin(seed: u32) {
    GAME.with_borrow_mut(|g| *g = tetris::begin(seed as i64));
}

/// 0 Left, 1 Right, 2 Turn, 3 Down, 4 Drop, 5 Pause, 6 Restart; returns the sound: 0 Silent, 1 Line, 2 End, 3 Begin
#[unsafe(no_mangle)]
pub extern "C" fn step(event: u32) -> u32 {
    let e = match event {
        0 => Event::Left, 1 => Event::Right, 2 => Event::Turn, 3 => Event::Down, 4 => Event::Drop, 5 => Event::Pause, _ => Event::Restart,
    };
    GAME.with_borrow_mut(|g| {
        let s = tetris::step(g, &e);
        *g = s.game;
        match s.sound { Sound::Silent => 0, Sound::Line => 1, Sound::End => 2, Sound::Begin => 3 }
    })
}

/// What `view` says: 200 colours, the 4 cells of the next piece (x, y), its colour, then "score\ntitle\nhint".
/// Returns its length; `address` is where it is.
#[unsafe(no_mangle)]
pub extern "C" fn view() -> usize {
    let s = GAME.with_borrow(tetris::view);
    let mut out: Vec<u8> = s.rows.iter().flat_map(|r| r.iter()).map(|c| *c as u8).collect();
    for c in [&s.next.a, &s.next.b, &s.next.c, &s.next.d] { out.extend([c.x as u8, c.y as u8]); }
    out.push(s.next_colour as u8);
    let text = |t: &[char]| t.iter().collect::<String>();
    out.extend(format!("{}\n{}\n{}", text(&s.score), text(&s.title), text(&s.hint)).bytes());
    SCREEN.with_borrow_mut(|b| { *b = out; b.len() })
}

#[unsafe(no_mangle)]
pub extern "C" fn address() -> *const u8 { SCREEN.with_borrow(|b| b.as_ptr()) }
