//! Tetris in an egui window (Windows, macOS, Linux). It decides nothing: it draws `view`, and passes the keys to `step`.
//!
//!     cargo run --release                         the game
//!     cargo run --release -- --replay games.txt   the screens of recorded games, to compare with the other languages
//!     cargo run --release -- --test games.txt     the same games on the keyboard of the window, without a screen
#[allow(warnings)] mod board;
#[allow(warnings)] mod pieces;
#[allow(warnings)] mod strings;
#[allow(warnings)] mod tetris;

use eframe::egui::{self, Align2, Color32, FontId, Key, Rect, pos2, vec2};
use std::io::Write;
use std::time::{Duration, Instant};
use tetris::{Event, Game, Screen};

const CELL: f32 = 30.0;
const BEAT: Duration = Duration::from_millis(400);
/// 0 nothing, 1..7 the pieces (the colours of Pseudo.NET), 8..14 where the piece would land
const COLOURS: [u32; 15] = [
    0x14161c, 0x22d3ee, 0xfacc15, 0xa855f7, 0x22c55e, 0xef4444, 0x3b82f6, 0xf97316,
    0x1a3a42, 0x403a1c, 0x33234a, 0x1a3a28, 0x421f22, 0x1d2c4a, 0x422a1a,
];
const KEYS: [(Key, char, Event); 7] = [
    (Key::ArrowLeft, 'L', Event::Left), (Key::ArrowRight, 'R', Event::Right), (Key::ArrowUp, 'T', Event::Turn),
    (Key::ArrowDown, 'D', Event::Down), (Key::Space, 'S', Event::Drop), (Key::P, 'P', Event::Pause), (Key::R, 'N', Event::Restart),
];

fn colour(c: i64) -> Color32 {
    let [_, r, g, b] = COLOURS[c as usize].to_be_bytes();
    Color32::from_rgb(r, g, b)
}

fn cell(x: usize, y: usize) -> Rect {
    Rect::from_min_size(pos2(12.0 + x as f32 * CELL + 1.0, 12.0 + y as f32 * CELL + 1.0), vec2(CELL - 2.0, CELL - 2.0))
}

/// `front`: until when the window stays before the others, once open
struct Window { game: Game, next_beat: Instant, front: Option<Instant> }

impl Window {
    fn on(&mut self, e: &Event) { self.game = tetris::step(&self.game, e).game; }

    fn keys(&mut self, ctx: &egui::Context) {
        let pressed: Vec<Key> = ctx.input(|i| i.events.iter().filter_map(|e| match e {
            egui::Event::Key { key, pressed: true, .. } => Some(*key),
            _ => None,
        }).collect());
        for key in pressed {
            if let Some((_, _, e)) = KEYS.iter().find(|k| k.0 == key) { self.on(e); }
        }
    }

    fn draw(&self, ui: &egui::Ui) {
        let (p, s) = (ui.painter(), tetris::view(&self.game));
        p.rect_filled(ui.max_rect(), 0, Color32::from_rgb(11, 12, 16));
        for (y, row) in s.rows.iter().enumerate() {
            for (x, c) in row.iter().enumerate() { p.rect_filled(cell(x, y), 3, colour(*c)); }
        }
        let (side, grey) = (12.0 + 10.0 * CELL + 24.0, Color32::from_rgb(156, 163, 175));
        let write = |x: f32, y: f32, at: Align2, t: &str, size: f32, c: Color32| { p.text(pos2(x, 12.0 + y), at, t, FontId::proportional(size), c); };
        write(side, 14.0, Align2::LEFT_TOP, "Score", 16.0, grey);
        write(side, 34.0, Align2::LEFT_TOP, &text(&s.score), 28.0, Color32::WHITE);
        write(side, 96.0, Align2::LEFT_TOP, "Next", 16.0, grey);
        for at in [&s.next.a, &s.next.b, &s.next.c, &s.next.d] {
            let corner = pos2(side + at.x as f32 * 24.0 + 1.0, 12.0 + 126.0 + at.y as f32 * 24.0 + 1.0);
            p.rect_filled(Rect::from_min_size(corner, vec2(22.0, 22.0)), 3, colour(s.next_colour));
        }
        write(side, 240.0, Align2::LEFT_TOP, "← →  move\n↑  turn\n↓  down\nspace  drop\nP  pause\nR  restart", 14.0, grey);
        write(12.0 + 5.0 * CELL, 9.0 * CELL, Align2::CENTER_CENTER, &text(&s.title), 32.0, Color32::WHITE);
        write(12.0 + 5.0 * CELL, 10.0 * CELL + 8.0, Align2::CENTER_CENTER, &text(&s.hint), 16.0, Color32::from_rgb(209, 213, 219));
    }
}

impl eframe::App for Window {
    fn ui(&mut self, ui: &mut egui::Ui, _: &mut eframe::Frame) {
        self.keys(&ui.ctx().clone());
        if Instant::now() >= self.next_beat {
            self.on(&Event::Down);
            self.next_beat = Instant::now() + BEAT;
        }
        if self.front.is_some_and(|until| Instant::now() >= until) {
            self.front = None;
            ui.ctx().send_viewport_cmd(egui::ViewportCommand::WindowLevel(egui::WindowLevel::Normal));
        }
        self.draw(ui);
        ui.ctx().request_repaint_after(self.next_beat.saturating_duration_since(Instant::now()));
    }
}

fn text(s: &[char]) -> String { s.iter().collect() }

fn games(file: &str) -> Vec<(i64, String)> {
    std::fs::read_to_string(file).expect("the games").lines()
        .map(|l| l.split_once(' ').expect("a seed and keys")).map(|(s, k)| (s.parse().expect("a seed"), k.to_string())).collect()
}

fn event(k: char) -> &'static (Key, char, Event) { KEYS.iter().find(|e| e.1 == k).expect("a key") }

fn replay(file: &str) {
    let mut o = std::io::BufWriter::new(std::io::stdout());
    for (seed, keys) in games(file) {
        let mut g = tetris::begin(seed);
        for k in keys.chars() {
            let step = tetris::step(&g, &event(k).2);
            g = step.game;
            let s = tetris::view(&g);
            let rows: String = s.rows.iter().flat_map(|r| r.iter()).map(|c| (b'a' + *c as u8) as char).collect();
            let next: String = [&s.next.a, &s.next.b, &s.next.c, &s.next.d].iter().map(|c| format!("{}{}", c.x, c.y)).collect();
            writeln!(o, "{rows}|{next}|{}|{}|{}|{}|{:?}", s.next_colour, text(&s.score), text(&s.title), text(&s.hint), step.sound).unwrap();
        }
    }
}

/// What egui is asked to paint must be what `view` says
fn painted(shapes: &[egui::epaint::ClippedShape], s: &Screen) -> bool {
    let (mut rects, mut texts) = (std::collections::HashMap::new(), Vec::new());
    for shape in shapes {
        match &shape.shape {
            egui::Shape::Rect(r) => { rects.insert((r.rect.min.x as i32, r.rect.min.y as i32), r.fill); }
            egui::Shape::Text(t) => texts.push(t.galley.text().to_string()),
            _ => {}
        }
    }
    let cells = s.rows.iter().enumerate().all(|(y, row)| row.iter().enumerate().all(|(x, c)| {
        let r = cell(x, y);
        rects.get(&(r.min.x as i32, r.min.y as i32)) == Some(&colour(*c))
    }));
    cells && [&s.score, &s.title, &s.hint].iter().all(|t| t.is_empty() || texts.contains(&text(t)))
}

fn test(file: &str) {
    let (start, mut screens) = (Instant::now(), 0);
    let ctx = egui::Context::default();
    for (seed, keys) in games(file) {
        if start.elapsed().as_secs() > 40 { break; }
        let mut w = Window { game: tetris::begin(seed), next_beat: Instant::now(), front: None };
        let mut g = tetris::begin(seed);
        for k in keys.chars() {
            let (key, _, e) = event(k);
            let press = |pressed| egui::Event::Key { key: *key, physical_key: None, pressed, repeat: false, modifiers: Default::default() };
            let input = egui::RawInput {
                screen_rect: Some(Rect::from_min_size(pos2(0.0, 0.0), vec2(494.0, 624.0))),
                events: vec![press(true), press(false)],
                ..Default::default()
            };
            // once: run_ui may lay a frame out twice, and a key counts once
            let mut done = false;
            let out = ctx.run_ui(input, |ui| { if !done { w.keys(&ui.ctx().clone()); done = true; } w.draw(ui); });
            g = tetris::step(&g, e).game;
            assert!(painted(&out.shapes, &tetris::view(&g)), "DIFFERENT: seed {seed}, screen {screens}");
            screens += 1;
        }
    }
    assert!(screens > 0);
    println!("egui: {screens} screens, each one what view says");
}

fn main() -> eframe::Result {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["--replay", file] => { replay(file); Ok(()) }
        ["--test", file] => { test(file); Ok(()) }
        _ => {
            let seed = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() % 2147483648;
            let options = eframe::NativeOptions {
                viewport: egui::ViewportBuilder::default().with_inner_size([494.0, 624.0]).with_resizable(false).with_always_on_top(),
                centered: true,
                ..Default::default()
            };
            eframe::run_native("Tetris, proved in Quod (Rust, egui)", options,
                Box::new(move |_| Ok(Box::new(Window { game: tetris::begin(seed as i64), next_beat: Instant::now() + BEAT, front: Some(Instant::now() + Duration::from_secs(2)) }))))
        }
    }
}
