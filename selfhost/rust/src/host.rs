// A host to measure the compiler in Quod built to Rust: parse, load (no imports), type-check, then the
// Python and the Rust of the program. Natively (bin probe) and in WebAssembly (exports below).
use super::quod::quod_rt::{Seq, Map};
use super::{codegen, modules, parser, rust, typecheck};

fn chars(s: &str) -> Seq<char> { s.chars().collect() }

/// 0: done (the sizes of the generated texts), 1: parse error, 2: load error, 3: type errors.
/// The bundle: "\u{1}"-separated fields, the root text, then pairs (key, text) where key is
/// "local/<name>" or "lib/<name>". The imports are looked up there as selfquod.py looks them up on disk.
pub fn front(bundle: &str) -> (i64, usize) {
    let fields: Seq<&str> = bundle.split('\u{1}').collect();
    let src = fields[0];
    let files: Map<String, &str> = fields[1..].chunks(2).filter(|c| c.len() == 2).map(|c| (c[0].to_string(), c[1])).collect();
    let text = chars(src);
    let root = match parser::parse(&text) {
        parser::Outcome::Done { f0 } => f0,
        parser::Outcome::Rejected { .. } => return (1, 0),
    };
    let mut mods: Map<Seq<char>, modules::Source> = Map::new();
    let mut queue: Seq<Seq<char>> = root.imports.iter().map(|i| i.name.clone()).collect();
    let mut k = 0;
    while k < queue.len() {
        let n = queue[k].clone(); k += 1;
        if mods.contains_key(&n) { continue; }
        let name: String = n.iter().collect();
        let (local, text) = match (files.get(&format!("local/{}", name)), files.get(&format!("lib/{}", name))) {
            (Some(t), _) => (true, *t), (None, Some(t)) => (false, *t), _ => continue };
        let path = chars(&if local { format!("{}.quod", name) } else { format!("stdlib/{}.quod", name) });
        let src = match parser::parse(&chars(text)) {
            parser::Outcome::Done { f0 } => {
                queue.extend(f0.imports.iter().map(|i| i.name.clone()));
                modules::Source { path, local, library: !local, parsed: true, program: f0, error: Seq::new(), at: super::quod::quod_rt::Int::from(0) }
            }
            parser::Outcome::Rejected { f0, f1 } => modules::Source { path, local, library: !local, parsed: false,
                program: super::tree::Program { imports: Seq::new(), types: Seq::new(), fns: Seq::new() }, error: f0, at: f1 },
        };
        mods.insert(n, src);
    }
    let ld = modules::load(&chars("main.quod"), &chars("main"), &root, &mods);
    if !ld.ok { return (2, 0); }
    let c = typecheck::check_program(&ld.program);
    if !c.errs.is_empty() { return (3, c.errs.len()); }
    let py = codegen::module_code(&c.program, &chars(""), &chars("main.quod"), &chars(env!("QUOD_VERSION")), &chars("proved"));
    let rs = match rust::module_rust(&c.program, &chars("main.quod"), &chars(""), &chars("main.quod"), false, &chars(env!("QUOD_VERSION"))) {
        super::option::Result__string__string::Ok { f0 } => f0.len(),
        super::option::Result__string__string::Err { .. } => 0,
    };
    (0, py.len() + rs)
}

static mut BUF: Vec<u8> = Vec::new();

#[no_mangle]
pub extern "C" fn input(n: usize) -> *mut u8 {
    unsafe { BUF = vec![0u8; n]; BUF.as_mut_ptr() }
}

/// The status * 2^32 + the size, for the source in the input buffer.
#[no_mangle]
pub extern "C" fn run() -> i64 {
    let src = unsafe { String::from_utf8_lossy(&BUF).into_owned() };
    let (status, size) = front(&src);
    status * (1i64 << 32) + size as i64
}

// ---------- verification in a page: z3 is z3.wasm, reached through an import ----------

#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "quod")]
extern "C" {
    /// z3_eval(id, commands) of z3.wasm: the page reads the commands here, puts z3's answer in the
    /// buffer `reply` returns, and gives its length.
    fn z3_eval(id: u32, ptr: *const u8, len: usize) -> usize;
    /// z3_reset(id) of z3.wasm: a new context for the session.
    fn z3_reset(id: u32);
}

static mut REPLY: Vec<u8> = Vec::new();
static mut OUTPUT: Vec<u8> = Vec::new();

#[no_mangle]
pub extern "C" fn reply(n: usize) -> *mut u8 {
    unsafe { REPLY = vec![0u8; n]; REPLY.as_mut_ptr() }
}

#[cfg(target_arch = "wasm32")]
struct Page;

#[cfg(target_arch = "wasm32")]
impl super::driver::Z3 for Page {
    fn eval(&mut self, id: usize, commands: &str) -> String {
        unsafe {
            let n = z3_eval(id as u32, commands.as_ptr(), commands.len());
            String::from_utf8_lossy(&REPLY[..n]).into_owned()
        }
    }
    fn fresh(&mut self, id: usize) { unsafe { z3_reset(id as u32) } }
}

/// The bundle as for `run`; the report (what `selfquod.py check` prints) is in output/output_len.
/// The result: 0 verified, 1 rejected.
#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn check(timeout_ms: i64) -> i32 {
    std::panic::set_hook(Box::new(|info| unsafe { OUTPUT = format!("PANIC {}", info).into_bytes(); }));
    let bundle = unsafe { String::from_utf8_lossy(&BUF).into_owned() };
    let fields: Seq<&str> = bundle.split('\u{1}').collect();
    let mut local = Map::new();
    let mut library = Map::new();
    for c in fields[1..].chunks(2) {
        if c.len() < 2 { continue; }
        if let Some(n) = c[0].strip_prefix("local/") { local.insert(chars(n), (chars(&format!("{}.quod", n)), chars(c[1]))); }
        if let Some(n) = c[0].strip_prefix("lib/") { library.insert(chars(n), chars(c[1])); }
    }
    use super::{check, option};
    let int = super::quod::quod_rt::Int::from;
    let src = check::Sources { path: chars("main.quod"), text: chars(fields[0]), local, library };
    let settings = check::Settings { timeout: int(timeout_ms), budget: int(0), require_contracts: false, only: option::Option__string::None,
        cache: option::Option__string::None, version: Seq::new(), windows: false, skip_proofs: false, z3_missing: false, lock: option::Option__check__Lock::None };
    let z3: super::driver::Shared = std::rc::Rc::new(std::cell::RefCell::new(Page));
    let r = super::driver::verify(&src, &settings, z3, &super::driver::Call::default());
    let ok = r.loaded && super::report::verified(super::driver::diags(&r));
    unsafe { OUTPUT = super::driver::check_text(&r).into_bytes(); }
    if ok { 0 } else { 1 }
}

#[no_mangle]
pub extern "C" fn output() -> *const u8 { unsafe { OUTPUT.as_ptr() } }

#[no_mangle]
pub extern "C" fn output_len() -> usize { unsafe { OUTPUT.len() } }
