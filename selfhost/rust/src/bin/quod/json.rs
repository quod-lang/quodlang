// JSON for the commands that read it (contract cases, MCP messages): a parser, and a compact writer
// that escapes as System.Text.Json does with UnsafeRelaxedJsonEscaping (what the F# quod writes).

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    /// a number, as written
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
    /// JSON text written as it is (Utf8JsonWriter.WriteRawValue)
    Raw(String),
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self { Json::Obj(kv) => kv.iter().find(|(k, _)| k == key).map(|(_, v)| v), _ => None }
    }
    pub fn str(&self) -> Option<&str> { match self { Json::Str(s) => Some(s), _ => None } }
    pub fn items(&self) -> &[Json] { match self { Json::Arr(xs) => xs, _ => &[] } }
    pub fn int(&self) -> Option<i64> { match self { Json::Num(n) => n.parse().ok(), _ => None } }
}

pub fn parse(text: &str) -> Result<Json, String> {
    let cs: Vec<char> = text.chars().collect();
    let mut k = 0;
    let v = value(&cs, &mut k)?;
    skip(&cs, &mut k);
    if k != cs.len() { return Err(format!("unexpected '{}' at {}", cs[k], k)); }
    Ok(v)
}

fn skip(cs: &[char], k: &mut usize) { while *k < cs.len() && cs[*k].is_whitespace() { *k += 1; } }

fn value(cs: &[char], k: &mut usize) -> Result<Json, String> {
    skip(cs, k);
    if *k >= cs.len() { return Err("unexpected end".to_string()); }
    let lit = |k: &mut usize, w: &str, v: Json| -> Result<Json, String> {
        let n = w.chars().count();
        if cs[*k..].iter().take(n).collect::<String>() == w { *k += n; Ok(v) } else { Err(format!("unexpected '{}' at {}", cs[*k], k)) }
    };
    match cs[*k] {
        '{' => {
            *k += 1;
            let mut kv = Vec::new();
            skip(cs, k);
            if *k < cs.len() && cs[*k] == '}' { *k += 1; return Ok(Json::Obj(kv)); }
            loop {
                skip(cs, k);
                let key = match value(cs, k)? { Json::Str(s) => s, _ => return Err("a key must be a string".to_string()) };
                skip(cs, k);
                if *k >= cs.len() || cs[*k] != ':' { return Err("':' expected".to_string()); }
                *k += 1;
                kv.push((key, value(cs, k)?));
                skip(cs, k);
                if *k < cs.len() && cs[*k] == ',' { *k += 1; continue; }
                if *k < cs.len() && cs[*k] == '}' { *k += 1; return Ok(Json::Obj(kv)); }
                return Err("',' or '}' expected".to_string());
            }
        }
        '[' => {
            *k += 1;
            let mut xs = Vec::new();
            skip(cs, k);
            if *k < cs.len() && cs[*k] == ']' { *k += 1; return Ok(Json::Arr(xs)); }
            loop {
                xs.push(value(cs, k)?);
                skip(cs, k);
                if *k < cs.len() && cs[*k] == ',' { *k += 1; continue; }
                if *k < cs.len() && cs[*k] == ']' { *k += 1; return Ok(Json::Arr(xs)); }
                return Err("',' or ']' expected".to_string());
            }
        }
        '"' => {
            *k += 1;
            let mut s = String::new();
            while *k < cs.len() && cs[*k] != '"' {
                if cs[*k] == '\\' && *k + 1 < cs.len() {
                    *k += 1;
                    match cs[*k] {
                        'n' => s.push('\n'), 't' => s.push('\t'), 'r' => s.push('\r'), 'b' => s.push('\u{8}'), 'f' => s.push('\u{c}'),
                        'u' => {
                            let hex = |k: usize| -> Result<u32, String> {
                                let h: String = cs.get(k + 1..k + 5).ok_or("bad \\u")?.iter().collect();
                                u32::from_str_radix(&h, 16).map_err(|_| "bad \\u".to_string())
                            };
                            let mut c = hex(*k)?;
                            *k += 4;
                            // a surrogate pair
                            if (0xD800..0xDC00).contains(&c) && cs.get(*k + 1) == Some(&'\\') && cs.get(*k + 2) == Some(&'u') {
                                let lo = hex(*k + 2)?;
                                if (0xDC00..0xE000).contains(&lo) { c = 0x10000 + ((c - 0xD800) << 10) + (lo - 0xDC00); *k += 6; }
                            }
                            s.push(char::from_u32(c).unwrap_or('\u{FFFD}'));
                        }
                        c => s.push(c),
                    }
                } else { s.push(cs[*k]); }
                *k += 1;
            }
            if *k >= cs.len() { return Err("unterminated string".to_string()); }
            *k += 1;
            Ok(Json::Str(s))
        }
        't' => lit(k, "true", Json::Bool(true)),
        'f' => lit(k, "false", Json::Bool(false)),
        'n' => lit(k, "null", Json::Null),
        c if c == '-' || c.is_ascii_digit() => {
            let a = *k;
            *k += 1;
            while *k < cs.len() && (cs[*k].is_ascii_digit() || "+-.eE".contains(cs[*k])) { *k += 1; }
            Ok(Json::Num(cs[a..*k].iter().collect()))
        }
        c => Err(format!("unexpected '{}' at {}", c, k)),
    }
}

pub fn quote(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o += "\\\"", '\\' => o += "\\\\", '\n' => o += "\\n", '\r' => o += "\\r", '\t' => o += "\\t",
            '\u{8}' => o += "\\b", '\u{c}' => o += "\\f",
            c if (c as u32) < 0x20 || c == '\u{7f}' => o += &format!("\\u{:04X}", c as u32),
            // as System.Text.Json: a character outside the basic plane is written as its two surrogates
            c if (c as u32) > 0xFFFF => { let mut b = [0u16; 2]; for u in c.encode_utf16(&mut b) { o += &format!("\\u{:04X}", u); } }
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

pub fn compact(j: &Json) -> String {
    match j {
        Json::Null => "null".to_string(),
        Json::Bool(b) => b.to_string(),
        Json::Num(n) | Json::Raw(n) => n.clone(),
        Json::Str(s) => quote(s),
        Json::Arr(xs) => format!("[{}]", xs.iter().map(compact).collect::<Vec<_>>().join(",")),
        Json::Obj(kv) => format!("{{{}}}", kv.iter().map(|(k, v)| format!("{}:{}", quote(k), compact(v))).collect::<Vec<_>>().join(",")),
    }
}

/// Indented as System.Text.Json writes it (Indented = true): two spaces, the line end of the platform
pub fn pretty(j: &Json) -> String {
    let nl = if cfg!(windows) { "\r\n" } else { "\n" };
    let mut o = String::new();
    write_pretty(j, 0, nl, &mut o);
    o
}

fn write_pretty(j: &Json, depth: usize, nl: &str, o: &mut String) {
    let pad = |d: usize| "  ".repeat(d);
    match j {
        Json::Arr(xs) if xs.is_empty() => o.push_str("[]"),
        Json::Obj(kv) if kv.is_empty() => o.push_str("{}"),
        Json::Arr(xs) => {
            o.push('[');
            for (k, x) in xs.iter().enumerate() {
                if k > 0 { o.push(','); }
                o.push_str(nl); o.push_str(&pad(depth + 1)); write_pretty(x, depth + 1, nl, o);
            }
            o.push_str(nl); o.push_str(&pad(depth)); o.push(']');
        }
        Json::Obj(kv) => {
            o.push('{');
            for (k, (key, x)) in kv.iter().enumerate() {
                if k > 0 { o.push(','); }
                o.push_str(nl); o.push_str(&pad(depth + 1)); o.push_str(&quote(key)); o.push_str(": "); write_pretty(x, depth + 1, nl, o);
            }
            o.push_str(nl); o.push_str(&pad(depth)); o.push('}');
        }
        _ => o.push_str(&compact(j)),
    }
}
