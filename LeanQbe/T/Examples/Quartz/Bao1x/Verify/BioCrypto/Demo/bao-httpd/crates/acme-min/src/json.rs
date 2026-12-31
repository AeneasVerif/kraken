use alloc::string::String;
use alloc::vec::Vec;

const MAX_DEPTH: usize = 16;

/// Append a JSON-quoted, properly escaped string to `out`.
pub fn push_json_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                // \u00XX
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let b = c as u8;
                out.push_str("\\u00");
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0f) as usize] as char);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn parse_string(&mut self) -> Option<String> {
        self.skip_ws();
        if self.next()? != b'"' {
            return None;
        }
        let mut out = String::new();
        while let Some(b) = self.next() {
            if b == b'"' {
                return Some(out);
            }
            if b == b'\\' {
                let esc = self.next()?;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xd800..=0xdbff).contains(&code) {
                            // UTF-16 high surrogate: must be followed by \uDC00..\uDFFF
                            if self.next()? != b'\\' || self.next()? != b'u' {
                                return None;
                            }
                            let low = self.parse_hex4()?;
                            if !(0xdc00..=0xdfff).contains(&low) {
                                return None;
                            }
                            let cp =
                                0x10000 + (((code - 0xd800) as u32) << 10) + ((low - 0xdc00) as u32);
                            out.push(char::from_u32(cp)?);
                        } else if let Some(ch) = char::from_u32(code as u32) {
                            out.push(ch);
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                }
            } else if b < 0x20 {
                return None;
            } else if b < 0x80 {
                out.push(b as char);
            } else {
                // Multi-byte UTF-8 sequence starting at pos - 1
                let start = self.pos - 1;
                let width = if (b & 0xe0) == 0xc0 {
                    2
                } else if (b & 0xf0) == 0xe0 {
                    3
                } else if (b & 0xf8) == 0xf0 {
                    4
                } else {
                    return None;
                };
                if start + width > self.bytes.len() {
                    return None;
                }
                let s = core::str::from_utf8(&self.bytes[start..start + width]).ok()?;
                out.push_str(s);
                self.pos = start + width;
            }
        }
        None
    }

    fn parse_hex4(&mut self) -> Option<u16> {
        if self.pos + 4 > self.bytes.len() {
            return None;
        }
        let mut val: u16 = 0;
        for _ in 0..4 {
            let b = self.next()?;
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => return None,
            };
            val = (val << 4) | d;
        }
        Some(val)
    }

    fn skip_string_raw(&mut self) -> Option<()> {
        if self.next()? != b'"' {
            return None;
        }
        while let Some(b) = self.next() {
            if b == b'"' {
                return Some(());
            }
            if b == b'\\' {
                let esc = self.next()?;
                match esc {
                    b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {}
                    b'u' => {
                        self.parse_hex4()?;
                    }
                    _ => return None,
                }
            } else if b < 0x20 {
                return None;
            }
        }
        None
    }

    /// Skip any JSON value and return its raw byte slice.
    fn skip_value(&mut self, depth: usize) -> Option<&'a [u8]> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.skip_ws();
        let start = self.pos;
        match self.peek()? {
            b'"' => {
                self.skip_string_raw()?;
            }
            b'{' => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                } else {
                    loop {
                        self.skip_ws();
                        self.skip_string_raw()?;
                        self.skip_ws();
                        if self.next()? != b':' {
                            return None;
                        }
                        self.skip_value(depth + 1)?;
                        self.skip_ws();
                        match self.next()? {
                            b',' => continue,
                            b'}' => break,
                            _ => return None,
                        }
                    }
                }
            }
            b'[' => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                } else {
                    loop {
                        self.skip_value(depth + 1)?;
                        self.skip_ws();
                        match self.next()? {
                            b',' => continue,
                            b']' => break,
                            _ => return None,
                        }
                    }
                }
            }
            b't' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"true") {
                    self.pos += 4;
                } else {
                    return None;
                }
            }
            b'f' => {
                if self.bytes.get(self.pos..self.pos + 5) == Some(b"false") {
                    self.pos += 5;
                } else {
                    return None;
                }
            }
            b'n' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"null") {
                    self.pos += 4;
                } else {
                    return None;
                }
            }
            b'-' | b'0'..=b'9' => {
                // RFC 8259 §6: -? (0 | [1-9][0-9]*) (\.[0-9]+)? ([eE][+-]?[0-9]+)?
                if self.peek() == Some(b'-') {
                    self.pos += 1;
                }
                match self.next()? {
                    b'0' => {}
                    b'1'..=b'9' => {
                        while matches!(self.peek(), Some(b'0'..=b'9')) {
                            self.pos += 1;
                        }
                    }
                    _ => return None,
                }
                if self.peek() == Some(b'.') {
                    self.pos += 1;
                    if !matches!(self.next(), Some(b'0'..=b'9')) {
                        return None;
                    }
                    while matches!(self.peek(), Some(b'0'..=b'9')) {
                        self.pos += 1;
                    }
                }
                if matches!(self.peek(), Some(b'e' | b'E')) {
                    self.pos += 1;
                    if matches!(self.peek(), Some(b'+' | b'-')) {
                        self.pos += 1;
                    }
                    if !matches!(self.next(), Some(b'0'..=b'9')) {
                        return None;
                    }
                    while matches!(self.peek(), Some(b'0'..=b'9')) {
                        self.pos += 1;
                    }
                }
            }
            _ => return None,
        }
        Some(&self.bytes[start..self.pos])
    }
}

/// Find the raw JSON value slice for a top-level key in a JSON object.
/// Validates the entire object to its closing `}` (rejecting truncated JSON,
/// trailing non-whitespace bytes, and duplicate occurrences of `key` per `PRO-15-03`).
pub fn find_raw_field<'a>(obj: &'a [u8], key: &str) -> Option<&'a [u8]> {
    let mut cur = Cursor::new(obj);
    cur.skip_ws();
    if cur.next()? != b'{' {
        return None;
    }
    cur.skip_ws();
    if cur.peek() == Some(b'}') {
        cur.pos += 1;
        cur.skip_ws();
        if cur.peek().is_some() {
            return None;
        }
        return None;
    }
    let mut found: Option<&'a [u8]> = None;
    loop {
        let k = cur.parse_string()?;
        cur.skip_ws();
        if cur.next()? != b':' {
            return None;
        }
        let val = cur.skip_value(0)?;
        if k == key {
            if found.is_some() {
                return None;
            }
            found = Some(val);
        }
        cur.skip_ws();
        match cur.next()? {
            b',' => continue,
            b'}' => break,
            _ => return None,
        }
    }
    cur.skip_ws();
    if cur.peek().is_some() {
        return None;
    }
    found
}

/// Extract a top-level JSON string field from an object.
pub fn find_string_field(obj: &[u8], key: &str) -> Option<String> {
    let raw = find_raw_field(obj, key)?;
    let mut cur = Cursor::new(raw);
    cur.parse_string()
}

/// Extract a top-level JSON array of strings from an object (e.g. `"authorizations"`),
/// bounded to at most `max_items` elements (`MED-3`).
pub fn find_string_array_field(obj: &[u8], key: &str, max_items: usize) -> Option<Vec<String>> {
    let raw = find_raw_field(obj, key)?;
    let mut cur = Cursor::new(raw);
    cur.skip_ws();
    if cur.next()? != b'[' {
        return None;
    }
    let mut out = Vec::new();
    cur.skip_ws();
    if cur.peek() == Some(b']') {
        return Some(out);
    }
    loop {
        if out.len() >= max_items {
            return None;
        }
        out.push(cur.parse_string()?);
        cur.skip_ws();
        match cur.next()? {
            b',' => continue,
            b']' => return Some(out),
            _ => return None,
        }
    }
}

/// Extract raw JSON object slices from a top-level array field (e.g. `"challenges"`),
/// bounded to at most `max_items` array entries (`MED-3`).
pub fn find_array_objects<'a>(obj: &'a [u8], key: &str, max_items: usize) -> Option<Vec<&'a [u8]>> {
    let raw = find_raw_field(obj, key)?;
    let mut cur = Cursor::new(raw);
    cur.skip_ws();
    if cur.next()? != b'[' {
        return None;
    }
    let mut out = Vec::new();
    let mut seen = 0usize;
    cur.skip_ws();
    if cur.peek() == Some(b']') {
        return Some(out);
    }
    loop {
        if seen >= max_items {
            return None;
        }
        seen += 1;
        let item = cur.skip_value(0)?;
        if item.first() == Some(&b'{') {
            out.push(item);
        }
        cur.skip_ws();
        match cur.next()? {
            b',' => continue,
            b']' => return Some(out),
            _ => return None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_acme_directory_and_challenges() {
        let dir = br#"{
            "meta": {"termsOfService": "https://example.com/tos"},
            "newNonce": "https://ca.local/new-nonce",
            "newAccount": "https://ca.local/new-acct",
            "newOrder": "https://ca.local/new-order"
        }"#;
        assert_eq!(
            find_string_field(dir, "newNonce").as_deref(),
            Some("https://ca.local/new-nonce")
        );
        assert_eq!(
            find_string_field(dir, "newOrder").as_deref(),
            Some("https://ca.local/new-order")
        );

        let authz = br#"{
            "status": "pending",
            "challenges": [
                {"type": "dns-01", "url": "https://ca.local/c/1", "token": "aaa"},
                {"type": "http-01", "status": "pending", "url": "https://ca.local/c/2", "token": "tok_123"}
            ]
        }"#;
        let chs = find_array_objects(authz, "challenges", 8).unwrap();
        assert_eq!(chs.len(), 2);
        assert_eq!(find_string_field(chs[1], "type").as_deref(), Some("http-01"));
        assert_eq!(
            find_string_field(chs[1], "token").as_deref(),
            Some("tok_123")
        );
        // `MED-3`: arrays exceeding `max_items` MUST be rejected before allocating beyond bound.
        assert!(find_array_objects(authz, "challenges", 1).is_none());
        let strs = br#"{"a":["x","y","z"]}"#;
        assert_eq!(find_string_array_field(strs, "a", 3).unwrap().len(), 3);
        assert!(find_string_array_field(strs, "a", 2).is_none());
    }

    #[test]
    fn reject_deep_nesting_without_panic() {
        let hostile = alloc::vec![b'['; 1024];
        assert!(find_string_field(&hostile, "a").is_none());
    }
}
