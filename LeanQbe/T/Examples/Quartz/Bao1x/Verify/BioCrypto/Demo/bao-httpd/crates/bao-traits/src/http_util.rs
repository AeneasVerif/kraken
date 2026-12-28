//! Shared zero-allocation HTTP/1.1 constants, ETag matcher, and sticky-overflow scratch
//! writer used across `http-core`, `status-page`, and `src-browser`.
//!
//! All heavy formatting helpers (`push_byte`, `push_bytes`, `push_u32`, `push_u64`,
//! `push_str_json`, `etag_matches`) are marked `#[inline(never)]` so `bao-traits`'s
//! `opt-level = 3` profile never bloats downstream callers in VexRiscv's 16 KiB I-cache.

/// Cleartext HTTP security headers (strictly omits HSTS for plain HTTP Port 80).
pub const HTTP_SECURITY_HEADERS: &str = concat!(
    "X-Content-Type-Options: nosniff\r\n",
    "X-Frame-Options: DENY\r\n",
    "Referrer-Policy: no-referrer\r\n",
);

/// Full HTTPS security headers (cleartext trio + `Strict-Transport-Security`).
pub const HTTPS_SECURITY_HEADERS: &str = concat!(
    "X-Content-Type-Options: nosniff\r\n",
    "X-Frame-Options: DENY\r\n",
    "Referrer-Policy: no-referrer\r\n",
    "Strict-Transport-Security: max-age=31536000\r\n",
);

/// HTTP/1.1 `Connection: keep-alive` header terminator.
pub const CONN_KEEP_ALIVE_TAIL: &[u8] = b"Connection: keep-alive\r\n\r\n";

/// HTTP/1.1 `Connection: close` header terminator.
pub const CONN_CLOSE_TAIL: &[u8] = b"Connection: close\r\n\r\n";

const FALLBACK_500_BODY: &str = "Internal Server Error\n";

/// Canonical HTTPS `500 Internal Server Error` fallback carrying all 5 security headers
/// (`Cache-Control: no-store`, `X-Content-Type-Options`, `X-Frame-Options`, `Referrer-Policy`,
/// and `Strict-Transport-Security`).
pub const HTTPS_FALLBACK_500: &[u8] = concat!(
    "HTTP/1.1 500 Internal Server Error\r\n",
    "Content-Type: text/plain; charset=utf-8\r\n",
    "Content-Length: 22\r\n",
    "Cache-Control: no-store\r\n",
    "X-Content-Type-Options: nosniff\r\n",
    "X-Frame-Options: DENY\r\n",
    "Referrer-Policy: no-referrer\r\n",
    "Strict-Transport-Security: max-age=31536000\r\n",
    "Connection: close\r\n",
    "\r\n",
    "Internal Server Error\n",
)
.as_bytes();

/// RFC 9110 §9.3.2 header-only HTTPS `500 Internal Server Error` fallback for `HEAD` requests,
/// prefix-sliced from [`HTTPS_FALLBACK_500`] with zero duplicate `.rodata`.
pub const HTTPS_FALLBACK_500_HEAD: &[u8] =
    HTTPS_FALLBACK_500.split_at(HTTPS_FALLBACK_500.len() - FALLBACK_500_BODY.len()).0;

/// Trim leading and trailing RFC 9110 optional whitespace (`SP` / `HTAB`).
#[inline]
pub fn trim_ows(mut s: &[u8]) -> &[u8] {
    while let Some(&first) = s.first() {
        if first == b' ' || first == b'\t' {
            s = &s[1..];
        } else {
            break;
        }
    }
    while let Some(&last) = s.last() {
        if last == b' ' || last == b'\t' {
            s = &s[..s.len() - 1];
        } else {
            break;
        }
    }
    s
}

/// Strip an RFC 9110 §8.8.3 weak ETag prefix (`W/`), if present.
#[inline]
pub fn strip_weak_prefix(s: &[u8]) -> &[u8] {
    s.strip_prefix(b"W/").unwrap_or(s)
}

/// RFC 9110 §13.1.2 weak ETag comparison for `If-None-Match`.
///
/// Supports single strong/weak ETags (`"abc"`, `W/"abc"`), comma-separated
/// lists (`"x", "abc"`), and wildcard (`*`).
#[cold]
#[inline(never)]
pub fn etag_matches(if_none_match: &str, current_etag: &str) -> bool {
    let trimmed = trim_ows(if_none_match.as_bytes());
    if trimmed == b"*" {
        return true;
    }

    let target = strip_weak_prefix(trim_ows(current_etag.as_bytes()));
    let mut i = 0;

    while i < trimmed.len() {
        while i < trimmed.len() && (trimmed[i] == b' ' || trimmed[i] == b'\t' || trimmed[i] == b',')
        {
            i += 1;
        }
        if i >= trimmed.len() {
            break;
        }
        let start = i;
        let mut in_quotes = false;
        while i < trimmed.len() {
            let b = trimmed[i];
            if b == b'"' {
                in_quotes = !in_quotes;
            } else if b == b',' && !in_quotes {
                break;
            }
            i += 1;
        }
        let token = trim_ows(&trimmed[start..i]);
        if !token.is_empty() && strip_weak_prefix(token) == target {
            return true;
        }
    }
    false
}

/// Returned when a caller-provided scratch buffer is too small for the rendered output.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BufFull;

/// Two-digit ASCII decimal lookup table (`"00"`..`"99"`) for fast base-100 formatting.
pub const LUT_200: &[u8; 200] = b"\
00010203040506070809\
10111213141516171819\
20212223242526272829\
30313233343536373839\
40414243444546474849\
50515253545556575859\
60616263646566676869\
70717273747576777879\
80818283848586878889\
90919293949596979899";

const BILLION: u64 = 1_000_000_000;

/// Zero-allocation, zero-panic fixed scratch-buffer writer with sticky overflow tracking.
///
/// Uses a sticky `overflow` flag instead of per-call `Result` branching to keep
/// `riscv32imac` `.text` tiny while preserving strict `Err(BufFull)` reporting.
pub struct ScratchBuf<'a> {
    buf: &'a mut [u8],
    pos: usize,
    overflow: bool,
}

impl<'a> ScratchBuf<'a> {
    #[inline]
    pub fn new(buf: &'a mut [u8]) -> Self {
        Self {
            buf,
            pos: 0,
            overflow: false,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.pos
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.pos == 0
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.pos]
    }

    #[inline]
    pub fn finish(&self) -> Result<usize, BufFull> {
        if self.overflow {
            Err(BufFull)
        } else {
            Ok(self.pos)
        }
    }

    #[inline(never)]
    pub fn push_byte(&mut self, b: u8) {
        if self.overflow {
            return;
        }
        match self.buf.get_mut(self.pos) {
            Some(slot) => {
                *slot = b;
                self.pos += 1;
            }
            None => self.overflow = true,
        }
    }

    #[inline(never)]
    pub fn push_bytes(&mut self, data: &[u8]) {
        if self.overflow {
            return;
        }
        let Some(end) = self.pos.checked_add(data.len()) else {
            self.overflow = true;
            return;
        };
        match self.buf.get_mut(self.pos..end) {
            Some(dst) => {
                dst.copy_from_slice(data);
                self.pos = end;
            }
            None => self.overflow = true,
        }
    }

    #[inline]
    pub fn push_str(&mut self, s: &str) {
        self.push_bytes(s.as_bytes());
    }

    #[inline]
    pub fn push_conn_tail(&mut self, keep_alive: bool) {
        self.push_bytes(if keep_alive {
            CONN_KEEP_ALIVE_TAIL
        } else {
            CONN_CLOSE_TAIL
        });
    }

    #[cold]
    #[inline(never)]
    pub fn push_u32(&mut self, mut n: u32) {
        if n < 10 {
            self.push_byte(b'0' + n as u8);
            return;
        }
        if n < 100 {
            let d = (n as usize) * 2;
            self.push_bytes(&LUT_200[d..d + 2]);
            return;
        }
        let mut tmp = [0u8; 10];
        let mut i = tmp.len();
        for pair in tmp.chunks_exact_mut(2).rev() {
            if n >= 100 {
                let d = ((n % 100) as usize) * 2;
                n /= 100;
                pair[0] = LUT_200[d];
                pair[1] = LUT_200[d + 1];
                i -= 2;
            } else if n >= 10 {
                let d = (n as usize) * 2;
                pair[0] = LUT_200[d];
                pair[1] = LUT_200[d + 1];
                i -= 2;
                break;
            } else {
                pair[1] = b'0' + n as u8;
                i -= 1;
                break;
            }
        }
        if let Some(digits) = tmp.get(i..) {
            self.push_bytes(digits);
        }
    }

    /// Format `n < 1_000_000_000` as exactly 9 zero-padded ASCII decimal digits using 32-bit math.
    #[inline]
    fn push_u32_padded9(&mut self, mut n: u32) {
        let mut tmp = [0u8; 9];
        for pair in tmp[1..].chunks_exact_mut(2).rev() {
            let d = ((n % 100) as usize) * 2;
            n /= 100;
            pair[0] = LUT_200[d];
            pair[1] = LUT_200[d + 1];
        }
        tmp[0] = b'0' + (n % 10) as u8;
        self.push_bytes(&tmp);
    }

    #[cold]
    #[inline(never)]
    pub fn push_u64(&mut self, n: u64) {
        if n <= u64::from(u32::MAX) {
            self.push_u32(n as u32);
            return;
        }
        // Split once by 10^9 so all digit extraction stays in native 32-bit RV32M arithmetic
        // instead of calling software 64-bit `__udivdi3` per digit.
        let hi = n / BILLION;
        let lo = (n - hi * BILLION) as u32;
        if hi <= u64::from(u32::MAX) {
            self.push_u32(hi as u32);
        } else {
            let top = (hi / BILLION) as u32;
            let mid = (hi - u64::from(top) * BILLION) as u32;
            self.push_u32(top);
            self.push_u32_padded9(mid);
        }
        self.push_u32_padded9(lo);
    }

    #[inline]
    pub fn push_u16(&mut self, n: u16) {
        self.push_u32(u32::from(n));
    }

    #[inline]
    pub fn push_usize(&mut self, n: usize) {
        #[cfg(target_pointer_width = "32")]
        self.push_u32(n as u32);
        #[cfg(not(target_pointer_width = "32"))]
        self.push_u64(n as u64);
    }

    #[inline(never)]
    pub fn push_i16(&mut self, n: i16) {
        if n < 0 {
            self.push_byte(b'-');
        }
        self.push_u16(n.unsigned_abs());
    }

    /// Push a string prefix followed by an unsigned 32-bit decimal integer.
    #[inline(never)]
    pub fn push_str_u32(&mut self, s: &str, n: u32) {
        self.push_bytes(s.as_bytes());
        self.push_u32(n);
    }

    /// Push a string prefix followed by an unsigned 16-bit decimal integer.
    #[inline]
    pub fn push_str_u16(&mut self, s: &str, n: u16) {
        self.push_str_u32(s, u32::from(n));
    }

    /// Push a string prefix followed by an unsigned 64-bit decimal integer.
    #[inline(never)]
    pub fn push_str_u64(&mut self, s: &str, n: u64) {
        self.push_bytes(s.as_bytes());
        self.push_u64(n);
    }

    /// Push `prefix`, then scan `val` in contiguous clean runs, calling `emit` for each byte
    /// matching `pred`.
    #[inline(always)]
    pub fn push_runs(
        &mut self,
        prefix: &str,
        val: &str,
        pred: impl Fn(u8) -> bool,
        mut emit: impl FnMut(&mut Self, u8),
    ) {
        self.push_bytes(prefix.as_bytes());
        let mut rest = val.as_bytes();
        while let Some(pos) = rest.iter().position(|&b| pred(b)) {
            let Some((clean, tail)) = rest.split_at_checked(pos) else {
                break;
            };
            let Some((&b, after)) = tail.split_first() else {
                break;
            };
            self.push_bytes(clean);
            emit(self, b);
            rest = after;
        }
        self.push_bytes(rest);
    }

    /// Push a prefix followed by a quoted, RFC 8259 JSON-escaped string (`"..."`).
    #[cold]
    #[inline(never)]
    pub fn push_str_json(&mut self, prefix: &str, val: &str) {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        self.push_bytes(prefix.as_bytes());
        self.push_byte(b'"');
        self.push_runs(
            "",
            val,
            |b| b < 0x20 || b == b'"' || b == b'\\',
            |w, b| match b {
                b'"' | b'\\' => w.push_bytes(&[b'\\', b]),
                b'\x08' => w.push_bytes(b"\\b"),
                b'\x0c' => w.push_bytes(b"\\f"),
                b'\n' => w.push_bytes(b"\\n"),
                b'\r' => w.push_bytes(b"\\r"),
                b'\t' => w.push_bytes(b"\\t"),
                _ => w.push_bytes(&[
                    b'\\',
                    b'u',
                    b'0',
                    b'0',
                    HEX[(b >> 4) as usize],
                    HEX[(b & 0x0f) as usize],
                ]),
            },
        );
        self.push_byte(b'"');
    }
}

/// Write a complete HTTP/1.1 `405 Method Not Allowed` response into `scratch`.
///
/// Pass [`HTTPS_SECURITY_HEADERS`] for TLS responses or [`HTTP_SECURITY_HEADERS`] for
/// cleartext Port-80 responses (strictly omitting HSTS on plain HTTP).
#[cold]
#[inline(never)]
pub fn write_405_into(
    scratch: &mut [u8],
    keep_alive: bool,
    head_only: bool,
    allow: &str,
    sec_headers: &str,
) -> Result<usize, BufFull> {
    let mut w = ScratchBuf::new(scratch);
    w.push_str("HTTP/1.1 405 Method Not Allowed\r\nAllow: ");
    w.push_str(allow);
    w.push_str(
        "\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 19\r\nCache-Control: no-store\r\n",
    );
    w.push_str(sec_headers);
    w.push_conn_tail(keep_alive);
    if !head_only {
        w.push_str("Method Not Allowed\n");
    }
    w.finish()
}

/// Compact HTTPS `405 Method Not Allowed` (`Allow: GET, HEAD`) helper shared across
/// `http-core`, `status-page`, and `src-browser`.
#[cold]
#[inline(never)]
pub fn write_https_405_into(scratch: &mut [u8], keep_alive: bool) -> Result<usize, BufFull> {
    write_405_into(scratch, keep_alive, false, "GET, HEAD", HTTPS_SECURITY_HEADERS)
}

/// Write a complete HTTPS HTTP/1.1 `304 Not Modified` response into `scratch`.
///
/// Emits `ETag`, `Cache-Control`, optional `Vary: Accept-Encoding`, full
/// [`HTTPS_SECURITY_HEADERS`], and the `Connection` header terminator.
#[cold]
#[inline(never)]
pub fn write_304_into(
    scratch: &mut [u8],
    keep_alive: bool,
    etag: &str,
    cache_control: &str,
    vary_encoding: bool,
) -> Result<usize, BufFull> {
    let mut w = ScratchBuf::new(scratch);
    w.push_str("HTTP/1.1 304 Not Modified\r\nETag: ");
    w.push_str(etag);
    w.push_str("\r\nCache-Control: ");
    w.push_str(cache_control);
    w.push_str(if vary_encoding {
        "\r\nVary: Accept-Encoding\r\n"
    } else {
        "\r\n"
    });
    w.push_str(HTTPS_SECURITY_HEADERS);
    w.push_conn_tail(keep_alive);
    w.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn format_decimal_ref(mut n: u64, buf: &mut [u8]) -> &[u8] {
        let mut i = buf.len();
        loop {
            i -= 1;
            buf[i] = b'0' + (n % 10) as u8;
            n /= 10;
            if n == 0 {
                break;
            }
        }
        &buf[i..]
    }

    #[test]
    fn fallback_500_constants_have_all_https_security_headers_and_prefix_slice() {
        assert_eq!(HTTPS_FALLBACK_500.as_ptr(), HTTPS_FALLBACK_500_HEAD.as_ptr());
        let resp = core::str::from_utf8(HTTPS_FALLBACK_500).expect("utf8");
        let (hdrs, body) = resp.split_once("\r\n\r\n").expect("split");
        assert_eq!(body, "Internal Server Error\n");
        assert_eq!(body.len(), 22);
        assert!(hdrs.starts_with("HTTP/1.1 500 Internal Server Error\r\n"));
        assert!(hdrs.contains("Content-Type: text/plain; charset=utf-8\r\n"));
        assert!(hdrs.contains("Content-Length: 22\r\n"));
        assert!(hdrs.contains("Cache-Control: no-store\r\n"));
        assert!(hdrs.contains(HTTPS_SECURITY_HEADERS));
        assert!(hdrs.ends_with("Connection: close"));

        let head = core::str::from_utf8(HTTPS_FALLBACK_500_HEAD).expect("utf8");
        assert!(head.ends_with("\r\n\r\n"));
        assert_eq!(&head[..head.len() - 4], hdrs);
    }

    #[test]
    fn etag_matching_weak_list_wildcard_and_ows() {
        assert!(etag_matches("*", "\"abc\""));
        assert!(etag_matches("  \"abc\" \t", "\"abc\""));
        assert!(etag_matches("W/\"abc\"", "\"abc\""));
        assert!(etag_matches("\"abc\"", "W/\"abc\""));
        assert!(etag_matches("\"x\", W/\"abc\", \"z\"", "\"abc\""));
        assert!(etag_matches("\"a,b\", \"abc\"", "\"abc\""));
        assert!(!etag_matches("\"a,b\"", "\"b\""));
        assert!(!etag_matches("", "\"abc\""));
        assert!(!etag_matches(", ,", ""));
    }

    #[test]
    fn scratch_buf_numbers_json_and_sticky_overflow() {
        for v in [
            0u32,
            1,
            9,
            10,
            99,
            100,
            999,
            1_000,
            65_535,
            999_999_999,
            1_000_000_000,
            u32::MAX,
        ] {
            let mut out = [0u8; 16];
            let mut w = ScratchBuf::new(&mut out);
            w.push_u32(v);
            let n = w.finish().expect("fits");
            let mut ref_buf = [0u8; 16];
            assert_eq!(&out[..n], format_decimal_ref(u64::from(v), &mut ref_buf));
        }

        for v in [
            0u64,
            u64::from(u32::MAX),
            u64::from(u32::MAX) + 1,
            10_000_000_001,
            u64::from(u32::MAX) * BILLION + 999_999_999,
            (u64::from(u32::MAX) + 1) * BILLION + 1,
            u64::MAX,
        ] {
            let mut out = [0u8; 24];
            let mut w = ScratchBuf::new(&mut out);
            w.push_u64(v);
            let n = w.finish().expect("fits");
            let mut ref_buf = [0u8; 24];
            assert_eq!(&out[..n], format_decimal_ref(v, &mut ref_buf));
        }

        let mut out = [0u8; 64];
        let mut w = ScratchBuf::new(&mut out);
        w.push_str_json("k:", "a\"b\\c\n\r\t\x08\x0c\x01");
        let n = w.finish().expect("json fits");
        assert_eq!(
            &out[..n],
            br#"k:"a\"b\\c\n\r\t\b\f\u0001""#
        );

        // Sticky overflow: subsequent short writes must stay Err(BufFull).
        let mut tiny = [0u8; 4];
        let mut w = ScratchBuf::new(&mut tiny);
        w.push_str("12345");
        w.push_byte(b'x');
        assert_eq!(w.finish(), Err(BufFull));
    }

    #[test]
    fn shared_write_405_and_304_emit_exact_headers_and_respect_overflow() {
        let mut buf = [0u8; 512];
        let n = write_https_405_into(&mut buf, true).expect("405 fits");
        let resp = core::str::from_utf8(&buf[..n]).expect("utf8");
        let (hdrs, body) = resp.split_once("\r\n\r\n").expect("split");
        assert!(hdrs.starts_with("HTTP/1.1 405 Method Not Allowed\r\n"));
        assert!(hdrs.contains("Allow: GET, HEAD\r\n"));
        assert!(hdrs.contains("Content-Type: text/plain; charset=utf-8\r\n"));
        assert!(hdrs.contains("Content-Length: 19\r\n"));
        assert!(hdrs.contains("Cache-Control: no-store\r\n"));
        assert!(hdrs.contains(HTTPS_SECURITY_HEADERS));
        assert!(hdrs.ends_with("Connection: keep-alive"));
        assert_eq!(body, "Method Not Allowed\n");

        let n_head =
            write_405_into(&mut buf, false, true, "GET, HEAD", HTTP_SECURITY_HEADERS)
                .expect("head 405 fits");
        let head_resp = core::str::from_utf8(&buf[..n_head]).expect("utf8");
        let (hhdrs, hbody) = head_resp.split_once("\r\n\r\n").expect("split");
        assert!(hbody.is_empty());
        assert!(!hhdrs.contains("Strict-Transport-Security"));
        assert!(hhdrs.contains(HTTP_SECURITY_HEADERS));
        assert!(hhdrs.ends_with("Connection: close"));

        let n304 = write_304_into(&mut buf, true, "\"e1\"", "public, max-age=3600", true)
            .expect("304 fits");
        let s304 = core::str::from_utf8(&buf[..n304]).expect("utf8");
        assert!(s304.starts_with("HTTP/1.1 304 Not Modified\r\nETag: \"e1\"\r\n"));
        assert!(s304.contains("Cache-Control: public, max-age=3600\r\nVary: Accept-Encoding\r\n"));
        assert!(s304.contains(HTTPS_SECURITY_HEADERS));
        assert!(s304.ends_with("Connection: keep-alive\r\n\r\n"));

        let n304_novary =
            write_304_into(&mut buf, false, "\"e2\"", "public, max-age=86400", false)
                .expect("304 no-vary fits");
        let s304_nv = core::str::from_utf8(&buf[..n304_novary]).expect("utf8");
        assert!(!s304_nv.contains("Vary:"));
        assert!(s304_nv.contains("Cache-Control: public, max-age=86400\r\n"));
        assert!(s304_nv.ends_with("Connection: close\r\n\r\n"));

        let mut tiny = [0u8; 8];
        assert_eq!(write_https_405_into(&mut tiny, true), Err(BufFull));
        assert_eq!(
            write_304_into(&mut tiny, true, "\"e1\"", "public, max-age=3600", true),
            Err(BufFull)
        );
    }
}
