//! Zero-allocation, zero-panic, zero-float fixed scratch-buffer writer.
//!
//! Wraps [`bao_traits::http_util::ScratchBuf`] transparently (reusing its sticky-overflow
//! RV32 `__udivdi3`-free integer and RFC 8259 JSON formatters with zero duplicate codegen)
//! and adds Baochip-1x telemetry formatting helpers.

use core::ops::{Deref, DerefMut};

pub use bao_traits::http_util::BufFull;
use bao_traits::http_util::{LUT_200, ScratchBuf as BaseScratchBuf};

#[repr(transparent)]
pub struct ScratchBuf<'a>(BaseScratchBuf<'a>);

impl<'a> Deref for ScratchBuf<'a> {
    type Target = BaseScratchBuf<'a>;

    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<'a> DerefMut for ScratchBuf<'a> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<'a> ScratchBuf<'a> {
    #[inline]
    pub fn new(buf: &'a mut [u8]) -> Self {
        Self(BaseScratchBuf::new(buf))
    }

    /// Push a string prefix followed by tenths with 1 decimal place.
    #[inline(never)]
    pub fn push_str_tenths_u16(&mut self, s: &str, tenths: u16) {
        self.push_bytes(s.as_bytes());
        self.push_tenths_u16(tenths);
    }

    /// Format tenths with 1 decimal place (e.g. `385` -> `38.5`, `50` -> `5.0`).
    #[inline(never)]
    pub fn push_tenths_u16(&mut self, tenths: u16) {
        self.push_u16(tenths / 10);
        let frac = [b'.', b'0' + (tenths % 10) as u8];
        self.push_bytes(&frac);
    }

    /// Format signed tenths with 1 decimal place (e.g. `-52` -> `-5.2`, `425` -> `42.5`).
    #[inline(never)]
    pub fn push_tenths_i16(&mut self, tenths: i16) {
        if tenths < 0 {
            self.push_byte(b'-');
        }
        self.push_tenths_u16(tenths.unsigned_abs());
    }

    /// Format thousandths with 3 decimal places (e.g. `740` -> `0.740`, `1250` -> `1.250`).
    #[inline(never)]
    pub fn push_millis_u16(&mut self, millis: u16) {
        let whole = millis / 1000;
        let frac = millis % 1000;
        self.push_u16(whole);
        let d = ((frac % 100) as usize) * 2;
        let tail = [
            b'.',
            b'0' + (frac / 100) as u8,
            LUT_200[d],
            LUT_200[d + 1],
        ];
        self.push_bytes(&tail);
    }

    /// Format human-readable binary byte size (`B`, `KiB`, `MiB`, `GiB`) with zero floats.
    #[inline(never)]
    pub fn push_bytes_human(&mut self, bytes: u64) {
        if bytes < 1024 {
            self.push_u32(bytes as u32);
            self.push_str(" B");
            return;
        }
        let (shift, unit) = if bytes < (1 << 20) {
            (10u32, " KiB")
        } else if bytes < (1 << 30) {
            (20u32, " MiB")
        } else {
            (30u32, " GiB")
        };
        let whole = bytes >> shift;
        let rem = ((bytes >> (shift - 10)) & 0x3ff) as u32;
        let tenth = (rem * 10) >> 10;
        self.push_u64(whole);
        self.push_bytes(&[b'.', b'0' + tenth as u8]);
        self.push_str(unit);
    }

    /// Push a string prefix followed by a human-readable binary byte size.
    #[inline(never)]
    pub(crate) fn push_str_bytes_human(&mut self, s: &str, bytes: u64) {
        self.push_bytes(s.as_bytes());
        self.push_bytes_human(bytes);
    }

    /// Push a string prefix followed by a compact uptime string.
    #[inline(never)]
    pub(crate) fn push_str_uptime_compact(&mut self, s: &str, uptime_ms: u64) {
        self.push_bytes(s.as_bytes());
        self.push_uptime_compact(uptime_ms);
    }

    /// Format compact uptime (e.g. `3d 4h`, `12m 5s`, `42s`).
    #[inline(never)]
    pub fn push_uptime_compact(&mut self, uptime_ms: u64) {
        let total_secs = if uptime_ms <= u64::from(u32::MAX) {
            u64::from((uptime_ms as u32) / 1000)
        } else {
            uptime_ms / 1000
        };
        if total_secs < 60 {
            self.push_u32(total_secs as u32);
            self.push_byte(b's');
            return;
        }
        let (major, sep, minor, suf) = if total_secs < 3600 {
            let s = total_secs as u32;
            (u64::from(s / 60), "m ", s % 60, b's')
        } else if total_secs < 86_400 {
            let mins = (total_secs as u32) / 60;
            (u64::from(mins / 60), "h ", mins % 60, b'm')
        } else {
            let hours = total_secs / 3600;
            (hours / 24, "d ", (hours % 24) as u32, b'h')
        };
        self.push_u64(major);
        self.push_str_u32(sep, minor);
        self.push_byte(suf);
    }

    /// Format active BIO core mask (`0..=0x0f`) as `C0..C3` or `idle`.
    #[inline(never)]
    pub fn push_bio_cores(&mut self, mask: u8) {
        let mut any = false;
        let mut i = 0u8;
        while i < 4 {
            if (mask >> i) & 1 != 0 {
                if any {
                    self.push_byte(b' ');
                }
                let tag = [b'C', b'0' + i];
                self.push_bytes(&tag);
                any = true;
            }
            i += 1;
        }
        if !any {
            self.push_str("idle");
        }
    }

    /// Push `prefix`, then an optional `u16` with trailing `unit`, or `"N/A"` when `None`.
    #[inline(never)]
    pub(crate) fn push_str_opt_u16_or_na(&mut self, prefix: &str, val: Option<u16>, unit: &str) {
        self.push_bytes(prefix.as_bytes());
        match val {
            Some(v) => {
                self.push_u16(v);
                self.push_str(unit);
            }
            None => self.push_str("N/A"),
        }
    }

    /// Push `prefix`, then optional signed tenths `i16` with trailing `unit`, or `"N/A"` when `None`.
    #[inline(never)]
    pub(crate) fn push_str_opt_tenths_i16_or_na(
        &mut self,
        prefix: &str,
        val: Option<i16>,
        unit: &str,
    ) {
        self.push_bytes(prefix.as_bytes());
        match val {
            Some(t) => {
                self.push_tenths_i16(t);
                self.push_str(unit);
            }
            None => self.push_str("N/A"),
        }
    }

    /// Format the Baochip-1x I$/D$ cache summary (`16 KiB I$/D$` or `16 KiB I$ / <n> KiB D$`).
    #[inline(never)]
    pub(crate) fn push_cache_summary(&mut self, dcache_kib: u16) {
        if dcache_kib == 16 {
            self.push_str("16 KiB I$/D$");
        } else {
            self.push_str_u16("16 KiB I$ / ", dcache_kib);
            self.push_str(" KiB D$");
        }
    }

    /// Push a prefix followed by an HTML-escaped string.
    #[inline(never)]
    pub fn push_str_html(&mut self, prefix: &str, val: &str) {
        self.0.push_runs(
            prefix,
            val,
            |b| matches!(b, b'&' | b'<' | b'>' | b'"' | b'\''),
            |w, b| {
                w.push_bytes(match b {
                    b'&' => b"&amp;",
                    b'<' => b"&lt;",
                    b'>' => b"&gt;",
                    b'"' => b"&quot;",
                    _ => b"&#39;",
                });
            },
        );
    }

    /// Push a prefix followed by a control-sanitized plain-text string.
    ///
    /// Replaces ASCII C0 controls (`0x00..=0x1F`), `DEL` (`0x7F`), and UTF-8 C1
    /// control sequences (`U+0080..=U+009F`, encoded as `0xC2 0x80..=0x9F`) with
    /// a single ASCII space while preserving valid UTF-8 text (e.g. `·`, `°`, `—`).
    #[inline(never)]
    pub fn push_str_plain(&mut self, prefix: &str, val: &str) {
        self.push_bytes(prefix.as_bytes());
        let bytes = val.as_bytes();
        let mut start = 0usize;
        let mut i = 0usize;
        while let Some(&b) = bytes.get(i) {
            let skip = if b < 0x20 || b == 0x7f {
                1
            } else if b == 0xC2 && bytes.get(i + 1).is_some_and(|&n| (0x80..=0x9f).contains(&n)) {
                2
            } else {
                i += 1;
                continue;
            };
            if let Some(clean) = bytes.get(start..i) {
                self.push_bytes(clean);
            }
            self.push_byte(b' ');
            i += skip;
            start = i;
        }
        if let Some(rest) = bytes.get(start..) {
            self.push_bytes(rest);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fmt_u32(v: u32) -> [u8; 16] {
        let mut out = [0u8; 16];
        let mut w = ScratchBuf::new(&mut out);
        w.push_u32(v);
        let n = w.finish().expect("fits");
        assert!(n <= 10);
        out
    }

    #[test]
    fn push_u32_matches_core_formatting_edge_cases() {
        let cases = [
            0u32,
            1,
            9,
            10,
            11,
            42,
            99,
            100,
            101,
            999,
            1_000,
            9_999,
            10_000,
            65_535,
            99_999,
            100_000,
            999_999,
            1_000_000,
            123_456_789,
            999_999_999,
            1_000_000_000,
            2_147_483_647,
            2_147_483_648,
            u32::MAX - 1,
            u32::MAX,
        ];
        for v in cases {
            let mut out = [0u8; 16];
            let mut w = ScratchBuf::new(&mut out);
            w.push_u32(v);
            let n = w.finish().expect("u32 fits");
            let mut ref_buf = [0u8; 16];
            let ref_s = format_decimal_ref(u64::from(v), &mut ref_buf);
            assert_eq!(&out[..n], ref_s, "u32 mismatch for {v}");
            let _ = fmt_u32(v);
        }
    }

    #[test]
    fn push_u64_matches_core_formatting_across_all_chunk_boundaries() {
        let cases = [
            0u64,
            1,
            9,
            10,
            99,
            100,
            999_999_999,
            1_000_000_000,
            u64::from(u32::MAX),
            u64::from(u32::MAX) + 1,
            10_000_000_000,
            10_000_000_001,
            1_000_000_000_000,
            1_000_000_000_007,
            123_456_789_012_345_678,
            u64::from(u32::MAX) * 1_000_000_000,
            u64::from(u32::MAX) * 1_000_000_000 + 999_999_999,
            (u64::from(u32::MAX) + 1) * 1_000_000_000,
            (u64::from(u32::MAX) + 1) * 1_000_000_000 + 1,
            9_999_999_999_999_999_999,
            10_000_000_000_000_000_000,
            u64::MAX - 1,
            u64::MAX,
        ];
        for v in cases {
            let mut out = [0u8; 24];
            let mut w = ScratchBuf::new(&mut out);
            w.push_u64(v);
            let n = w.finish().expect("u64 fits");
            let mut ref_buf = [0u8; 24];
            let ref_s = format_decimal_ref(v, &mut ref_buf);
            assert_eq!(&out[..n], ref_s, "u64 mismatch for {v}");
        }
    }

    #[test]
    fn push_str_plain_sanitizes_c0_del_and_utf8_c1_controls_only() {
        let mut out = [0u8; 128];
        let mut w = ScratchBuf::new(&mut out);
        // Contains C0 (\x00, \x1b, \n), DEL (\x7f), C1 (U+0080, U+009B CSI, U+009F),
        // and valid non-ASCII UTF-8 (· U+00B7, ° U+00B0, — U+2014).
        let input = "A\x00B\x1b[31mC\x7fD\u{0080}E\u{009B}31mF\u{009F}G · 42.5 °C — OK";
        w.push_str_plain("P:", input);
        let n = w.finish().expect("fits");
        assert_eq!(
            core::str::from_utf8(&out[..n]).expect("valid utf8"),
            "P:A B [31mC D E 31mF G · 42.5 °C — OK"
        );
    }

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
}
