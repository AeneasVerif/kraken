//! Thin `#![no_std]`, `#![forbid(unsafe_code)]` FIPS 180-4 SHA-512 wrapper over
//! locked `sha2` (`0.10.9`, `force-soft-compact`).

use sha2::Digest;

/// Streaming FIPS 180-4 SHA-512 hasher (resets internal state on `finalize` and `Drop`).
pub struct Sha512 {
    inner: sha2::Sha512,
}

impl Default for Sha512 {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Sha512 {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Sha512 {
    /// Initialize a new FIPS 180-4 SHA-512 context.
    #[inline]
    pub fn new() -> Self {
        Self {
            inner: sha2::Sha512::new(),
        }
    }

    /// Reset internal chaining state and scrub the 128-byte internal block buffer.
    #[inline]
    pub fn zeroize(&mut self) {
        Digest::reset(&mut self.inner);
        self.inner.update(&[0u8; 127]);
        self.inner.update(&[0u8; 1]);
        Digest::reset(&mut self.inner);
        core::hint::black_box(&mut self.inner);
    }

    /// Absorb `data` into the SHA-512 stream.
    #[inline]
    pub fn update(&mut self, data: &[u8]) {
        self.inner.update(data);
    }

    /// Finalize SHA-512 directly into caller-owned `out` in place, resetting `self`.
    #[inline(never)]
    pub fn finalize_into(&mut self, out: &mut [u8; 64]) {
        Digest::finalize_into_reset(&mut self.inner, out.into());
    }

    /// Finalize SHA-512, returning the 64-byte digest and resetting internal state.
    #[inline(never)]
    pub fn finalize(mut self) -> [u8; 64] {
        let mut out = [0u8; 64];
        self.finalize_into(&mut out);
        out
    }
}

/// One-shot FIPS 180-4 SHA-512 over a sequence of byte slices (zero heap allocation).
#[inline(never)]
pub fn sha512_slices(parts: &[&[u8]]) -> [u8; 64] {
    let mut h = Sha512::new();
    for p in parts {
        h.update(p);
    }
    let mut out = [0u8; 64];
    h.finalize_into(&mut out);
    out
}

/// One-shot FIPS 180-4 SHA-512 over a single byte slice.
#[inline]
pub fn sha512(data: &[u8]) -> [u8; 64] {
    sha512_slices(&[data])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex64(s: &str) -> [u8; 64] {
        assert_eq!(s.len(), 128);
        let mut out = [0u8; 64];
        for i in 0..64 {
            out[i] = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).unwrap();
        }
        out
    }

    #[test]
    fn nist_empty() {
        let expected = hex64(
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
             47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e",
        );
        assert_eq!(sha512(b""), expected);
    }

    #[test]
    fn nist_abc() {
        let expected = hex64(
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
        );
        assert_eq!(sha512(b"abc"), expected);
        assert_eq!(sha512_slices(&[b"a", b"", b"b", b"c"]), expected);
    }

    #[test]
    fn nist_112_bytes() {
        let msg = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
                    ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        assert_eq!(msg.len(), 112);
        let expected = hex64(
            "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018\
             501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909",
        );
        assert_eq!(sha512(msg), expected);
        // Verify chunked streaming across 112-byte boundary (triggers 2-block finalization)
        let mut h = Sha512::new();
        for chunk in msg.chunks(17) {
            h.update(chunk);
        }
        assert_eq!(h.finalize(), expected);
    }

    #[test]
    fn boundary_128_bytes_and_multiblock() {
        // 128-byte exact block of 'a's
        let msg128 = [b'a'; 128];
        let expected128 = hex64(
            "b73d1929aa615934e61a871596b3f3b33359f42b8175602e89f7e06e5f658a24\
             3667807ed300314b95cacdd579f3e33abdfbe351909519a846d465c59582f321",
        );
        let d128 = sha512(&msg128);
        assert_eq!(d128, expected128);
        assert_eq!(
            d128,
            sha512_slices(&[&msg128[..50], &msg128[50..127], &msg128[127..]])
        );
        // Also check 300-byte multi-block split equivalence
        let msg300 = [0x5Au8; 300];
        let d300_a = sha512(&msg300);
        let d300_b = sha512_slices(&[
            &msg300[..1],
            &msg300[1..128],
            &msg300[128..257],
            &msg300[257..],
        ]);
        assert_eq!(d300_a, d300_b);
    }
}
