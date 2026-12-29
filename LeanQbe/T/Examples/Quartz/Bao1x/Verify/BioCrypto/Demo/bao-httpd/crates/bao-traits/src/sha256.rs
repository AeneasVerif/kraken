//! Canonical `#![no_std]`, `#![forbid(unsafe_code)]` FIPS 180-4 SHA-256 and RFC 2104
//! HMAC-SHA256 tuned for Baochip-1x VexRiscv (RV32IMAC, 16 KiB I$, no `Zknh`/`Zbb`).
//!
//! Design highlights:
//! - Single shared implementation across `bao1x-zkne-sym`, `tls-slim`, and `bao1x-p256-bio`
//!   so only one compact copy of the hot compression loop lives in VexRiscv's 16 KiB I-cache.
//! - Register-resident 16-word message schedule expansion (`expand_schedule_16`: all 16 `w`
//!   words in RV32 registers, exact 21 ALU ops/word, zero stack spills, zero load-use stalls)
//!   paired with a single shared 8-way register-rotated round loop (`compress_words`: zero
//!   runtime `r & 15` index masking, zero stack spills, zero load-use stalls, and algebraic
//!   `Maj(a, b, c) = ((a ^ b) & (b ^ c)) ^ b` carrying `a ^ b` across rounds to save 64 ops/blk).
//! - Word-level [`compress_words`] avoids byte-roundtrip parsing on HMAC `ipad`/`opad`, HMAC
//!   outer blocks, 2-block final padding, and short one-shot hashes (`<= 55 B`).
//! - Cloneable streaming [`Sha256`] hasher (112 B, zero heap allocation, intentionally
//!   NOT `Copy`) that automatically volatile-zeroizes internal chaining state, buffered
//!   bytes, rolling message schedule, and HMAC pads on every block boundary / exit / [`Drop`]
//!   (`PRO-04-06`, `PRO-07-03`, `PRO-08-01`).

use zeroize::Zeroize;

/// SHA-256 digest of the empty byte string `b""` (RFC 8446 §7.1 `Hash("")`).
pub const EMPTY_SHA256: [u8; 32] = [
    0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
    0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
];

const H_INIT: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

const K: [[u32; 8]; 8] = [
    [
        0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5,
        0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    ],
    [
        0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3,
        0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    ],
    [
        0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc,
        0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    ],
    [
        0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
        0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    ],
    [
        0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13,
        0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    ],
    [
        0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3,
        0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    ],
    [
        0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5,
        0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    ],
    [
        0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208,
        0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
    ],
];

/// Explicit big-endian byte-to-word assembly avoids LLVM's RV32IMAC `from_be_bytes`
/// unaligned-LE-load + software-`bswap` codegen bug (10 ops instead of 19 ops/word).
#[inline(always)]
fn be_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    ((b0 as u32) << 24) | ((b1 as u32) << 16) | ((b2 as u32) << 8) | (b3 as u32)
}

/// Serialize 8 big-endian SHA-256 state words directly into caller-owned `out` (`Helium #82 MED-01`).
#[inline(never)]
fn words_to_be_bytes_into(state: &[u32; 8], out: &mut [u8; 32]) {
    for (dst, &word) in out.chunks_exact_mut(4).zip(state.iter()) {
        dst[0] = (word >> 24) as u8;
        dst[1] = (word >> 16) as u8;
        dst[2] = (word >> 8) as u8;
        dst[3] = word as u8;
    }
}

/// Serialize 8 big-endian SHA-256 state words into a 32-byte digest.
#[inline(never)]
fn words_to_be_bytes(state: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    words_to_be_bytes_into(state, &mut out);
    out
}

/// Out-of-line XOR of key words with HMAC `ipad`/`opad` constant so LLVM cannot
/// hoist or spill key words in callee-saved registers across `compress_words` (`MED-01`).
#[inline(never)]
fn xor_key_pad(w: &mut [u32; 16], k_words: &[u32; 16], pad: u32) {
    for (dst, &kw) in w.iter_mut().zip(k_words.iter()) {
        *dst = kw ^ pad;
    }
}

/// Hardware-accelerated 2-block SHA-256 final padding helper (`LOW-06`): keeps the
/// 128-byte `pad2` scratch buffer off software callers' stack frames and guarantees
/// volatile zeroization via [`Drop`].
#[inline(never)]
fn finalize_pad2_hw(
    state: &mut [u32; 8],
    buf: &[u8; 64],
    total_bits: u64,
    sym: &dyn crate::SymCrypto,
) -> bool {
    struct Pad2Guard([u8; 128]);
    impl Drop for Pad2Guard {
        fn drop(&mut self) {
            self.0.zeroize();
        }
    }
    let mut pad2 = Pad2Guard([0u8; 128]);
    pad2.0[..64].copy_from_slice(buf);
    pad2.0[120..128].copy_from_slice(&total_bits.to_be_bytes());
    sym.sha256_compress_blocks(state, &pad2.0)
}

/// Shared out-of-line volatile zeroizer for 64-byte message buffers so LLVM does not
/// duplicate 64 unrolled `sb zero` stores at every call site in VexRiscv's 16 KiB I$.
#[inline(never)]
fn zeroize_buf64(buf: &mut [u8; 64]) {
    buf.zeroize();
}

/// Pack `parts` (whose combined length MUST be `<= 55` bytes) plus SHA-256 `0x80` padding
/// and `total_bits` directly into caller-owned `w` (`XAUD-W5A-L01`: out-param avoids RV32 `sret`
/// stack copy so `compress_words` volatile-zeroizes the sole schedule buffer in place).
#[inline(never)]
fn pack_short_words(parts: &[&[u8]], total_bits: u64, w: &mut [u32; 16]) {
    *w = [0u32; 16];
    let mut pos = 0usize;
    for &part in parts {
        let mut bytes = part;
        if (pos & 3) == 0 {
            let mut chunks = bytes.chunks_exact(4);
            for c in &mut chunks {
                if let Some(slot) = w.get_mut(pos >> 2) {
                    *slot = be_u32(c[0], c[1], c[2], c[3]);
                }
                pos += 4;
            }
            bytes = chunks.remainder();
        }
        for &b in bytes {
            if let Some(slot) = w.get_mut(pos >> 2) {
                *slot |= (b as u32) << (24 - ((pos & 3) << 3));
            }
            pos += 1;
        }
    }
    if let Some(slot) = w.get_mut(pos >> 2) {
        *slot |= 0x80u32 << (24 - ((pos & 3) << 3));
    }
    w[14] = (total_bits >> 32) as u32;
    w[15] = total_bits as u32;
}

/// Streaming FIPS 180-4 SHA-256 hasher (112 bytes, zero heap allocation).
///
/// Intentionally NOT `Copy`; automatically volatile-zeroized on [`Drop`].
#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    total_len: u64,
    buf_len: u8,
}

impl Default for Sha256 {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Sha256 {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Sha256 {
    /// Create a fresh SHA-256 context.
    #[inline]
    pub const fn new() -> Self {
        Self {
            state: H_INIT,
            buf: [0u8; 64],
            total_len: 0,
            buf_len: 0,
        }
    }

    /// Feed arbitrary bytes into the running digest.
    pub fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);

        // Complete a buffered partial block if present.
        let bl = self.buf_len as usize;
        if bl > 0 {
            let take = data.len().min(64 - bl);
            self.buf[bl..bl + take].copy_from_slice(&data[..take]);
            self.buf_len = (bl + take) as u8;
            data = &data[take..];
            if self.buf_len == 64 {
                compress_block(&mut self.state, &self.buf);
                zeroize_buf64(&mut self.buf);
                self.buf_len = 0;
            }
        }

        // Process full 64-byte blocks directly from input without copying.
        let mut chunks = data.chunks_exact(64);
        for chunk in &mut chunks {
            if let Ok(block) = <&[u8; 64]>::try_from(chunk) {
                compress_block(&mut self.state, block);
            }
        }
        data = chunks.remainder();

        // Buffer remaining tail (< 64 bytes).
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len() as u8;
        }
    }

    /// Feed arbitrary bytes into the running digest, offloading full 64-byte blocks to
    /// [`crate::SymCrypto::sha256_compress_blocks`] (with transparent software fallback).
    pub fn update_with(&mut self, mut data: &[u8], sym: &dyn crate::SymCrypto) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);

        // Complete a buffered partial block if present.
        let bl = self.buf_len as usize;
        if bl > 0 {
            let take = data.len().min(64 - bl);
            self.buf[bl..bl + take].copy_from_slice(&data[..take]);
            self.buf_len = (bl + take) as u8;
            data = &data[take..];
            if self.buf_len == 64 {
                if !sym.sha256_compress_blocks(&mut self.state, &self.buf) {
                    compress_block(&mut self.state, &self.buf);
                }
                zeroize_buf64(&mut self.buf);
                self.buf_len = 0;
            }
        }

        // Process all full 64-byte blocks in one batched hardware call when available.
        let full_len = data.len() & !63;
        if full_len > 0 {
            let full_blocks = &data[..full_len];
            if !sym.sha256_compress_blocks(&mut self.state, full_blocks) {
                for chunk in full_blocks.chunks_exact(64) {
                    if let Ok(block) = <&[u8; 64]>::try_from(chunk) {
                        compress_block(&mut self.state, block);
                    }
                }
            }
            data = &data[full_len..];
        }

        // Buffer remaining tail (< 64 bytes).
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len() as u8;
        }
    }

    /// Finalize into caller-owned `out` in place, volatile-zeroizing `self` (`XAUD-W5A-L01`).
    fn finalize_words(&mut self, out: &mut [u32; 8]) {
        let total_bits = self.total_len.wrapping_mul(8);
        let mut idx = (self.buf_len as usize) & 63;

        self.buf[idx] = 0x80;
        idx += 1;

        if idx > 56 {
            self.buf[idx..64].fill(0);
            compress_block(&mut self.state, &self.buf);
            // Final block is all zeroes except the 64-bit length in words 14..16.
            let mut tail_w = [0u32; 16];
            tail_w[14] = (total_bits >> 32) as u32;
            tail_w[15] = total_bits as u32;
            compress_words(&mut self.state, &mut tail_w);
        } else {
            self.buf[idx..56].fill(0);
            self.buf[56..64].copy_from_slice(&total_bits.to_be_bytes());
            compress_block(&mut self.state, &self.buf);
        }

        *out = self.state;
        self.zeroize();
    }

    /// Finalize into caller-owned `out` using [`crate::SymCrypto::sha256_compress_blocks`]
    /// for the final 1–2 padding blocks (with transparent software fallback), volatile-zeroizing
    /// all scratch buffers and `self`.
    fn finalize_words_with(&mut self, out: &mut [u32; 8], sym: &dyn crate::SymCrypto) {
        let total_bits = self.total_len.wrapping_mul(8);
        let mut idx = (self.buf_len as usize) & 63;

        self.buf[idx] = 0x80;
        idx += 1;

        if idx > 56 {
            self.buf[idx..64].fill(0);
            if !sym.has_hw_sha256() || !finalize_pad2_hw(&mut self.state, &self.buf, total_bits, sym)
            {
                compress_block(&mut self.state, &self.buf);
                // Final block is all zeroes except the 64-bit length in words 14..16.
                let mut tail_w = [0u32; 16];
                tail_w[14] = (total_bits >> 32) as u32;
                tail_w[15] = total_bits as u32;
                compress_words(&mut self.state, &mut tail_w);
            }
        } else {
            self.buf[idx..56].fill(0);
            self.buf[56..64].copy_from_slice(&total_bits.to_be_bytes());
            if !sym.has_hw_sha256() || !sym.sha256_compress_blocks(&mut self.state, &self.buf) {
                compress_block(&mut self.state, &self.buf);
            }
        }

        *out = self.state;
        self.zeroize();
    }

    /// Finalize directly into caller-owned `out` **in place** via `&mut self`, volatile-zeroizing
    /// `self` and intermediate digest words without moving `self` onto a callee `memcpy` slot
    /// (`Helium #91 HIGH-01`). Leaves `self` zeroized; `Drop` remains an idempotent backstop.
    pub fn finalize_into_in_place(&mut self, out: &mut [u8; 32]) {
        let mut words = [0u32; 8];
        self.finalize_words(&mut words);
        words_to_be_bytes_into(&words, out);
        words.zeroize();
    }

    /// Finalize and return the 32-byte SHA-256 digest (consuming and auto-zeroizing `self`).
    pub fn finalize(mut self) -> [u8; 32] {
        let mut words = [0u32; 8];
        self.finalize_words(&mut words);
        // `self` was just volatile-zeroized by `finalize_words()`; skip redundant `Drop::drop`.
        core::mem::forget(self);
        let out = words_to_be_bytes(&words);
        words.zeroize();
        out
    }

    /// Finalize and return the 32-byte SHA-256 digest using `sym` hardware acceleration
    /// when available (consuming and auto-zeroizing `self`).
    pub fn finalize_with(mut self, sym: &dyn crate::SymCrypto) -> [u8; 32] {
        let mut words = [0u32; 8];
        self.finalize_words_with(&mut words, sym);
        // `self` was just volatile-zeroized by `finalize_words_with()`; skip redundant `Drop::drop`.
        core::mem::forget(self);
        let out = words_to_be_bytes(&words);
        words.zeroize();
        out
    }

    /// Snapshot the current digest without mutating `self` (useful for TLS 1.3
    /// intermediate handshake transcript hashes).
    #[inline]
    pub fn finalize_clone(&self) -> [u8; 32] {
        self.clone().finalize()
    }

    /// Snapshot the current digest without mutating `self`, offloading the final padding
    /// blocks to [`crate::SymCrypto::sha256_compress_blocks`] when available.
    #[inline]
    pub fn finalize_clone_with(&self, sym: &dyn crate::SymCrypto) -> [u8; 32] {
        self.clone().finalize_with(sym)
    }

    /// Volatile zeroization of internal hash chaining state, buffered bytes, and length counters.
    pub fn zeroize(&mut self) {
        self.state.zeroize();
        zeroize_buf64(&mut self.buf);
        self.total_len.zeroize();
        self.buf_len.zeroize();
    }
}

/// Internal one-shot SHA-256 writing the 8 digest words into caller-owned `out`.
fn sha256_words_into(data: &[u8], out: &mut [u32; 8]) {
    if data.len() <= 55 {
        *out = H_INIT;
        let total_bits = (data.len() as u64).wrapping_mul(8);
        let mut w = [0u32; 16];
        pack_short_words(&[data], total_bits, &mut w);
        compress_words(out, &mut w);
    } else {
        let mut h = Sha256::new();
        h.update(data);
        h.finalize_words(out);
        core::mem::forget(h);
    }
}

/// One-shot FIPS 180-4 SHA-256 digest.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut words = [0u32; 8];
    sha256_words_into(data, &mut words);
    let out = words_to_be_bytes(&words);
    words.zeroize();
    out
}

/// One-shot FIPS 180-4 SHA-256 digest over a sequence of slices (zero heap allocation).
pub fn sha256_slices(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for part in parts {
        h.update(part);
    }
    h.finalize()
}

/// Pre-hashed `ipad` (`[0x36; 64]`) SHA-256 chaining state for `HMAC-SHA256(key = 0^32, ...)`.
const HMAC_ZERO32_INNER: [u32; 8] = [
    0xf454_dead,
    0x9725_214f,
    0x90da_f2a0,
    0xdf12_28ea,
    0x64e5_750f,
    0xa392_4181,
    0x824a_932b,
    0xf8e0_4e32,
];

/// Pre-hashed `opad` (`[0x5c; 64]`) SHA-256 chaining state for `HMAC-SHA256(key = 0^32, ...)`.
const HMAC_ZERO32_OUTER: [u32; 8] = [
    0xd385_480f,
    0x7abb_6477,
    0x37c9_c538,
    0x5dd8_2467,
    0x8e04_3a72,
    0x7534_34b0,
    0xdeb8_2818,
    0x361d_45a6,
];

/// Pre-keyed RFC 2104 HMAC-SHA256 context caching the post-`ipad` and post-`opad` SHA-256
/// chaining states (`64 B`, intentionally non-`Copy`, auto-zeroized on [`Drop`]).
///
/// Reusing one [`HmacSha256Key`] across multiple HMAC/HKDF-Expand-Label invocations under the
/// same secret eliminates 2 redundant SHA-256 block compressions per additional call (`OPT-3B`).
pub struct HmacSha256Key {
    inner_state: [u32; 8],
    outer_state: [u32; 8],
}

impl Drop for HmacSha256Key {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl HmacSha256Key {
    /// Precompute the `ipad` and `opad` SHA-256 states for `key` directly in word form
    /// (zero byte-pad buffers, single key parse, volatile zeroization of all key material).
    #[inline]
    pub fn new(key: &[u8]) -> Self {
        let mut out = Self::from_zero32();
        out.init_into(key);
        out
    }

    /// Re-initialize `self` in place with the precomputed `ipad` and `opad` SHA-256 states
    /// for `key` directly in word form (zero 64 B `sret` clone, zero key-word register
    /// hoisting across `compress_words`, volatile zeroization of all key material — `MED-01`).
    #[inline(never)]
    pub fn init_into(&mut self, key: &[u8]) {
        let mut k_words = [0u32; 16];
        if key.len() > 64 {
            let mut kh = [0u32; 8];
            sha256_words_into(key, &mut kh);
            k_words[..8].copy_from_slice(&kh);
            kh.zeroize();
        } else {
            let mut chunks = key.chunks_exact(4);
            let mut i = 0;
            for (dst, c) in k_words.iter_mut().zip(&mut chunks) {
                *dst = be_u32(c[0], c[1], c[2], c[3]);
                i += 1;
            }
            if let Some(slot) = k_words.get_mut(i) {
                let mut rem = 0u32;
                for (j, &b) in chunks.remainder().iter().enumerate() {
                    rem |= (b as u32) << (24 - (j << 3));
                }
                *slot = rem;
            }
        }

        self.inner_state = H_INIT;
        self.outer_state = H_INIT;
        let mut w = [0u32; 16];
        xor_key_pad(&mut w, &k_words, 0x3636_3636);
        compress_words(&mut self.inner_state, &mut w);

        xor_key_pad(&mut w, &k_words, 0x5c5c_5c5c);
        compress_words(&mut self.outer_state, &mut w);
        k_words.zeroize();
    }

    /// Zero-cost pre-hashed HMAC-SHA256 key for the all-zero 32-byte key (`RFC 6979 §3.2 step d`).
    #[inline]
    pub const fn from_zero32() -> Self {
        Self {
            inner_state: HMAC_ZERO32_INNER,
            outer_state: HMAC_ZERO32_OUTER,
        }
    }

    /// Compute `HMAC-SHA256(self, data)` in 2 SHA-256 block compressions for `data.len() <= 55`.
    #[inline]
    pub fn mac(&self, data: &[u8]) -> [u8; 32] {
        self.mac_slices(&[data])
    }

    /// Compute `HMAC-SHA256(self, parts...)` reusing pre-hashed `ipad` and `opad` states.
    pub fn mac_slices(&self, parts: &[&[u8]]) -> [u8; 32] {
        // Fast path (`OPT-3C`): 95%+ of TLS 1.3 HKDF and RFC 6979 HMACs have total message
        // length <= 55 bytes (1 single inner SHA-256 block!). Pack directly into 16 words
        // without constructing `Sha256`, and feed the 8-word inner digest straight into
        // `compress_words` for the outer block (zero byte serialization/re-parsing!).
        let mut total_msg_len = 0usize;
        let mut fits_single_block = true;
        for part in parts {
            match total_msg_len.checked_add(part.len()) {
                Some(n) if n <= 55 => total_msg_len = n,
                _ => {
                    fits_single_block = false;
                    break;
                }
            }
        }

        let mut inner_words = [0u32; 8];
        if fits_single_block {
            let total_bits = ((64 + total_msg_len) as u64).wrapping_mul(8);
            let mut w = [0u32; 16];
            pack_short_words(parts, total_bits, &mut w);
            inner_words = self.inner_state;
            compress_words(&mut inner_words, &mut w);
        } else {
            let mut inner = Sha256 {
                state: self.inner_state,
                buf: [0u8; 64],
                total_len: 64,
                buf_len: 0,
            };
            for part in parts {
                inner.update(part);
            }
            inner.finalize_words(&mut inner_words);
            core::mem::forget(inner);
        }

        // Outer hash is always 96 bytes (`opad` || `inner_hash` = 768 = 0x300 bits):
        // 1 final block on `outer_state`, fed directly as words without byte conversion.
        let mut outer_state = self.outer_state;
        let mut outer_w = [
            inner_words[0],
            inner_words[1],
            inner_words[2],
            inner_words[3],
            inner_words[4],
            inner_words[5],
            inner_words[6],
            inner_words[7],
            0x8000_0000,
            0,
            0,
            0,
            0,
            0,
            0,
            0x0000_0300,
        ];
        inner_words.zeroize();
        compress_words(&mut outer_state, &mut outer_w);

        let out = words_to_be_bytes(&outer_state);
        outer_state.zeroize();
        out
    }

    /// Volatile zeroization of cached `ipad`/`opad` chaining states.
    pub fn zeroize(&mut self) {
        self.inner_state.zeroize();
        self.outer_state.zeroize();
    }
}

/// One-shot HMAC-SHA256 (RFC 2104) with volatile zeroization of all key pads and intermediates.
#[inline]
pub fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    hmac_sha256_slices(key, &[data])
}

/// One-shot HMAC-SHA256 (RFC 2104) over a sequence of message slices (zero heap allocation,
/// volatile zeroization of key block, `ipad`, `opad`, inner digest, and hasher states).
#[inline]
pub fn hmac_sha256_slices(key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut ctx = HmacSha256Key::from_zero32();
    ctx.init_into(key);
    ctx.mac_slices(parts)
}

macro_rules! sigma0 {
    ($x:expr) => {{
        let x: u32 = $x;
        x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
    }};
}

macro_rules! sigma1 {
    ($x:expr) => {{
        let x: u32 = $x;
        x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
    }};
}

/// One SHA-256 compression round carrying `bc_xor = b ^ c` across rounds so
/// `Maj(a, b, c) = ((a ^ b) & (b ^ c)) ^ b` takes 3 ALU ops instead of 4 (saving 64 ops/block).
macro_rules! sha256_round {
    ($a:ident, $b:ident, $c:ident, $d:ident, $e:ident, $f:ident, $g:ident, $h:ident, $wk:expr, $bc_xor:ident) => {{
        let s1 = $e.rotate_right(6) ^ $e.rotate_right(11) ^ $e.rotate_right(25);
        // Ch(e, f, g) = g ^ (e & (f ^ g)) — 3 ops instead of 4
        let ch = $g ^ ($e & ($f ^ $g));
        let t1 = $h.wrapping_add(s1).wrapping_add(ch).wrapping_add($wk);
        let s0 = $a.rotate_right(2) ^ $a.rotate_right(13) ^ $a.rotate_right(22);
        // Maj(a, b, c) = ((a ^ b) & (b ^ c)) ^ b — 3 ops using carried `bc_xor`!
        let ab_xor = $a ^ $b;
        let maj = (ab_xor & $bc_xor) ^ $b;
        $bc_xor = ab_xor;
        let t2 = s0.wrapping_add(maj);
        $d = $d.wrapping_add(t1);
        $h = t1.wrapping_add(t2);
    }};
}

/// Advance the rolling 16-word SHA-256 message schedule by 16 words in place.
///
/// Out-of-line (`#[inline(never)]`) so all 16 words live simultaneously in RV32I registers
/// without competing with compression state `a..h` (exact 21 ALU ops/word, zero stack spills,
/// zero load-use hazards, zero runtime `r & 15` index masking).
#[inline(never)]
fn expand_schedule_16(w: &mut [u32; 16]) {
    let [
        mut w0,
        mut w1,
        mut w2,
        mut w3,
        mut w4,
        mut w5,
        mut w6,
        mut w7,
        mut w8,
        mut w9,
        mut w10,
        mut w11,
        mut w12,
        mut w13,
        mut w14,
        mut w15,
    ] = *w;
    w0 = w0.wrapping_add(sigma0!(w1)).wrapping_add(w9).wrapping_add(sigma1!(w14));
    w1 = w1.wrapping_add(sigma0!(w2)).wrapping_add(w10).wrapping_add(sigma1!(w15));
    w2 = w2.wrapping_add(sigma0!(w3)).wrapping_add(w11).wrapping_add(sigma1!(w0));
    w3 = w3.wrapping_add(sigma0!(w4)).wrapping_add(w12).wrapping_add(sigma1!(w1));
    w4 = w4.wrapping_add(sigma0!(w5)).wrapping_add(w13).wrapping_add(sigma1!(w2));
    w5 = w5.wrapping_add(sigma0!(w6)).wrapping_add(w14).wrapping_add(sigma1!(w3));
    w6 = w6.wrapping_add(sigma0!(w7)).wrapping_add(w15).wrapping_add(sigma1!(w4));
    w7 = w7.wrapping_add(sigma0!(w8)).wrapping_add(w0).wrapping_add(sigma1!(w5));
    w8 = w8.wrapping_add(sigma0!(w9)).wrapping_add(w1).wrapping_add(sigma1!(w6));
    w9 = w9.wrapping_add(sigma0!(w10)).wrapping_add(w2).wrapping_add(sigma1!(w7));
    w10 = w10.wrapping_add(sigma0!(w11)).wrapping_add(w3).wrapping_add(sigma1!(w8));
    w11 = w11.wrapping_add(sigma0!(w12)).wrapping_add(w4).wrapping_add(sigma1!(w9));
    w12 = w12.wrapping_add(sigma0!(w13)).wrapping_add(w5).wrapping_add(sigma1!(w10));
    w13 = w13.wrapping_add(sigma0!(w14)).wrapping_add(w6).wrapping_add(sigma1!(w11));
    w14 = w14.wrapping_add(sigma0!(w15)).wrapping_add(w7).wrapping_add(sigma1!(w12));
    w15 = w15.wrapping_add(sigma0!(w0)).wrapping_add(w8).wrapping_add(sigma1!(w13));
    *w = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15];
}

/// Core 64-round SHA-256 block compression over a 16-word schedule buffer,
/// volatile-zeroizing `w` before returning (`PRO-04-06` / `PRO-07-03` / `PRO-08-01`).
///
/// Single shared 8-way register-rotated round loop (8 iterations) with `expand_schedule_16`
/// called between quarters (after iterations 1, 3, 5). Zero stack spills and zero load-use
/// hazards inside both hot loops.
#[inline(never)]
fn compress_words(state: &mut [u32; 8], w: &mut [u32; 16]) {
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    let mut bc_xor = b ^ c;

    let mut i = 0usize;
    loop {
        let kh = &K[i];
        let wh = if (i & 1) == 0 { &w[0..8] } else { &w[8..16] };
        sha256_round!(a, b, c, d, e, f, g, h, wh[0].wrapping_add(kh[0]), bc_xor);
        sha256_round!(h, a, b, c, d, e, f, g, wh[1].wrapping_add(kh[1]), bc_xor);
        sha256_round!(g, h, a, b, c, d, e, f, wh[2].wrapping_add(kh[2]), bc_xor);
        sha256_round!(f, g, h, a, b, c, d, e, wh[3].wrapping_add(kh[3]), bc_xor);
        sha256_round!(e, f, g, h, a, b, c, d, wh[4].wrapping_add(kh[4]), bc_xor);
        sha256_round!(d, e, f, g, h, a, b, c, wh[5].wrapping_add(kh[5]), bc_xor);
        sha256_round!(c, d, e, f, g, h, a, b, wh[6].wrapping_add(kh[6]), bc_xor);
        sha256_round!(b, c, d, e, f, g, h, a, wh[7].wrapping_add(kh[7]), bc_xor);

        i += 1;
        if i == 8 {
            break;
        }
        if (i & 1) == 0 {
            expand_schedule_16(w);
        }
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
    // PRO-04-06 / PRO-07-03 / PRO-08-01: scrub rolling message schedule (invertible back to HMAC key block).
    w.zeroize();
}

/// Parse one 64-byte big-endian block and compress into `state` (auto-zeroizing the schedule).
#[inline(never)]
fn compress_block(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 16];
    for (dst, chunk) in w.iter_mut().zip(block.chunks_exact(4)) {
        *dst = be_u32(chunk[0], chunk[1], chunk[2], chunk[3]);
    }
    compress_words(state, &mut w);
}

#[cfg(test)]
mod tests {
    extern crate alloc;

    use super::*;
    use alloc::vec;

    fn hex32(s: &str) -> [u8; 32] {
        let mut out = [0u8; 32];
        let b = s.as_bytes();
        assert_eq!(b.len(), 64);
        for i in 0..32 {
            let hi = (b[2 * i] as char).to_digit(16).unwrap() as u8;
            let lo = (b[2 * i + 1] as char).to_digit(16).unwrap() as u8;
            out[i] = (hi << 4) | lo;
        }
        out
    }

    #[test]
    fn fips180_4_sha256_kats() {
        assert_eq!(sha256(b""), EMPTY_SHA256);
        assert_eq!(
            sha256(b"abc"),
            hex32("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        );
        assert_eq!(
            sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            hex32("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
        );
        assert_eq!(
            sha256(
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            ),
            hex32("cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1")
        );

        // 1,000,000 repetitions of 'a'
        let mut h = Sha256::new();
        let chunk = [b'a'; 1000];
        for _ in 0..1000 {
            h.update(&chunk);
        }
        assert_eq!(
            h.finalize(),
            hex32("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")
        );
    }

    #[test]
    fn streaming_and_slices_boundary_invariance() {
        for len in [0usize, 1, 55, 56, 57, 63, 64, 65, 127, 128, 129, 300] {
            let msg: alloc::vec::Vec<u8> = (0..len).map(|i| (i as u8).wrapping_mul(37)).collect();
            let expected = sha256(&msg);
            for step in [1usize, 3, 7, 17, 63, 64, 65] {
                let mut h = Sha256::new();
                for c in msg.chunks(step) {
                    h.update(c);
                }
                assert_eq!(h.finalize_clone(), expected);
                assert_eq!(h.finalize(), expected);
            }
            if len >= 3 {
                let a = len / 3;
                let b = (2 * len) / 3;
                assert_eq!(sha256_slices(&[&msg[..a], &msg[a..b], &msg[b..]]), expected);
            }
        }
    }

    #[test]
    fn rfc4231_hmac_sha256_kats_and_slices() {
        // Test Case 1
        let k1 = [0x0bu8; 20];
        let tc1 = hex32("b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7");
        assert_eq!(hmac_sha256(&k1, b"Hi There"), tc1);
        assert_eq!(hmac_sha256_slices(&k1, &[b"Hi ", b"There"]), tc1);

        // Test Case 2
        let tc2 = hex32("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843");
        assert_eq!(hmac_sha256(b"Jefe", b"what do ya want for nothing?"), tc2);
        assert_eq!(
            hmac_sha256_slices(b"Jefe", &[b"what do ya ", b"want ", b"for nothing?"]),
            tc2
        );

        // Test Case 3 (key=20x0xaa, data=50x0xdd)
        let k3 = [0xaau8; 20];
        let d3 = [0xddu8; 50];
        let tc3 = hex32("773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe");
        assert_eq!(hmac_sha256(&k3, &d3), tc3);
        assert_eq!(hmac_sha256_slices(&k3, &[&d3[..17], &d3[17..]]), tc3);

        // Test Case 6 (key longer than 64-byte block size: 131x0xaa)
        let k6 = vec![0xaau8; 131];
        let d6 = b"Test Using Larger Than Block-Size Key - Hash Key First";
        let tc6 = hex32("60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54");
        assert_eq!(hmac_sha256(&k6, d6), tc6);
        assert_eq!(hmac_sha256_slices(&k6, &[&d6[..20], &d6[20..40], &d6[40..]]), tc6);

        // Test Case 7 (key=131x0xaa, data > 1 block)
        let d7 = b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.";
        let tc7 = hex32("9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2");
        assert_eq!(hmac_sha256(&k6, d7), tc7);
        assert_eq!(
            hmac_sha256_slices(&k6, &[&d7[..64], &d7[64..128], &d7[128..]]),
            tc7
        );

        // Pre-keyed `HmacSha256Key::from_zero32()` matches `HmacSha256Key::new(&[0u8; 32])` bit-for-bit.
        let z_dyn = HmacSha256Key::new(&[0u8; 32]);
        let z_const = HmacSha256Key::from_zero32();
        assert_eq!(z_const.mac(b"rfc6979-check"), z_dyn.mac(b"rfc6979-check"));
        assert_eq!(
            z_const.mac_slices(&[b"a", b"bc"]),
            hmac_sha256(&[0u8; 32], b"abc")
        );

        // `MED-01`: `HmacSha256Key::init_into` rekeys in place identically across short & >64 B keys.
        let mut reusable = HmacSha256Key::from_zero32();
        reusable.init_into(&k1);
        assert_eq!(reusable.mac(b"Hi There"), tc1);
        reusable.init_into(&k6);
        assert_eq!(reusable.mac(d6), tc6);
        reusable.init_into(b"Jefe");
        assert_eq!(reusable.mac(b"what do ya want for nothing?"), tc2);

        // `XAUD-W3AB-R2-INFO-01`: exact single-block/multi-block transition lengths (0, 55, 56 B).
        let mk = HmacSha256Key::new(&k3);
        for len in [0usize, 1, 54, 55, 56, 57, 64] {
            let msg: alloc::vec::Vec<u8> = (0..len).map(|i| (i as u8).wrapping_mul(29) ^ 0xA5).collect();
            let one = mk.mac(&msg);
            let mid = len / 2;
            let split = mk.mac_slices(&[&msg[..mid], &msg[mid..]]);
            assert_eq!(one, split, "HMAC split mismatch at len={len}");
            // Cross-check against reference streaming `Sha256` HMAC construction.
            let mut ipad = [0x36u8; 64];
            let mut opad = [0x5cu8; 64];
            for (i, &b) in k3.iter().enumerate() {
                ipad[i] ^= b;
                opad[i] ^= b;
            }
            let mut ih = Sha256::new();
            ih.update(&ipad);
            ih.update(&msg);
            let inner = ih.finalize();
            let mut oh = Sha256::new();
            oh.update(&opad);
            oh.update(&inner);
            assert_eq!(one, oh.finalize(), "HMAC reference mismatch at len={len}");
        }
    }

    #[test]
    fn sha256_struct_size_and_zeroize() {
        assert!(core::mem::size_of::<Sha256>() <= 112);
        let mut h = Sha256::new();
        h.update(b"top secret key material");
        h.zeroize();
        assert_eq!(h.state, [0u32; 8]);
        assert_eq!(h.buf, [0u8; 64]);
        assert_eq!(h.total_len, 0);
        assert_eq!(h.buf_len, 0);
    }

    #[test]
    fn fast_paths_alignment_and_key_length_edges() {
        // Verify one-shot `sha256` fast path (<= 55 B) matches streaming across all alignments.
        for len in 0..=70usize {
            let msg: alloc::vec::Vec<u8> =
                (0..len).map(|i| (i as u8).wrapping_mul(53) ^ 0x3C).collect();
            let mut h = Sha256::new();
            h.update(&msg);
            assert_eq!(sha256(&msg), h.finalize(), "one-shot mismatch at len={len}");
        }

        // Verify `HmacSha256Key::new` for every key length edge (0..=66, 131) and unaligned slice splits.
        for klen in [0usize, 1, 2, 3, 4, 5, 19, 20, 31, 32, 33, 62, 63, 64, 65, 66, 131] {
            let key: alloc::vec::Vec<u8> =
                (0..klen).map(|i| (i as u8).wrapping_mul(17) ^ 0x5A).collect();
            let mk = HmacSha256Key::new(&key);
            // Reference RFC 2104 key normalization
            let mut kblk = [0u8; 64];
            if key.len() > 64 {
                kblk[..32].copy_from_slice(&sha256(&key));
            } else {
                kblk[..key.len()].copy_from_slice(&key);
            }
            let mut ipad = [0x36u8; 64];
            let mut opad = [0x5cu8; 64];
            for i in 0..64 {
                ipad[i] ^= kblk[i];
                opad[i] ^= kblk[i];
            }
            for mlen in [0usize, 1, 3, 4, 5, 31, 32, 33, 54, 55, 56, 64] {
                let msg: alloc::vec::Vec<u8> =
                    (0..mlen).map(|i| (i as u8).wrapping_mul(41) ^ 0xC3).collect();
                let mut ih = Sha256::new();
                ih.update(&ipad);
                ih.update(&msg);
                let inner = ih.finalize();
                let mut oh = Sha256::new();
                oh.update(&opad);
                oh.update(&inner);
                let expected = oh.finalize();
                assert_eq!(mk.mac(&msg), expected, "mac mismatch klen={klen} mlen={mlen}");
                // Unaligned 3-part split (1B + mid + tail) exercises every `(pos & 3)` branch
                if mlen >= 3 {
                    let s1 = 1;
                    let s2 = (mlen + 2) / 2;
                    assert_eq!(
                        mk.mac_slices(&[&msg[..s1], &msg[s1..s2], &msg[s2..]]),
                        expected,
                        "unaligned mac_slices mismatch klen={klen} mlen={mlen}"
                    );
                }
            }
        }
    }

    struct MockSymCrypto {
        hw_ready: bool,
        fail_every_n: usize,
        compress_calls: core::cell::Cell<usize>,
        blocks_compressed: core::cell::Cell<usize>,
    }

    impl crate::SymCrypto for MockSymCrypto {
        fn fill_random(&mut self, _out: &mut [u8]) -> Result<(), crate::CryptoError> {
            Ok(())
        }
        fn sha256(&self, data: &[u8]) -> [u8; 32] {
            sha256(data)
        }
        fn has_hw_sha256(&self) -> bool {
            self.hw_ready
        }
        fn sha256_compress_blocks(&self, state: &mut [u32; 8], blocks: &[u8]) -> bool {
            let n = self.compress_calls.get() + 1;
            self.compress_calls.set(n);
            if !self.hw_ready || (blocks.len() & 63) != 0 {
                return false;
            }
            if self.fail_every_n > 0 && (n % self.fail_every_n) == 0 {
                // Leave `state` unmodified on simulated transient HW busy/timeout.
                return false;
            }
            for chunk in blocks.chunks_exact(64) {
                let blk: &[u8; 64] = chunk.try_into().unwrap();
                compress_block(state, blk);
                self.blocks_compressed.set(self.blocks_compressed.get() + 1);
            }
            true
        }
        fn aes128_gcm_encrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
        ) -> Result<[u8; 16], crate::CryptoError> {
            Err(crate::CryptoError::HardwareFault)
        }
        fn aes128_gcm_decrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
            _tag: &[u8; 16],
        ) -> Result<(), crate::CryptoError> {
            Err(crate::CryptoError::HardwareFault)
        }
    }

    #[test]
    fn streaming_update_with_and_finalize_with_hw_and_fallback() {
        let hw_sym = MockSymCrypto {
            hw_ready: true,
            fail_every_n: 0,
            compress_calls: core::cell::Cell::new(0),
            blocks_compressed: core::cell::Cell::new(0),
        };
        let flaky_sym = MockSymCrypto {
            hw_ready: true,
            fail_every_n: 2,
            compress_calls: core::cell::Cell::new(0),
            blocks_compressed: core::cell::Cell::new(0),
        };
        let sw_sym = MockSymCrypto {
            hw_ready: false,
            fail_every_n: 0,
            compress_calls: core::cell::Cell::new(0),
            blocks_compressed: core::cell::Cell::new(0),
        };

        for len in [0usize, 1, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 300] {
            let msg: alloc::vec::Vec<u8> = (0..len).map(|i| (i as u8).wrapping_mul(37) ^ 0x19).collect();
            let expected = sha256(&msg);
            for step in [1usize, 3, 17, 63, 64, 65, 200] {
                for sym in [&hw_sym, &flaky_sym, &sw_sym] {
                    let mut h = Sha256::new();
                    for c in msg.chunks(step) {
                        h.update_with(c, sym);
                    }
                    assert_eq!(h.finalize_clone_with(sym), expected);
                    assert_eq!(h.finalize_clone(), expected);
                    assert_eq!(h.finalize_with(sym), expected);
                }
            }
        }
        assert!(hw_sym.blocks_compressed.get() > 0);
        assert!(flaky_sym.blocks_compressed.get() > 0);
        assert_eq!(sw_sym.blocks_compressed.get(), 0);
    }

    #[test]
    fn finalize_into_matches_finalize_and_zeroizes_state_helium82_med01() {
        for msg in [
            &b""[..],
            &b"abc"[..],
            &[0xA5u8; 55][..],
            &[0x5Au8; 56][..],
            &[0x3Cu8; 64][..],
            &[0xC3u8; 137][..],
        ] {
            let mut h = Sha256::new();
            h.update(msg);
            let mut out = [0u8; 32];
            h.finalize_into_in_place(&mut out);
            assert_eq!(out, sha256(msg));
            assert_eq!(h.state, [0u32; 8]);
            assert_eq!(h.buf, [0u8; 64]);
        }

        // Verify `zeroize()` (called by `Drop` and `finalize_words`) scrubs state & 64 B buffer.
        let mut h = Sha256::new();
        h.update(b"sensitive-trng-entropy-bytes-1234567890");
        assert_ne!(h.buf[0], 0);
        assert_ne!(h.total_len, 0);
        h.zeroize();
        assert_eq!(h.state, [0u32; 8]);
        assert_eq!(h.buf, [0u8; 64]);
        assert_eq!(h.total_len, 0);
        assert_eq!(h.buf_len, 0);
    }
}
