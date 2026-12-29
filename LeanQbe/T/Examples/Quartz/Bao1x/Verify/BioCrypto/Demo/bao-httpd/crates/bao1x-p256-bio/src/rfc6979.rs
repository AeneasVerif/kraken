//! Constant-time `#![no_std]` RFC 6979 HMAC-SHA256 deterministic (and §3.6 hedged) nonce
//! generator + NIST P-256 scalar normalization utilities (low-S, LE/BE word conversion).
//!
//! Performance & Security Design:
//! - Constant-time RV32IMAC online signing primitives (`sign_online_masked_le`, `mont_mul_n_le`,
//!   `add_mod_n_le`, `sub_u256_le`, `lt_u256_le`, `write_le_words_be`, `hot_zeroize_u32s`) live
//!   in `.sram_hot` so the `~25 us` nonce-pool fast path runs 100% from SRAM with zero RRAM
//!   I-cache stalls, while the pure-CPU SW SHA-256 / in-place `HotHmacKey` RFC 6979 & pool-refill
//!   machinery resides in `.text` (off the online pool-hit path) keeping `d` and `k` 100% inside
//!   VexRiscv registers and volatile-zeroized stack (zero SCE exposure!).
//! - Zero heap allocations, zero panics on any 256-bit input, constant-time comparisons and
//!   conditional subtractions over `P256_N` / `P256_P` via `subtle` / `core::hint::black_box`.
//! - Zero 64-byte `sret` HMAC key copies (`init_from_words` initializes `HotHmacKey` strictly in
//!   place, `LOW-13`), and full volatile zeroization of internal SHA-256 chaining state, rolling
//!   message schedules, and intermediates on exit & `Drop` (`PRO-08-01`).

use bao_traits::sha256::sha256_slices;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

/// NIST P-256 group order `n` in big-endian bytes:
/// `0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551`.
pub const P256_N_BE: [u8; 32] = [
    0xFF, 0xFF, 0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xBC, 0xE6, 0xFA, 0xAD, 0xA7, 0x17, 0x9E, 0x84, 0xF3, 0xB9, 0xCA, 0xC2, 0xFC, 0x63, 0x25, 0x51,
];

/// NIST P-256 group order `n` as 8 little-endian `u32` limbs (`n[0]` = LSW).
pub const P256_N_LE: [u32; 8] = [
    0xFC63_2551,
    0xF3B9_CAC2,
    0xA717_9E84,
    0xBCE6_FAAD,
    0xFFFF_FFFF,
    0xFFFF_FFFF,
    0x0000_0000,
    0xFFFF_FFFF,
];

/// Montgomery radix `R = 2^256 mod n` (`= 2^256 - n`) as 8 little-endian `u32` limbs.
pub const P256_R_MOD_N_LE: [u32; 8] = [
    0x039C_DAAF,
    0x0C46_353D,
    0x58E8_617B,
    0x4319_0552,
    0x0000_0000,
    0x0000_0000,
    0xFFFF_FFFF,
    0x0000_0000,
];

/// Montgomery conversion factor `R^2 = 2^512 mod n` as 8 little-endian `u32` limbs.
pub const P256_R2_MOD_N_LE: [u32; 8] = [
    0xBE79_EEA2,
    0x8324_4C95,
    0x49BD_6FA6,
    0x4699_799C,
    0x2B6B_EC59,
    0x2845_B239,
    0xF3D9_5620,
    0x66E1_2D94,
];

/// Montgomery reduction constant `-n^-1 mod 2^32` (`P256_N_LE[0].wrapping_mul(P256_N0INV_N) == u32::MAX`).
pub const P256_N0INV_N: u32 = 0xEE00_BC4F;

/// `floor(n / 2)` as 8 little-endian `u32` limbs for constant-time low-S normalization.
pub const P256_HALF_N_LE: [u32; 8] = [
    0x7E31_92A8,
    0x79DC_E561,
    0xD38B_CF42,
    0xDE73_7D56,
    0xFFFF_FFFF,
    0x7FFF_FFFF,
    0x8000_0000,
    0x7FFF_FFFF,
];

/// Constant-time classification of a 256-bit scalar against `[1, P256_N - 1]` (`LOW-12`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScalarCheck {
    /// `1 <= w < P256_N` (valid P-256 scalar).
    Valid,
    /// `w == 0` (retryable RFC 6979 step h.3 condition for `r` or `s`).
    Zero,
    /// `w >= P256_N` (unreduced / corrupted hardware output — immediate `HardwareFault`).
    OutOfRange,
}

// =============================================================================
// Constant-Time RV32IMAC SHA-256 & In-Place HMAC-SHA256
// =============================================================================

const SHA256_H_INIT: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// Pre-hashed `ipad` (`[0x36; 64]`) SHA-256 chaining state for `HMAC-SHA256(K = 0^32, ...)`.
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

/// Pre-hashed `opad` (`[0x5c; 64]`) SHA-256 chaining state for `HMAC-SHA256(K = 0^32, ...)`.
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

const SHA256_K: [[u32; 8]; 8] = [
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
/// `Maj(a, b, c) = ((a ^ b) & (b ^ c)) ^ b` takes 3 ALU ops instead of 4.
macro_rules! sha256_round {
    ($a:ident, $b:ident, $c:ident, $d:ident, $e:ident, $f:ident, $g:ident, $h:ident, $wk:expr, $bc_xor:ident) => {{
        let s1 = $e.rotate_right(6) ^ $e.rotate_right(11) ^ $e.rotate_right(25);
        let ch = $g ^ ($e & ($f ^ $g));
        let t1 = $h.wrapping_add(s1).wrapping_add(ch).wrapping_add($wk);
        let s0 = $a.rotate_right(2) ^ $a.rotate_right(13) ^ $a.rotate_right(22);
        let ab_xor = $a ^ $b;
        let maj = (ab_xor & $bc_xor) ^ $b;
        $bc_xor = ab_xor;
        let t2 = s0.wrapping_add(maj);
        $d = $d.wrapping_add(t1);
        $h = t1.wrapping_add(t2);
    }};
}

#[inline(always)]
fn be_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    ((b0 as u32) << 24) | ((b1 as u32) << 16) | ((b2 as u32) << 8) | (b3 as u32)
}

#[inline]
fn be_bytes_to_be_words(be: &[u8; 32]) -> [u32; 8] {
    let mut out = [0u32; 8];
    for i in 0..8 {
        let off = i * 4;
        out[i] = be_u32(be[off], be[off + 1], be[off + 2], be[off + 3]);
    }
    out
}

#[inline]
fn be_words_to_be_bytes(words: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..8 {
        let off = i * 4;
        let w = words[i];
        out[off] = (w >> 24) as u8;
        out[off + 1] = (w >> 16) as u8;
        out[off + 2] = (w >> 8) as u8;
        out[off + 3] = w as u8;
    }
    out
}

/// 4×-unrolled in-place SHA-256 message schedule expansion (4 iterations × 4 words = 16).
///
/// Operates strictly in place on caller's `w` (zero stack spills of secret message-schedule words,
/// zero `s0..s11` spill frame overhead; caller `hot_compress_words` volatile-zeroizes `w` before
/// returning).
#[inline(never)]
fn hot_expand_schedule_16(w: &mut [u32; 16]) {
    let mut i = 0usize;
    while i < 16 {
        let w0 = w[i]
            .wrapping_add(sigma0!(w[i + 1]))
            .wrapping_add(w[(i + 9) & 15])
            .wrapping_add(sigma1!(w[(i + 14) & 15]));
        w[i] = w0;
        let w1 = w[i + 1]
            .wrapping_add(sigma0!(w[i + 2]))
            .wrapping_add(w[(i + 10) & 15])
            .wrapping_add(sigma1!(w[(i + 15) & 15]));
        w[i + 1] = w1;
        let w2 = w[i + 2]
            .wrapping_add(sigma0!(w[i + 3]))
            .wrapping_add(w[(i + 11) & 15])
            .wrapping_add(sigma1!(w0));
        w[i + 2] = w2;
        let w3 = w[i + 3]
            .wrapping_add(sigma0!(w[(i + 4) & 15]))
            .wrapping_add(w[(i + 12) & 15])
            .wrapping_add(sigma1!(w1));
        w[i + 3] = w3;
        i += 4;
    }
}

/// Constant-time 8-way register-rotated SHA-256 block compression.
///
/// Zero stack spills inside the 64-round loop, zero register-rotation `mv` instructions, and
/// unconditional volatile zeroization of the rolling message schedule `w` before returning
/// (`PRO-08-01`).
#[inline(never)]
fn hot_compress_words(state: &mut [u32; 8], w: &mut [u32; 16]) {
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    let mut bc_xor = b ^ c;

    let mut i = 0usize;
    loop {
        let kh = &SHA256_K[i];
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
            hot_expand_schedule_16(w);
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
    hot_zeroize_u32s(w);
}

/// Volatile-zeroize a `u32` slice directly in `.sram_hot` (zero RRAM `.text` calls on the
/// online signing hot path, with a `SeqCst` compiler fence matching `zeroize`).
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
pub(crate) fn hot_zeroize_u32s(slice: &mut [u32]) {
    for slot in slice.iter_mut() {
        // SAFETY: `slot` is a valid, 4-byte aligned, exclusively borrowed `&mut u32`.
        unsafe { core::ptr::write_volatile(slot, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Pack an 8-word message/digest with SHA-256 single-block padding (avoids out-of-line `memset`
/// calls for the 6 zero words `w[9..15]`).
#[inline(never)]
fn hot_pack_pad8(w: &mut [u32; 16], src: &[u32; 8], w8: u32, w15: u32) {
    for i in 0..8 {
        w[i] = src[i];
    }
    w[8] = w8;
    hot_zeroize_u32s(&mut w[9..15]);
    w[15] = w15;
}

/// Copy 8 `u32` words without emitting an out-of-line `memcpy` call.
#[inline(never)]
fn hot_copy8(dst: &mut [u32; 8], src: &[u32; 8]) {
    let [a, b, c, d, e, f, g, h] = *src;
    dst[0] = a;
    dst[1] = b;
    dst[2] = c;
    dst[3] = d;
    dst[4] = e;
    dst[5] = f;
    dst[6] = g;
    dst[7] = h;
}

/// Out-of-line XOR of 8-word HMAC key with `ipad`/`opad` so LLVM cannot hoist or spill key words
/// across `hot_compress_words`.
#[inline(never)]
fn hot_xor_key_pad8(w: &mut [u32; 16], key_words: &[u32; 8], pad: u32) {
    for i in 0..8 {
        w[i] = key_words[i] ^ pad;
    }
    for i in 8..16 {
        w[i] = pad;
    }
}

/// In-place pre-keyed HMAC-SHA256 context (`LOW-13`: zero 64 B `sret` copies, intentionally
/// non-`Copy` and non-`Clone`, volatile-zeroized on `Drop`).
struct HotHmacKey {
    inner_state: [u32; 8],
    outer_state: [u32; 8],
}

impl Drop for HotHmacKey {
    fn drop(&mut self) {
        self.inner_state.zeroize();
        self.outer_state.zeroize();
    }
}

impl HotHmacKey {
    /// Zero-cost pre-hashed HMAC-SHA256 key for `K = 0^32` (RFC 6979 §3.2 step d).
    #[inline]
    const fn from_zero32() -> Self {
        Self {
            inner_state: HMAC_ZERO32_INNER,
            outer_state: HMAC_ZERO32_OUTER,
        }
    }

    /// Re-key `self` strictly in place from an 8-word (32-byte) big-endian key (`LOW-13`).
    #[inline(never)]
    fn init_from_words(&mut self, key_words: &[u32; 8]) {
        hot_copy8(&mut self.inner_state, &SHA256_H_INIT);
        hot_copy8(&mut self.outer_state, &SHA256_H_INIT);
        let mut w = [0u32; 16];
        hot_xor_key_pad8(&mut w, key_words, 0x3636_3636);
        hot_compress_words(&mut self.inner_state, &mut w);
        hot_xor_key_pad8(&mut w, key_words, 0x5c5c_5c5c);
        hot_compress_words(&mut self.outer_state, &mut w);
    }

    /// Finish outer HMAC-SHA256 block (`opad || inner_digest`, 96 B = 0x300 bits) directly in
    /// words, volatile-zeroizing `inner` before returning.
    #[inline(never)]
    fn outer_finalize_into(&self, inner: &mut [u32; 8], out: &mut [u32; 8]) {
        let mut outer_w = [0u32; 16];
        hot_pack_pad8(&mut outer_w, inner, 0x8000_0000, 0x0000_0300);
        hot_zeroize_u32s(inner);
        hot_copy8(out, &self.outer_state);
        hot_compress_words(out, &mut outer_w);
    }

    /// Compute `HMAC(self, msg_32b)` directly in words (2 compressions: 1 inner + 1 outer).
    #[inline(never)]
    fn mac_words8_into(&self, msg: &[u32; 8], out: &mut [u32; 8]) {
        let mut inner = [0u32; 8];
        hot_copy8(&mut inner, &self.inner_state);
        let mut w = [0u32; 16];
        hot_pack_pad8(&mut w, msg, 0x8000_0000, 0x0000_0300);
        hot_compress_words(&mut inner, &mut w);
        self.outer_finalize_into(&mut inner, out);
    }

    /// Cold RFC 6979 step h.3 helper: `HMAC(self, V || 0x00)` (33 B -> 97 B = 0x308 bits).
    #[inline(never)]
    fn mac_words8_sep0_into(&self, msg: &[u32; 8], out: &mut [u32; 8]) {
        let mut inner = self.inner_state;
        let mut w = [
            msg[0],
            msg[1],
            msg[2],
            msg[3],
            msg[4],
            msg[5],
            msg[6],
            msg[7],
            0x0080_0000,
            0,
            0,
            0,
            0,
            0,
            0,
            0x0000_0308,
        ];
        hot_compress_words(&mut inner, &mut w);
        self.outer_finalize_into(&mut inner, out);
    }

    /// Compute RFC 6979 step (d) or (f): `HMAC(self, V || sep || priv || h1 [|| extra])` directly
    /// in word form (zero byte-buffer streaming overhead, optional precomputed step-d Block 0 IV).
    #[inline(never)]
    fn mac_rfc6979_step_into(
        &self,
        precomp_block0: Option<&[u32; 8]>,
        v: &[u32; 8],
        sep: u8,
        priv_w: &[u32; 8],
        h1_w: &[u32; 8],
        extra_w: Option<&[u32; 8]>,
        out: &mut [u32; 8],
    ) {
        let mut w = [0u32; 16];
        // `LOW-8B-1`: Populate single `inner` buffer in place (no unzeroized `st` stack temporary).
        let mut inner = [0u32; 8];
        match precomp_block0 {
            Some(pre) => hot_copy8(&mut inner, pre),
            None => {
                hot_copy8(&mut inner, &self.inner_state);
                for i in 0..8 {
                    w[i] = v[i];
                }
                w[8] = ((sep as u32) << 24) | (priv_w[0] >> 8);
                for i in 1..8 {
                    w[8 + i] = (priv_w[i - 1] << 24) | (priv_w[i] >> 8);
                }
                hot_compress_words(&mut inner, &mut w);
            }
        }

        // Block 1: priv_be[31] || h1_octets[0..32] || (padding OR extra[0..31]).
        w[0] = (priv_w[7] << 24) | (h1_w[0] >> 8);
        for i in 1..8 {
            w[i] = (h1_w[i - 1] << 24) | (h1_w[i] >> 8);
        }
        if let Some(ex) = extra_w {
            w[8] = (h1_w[7] << 24) | (ex[0] >> 8);
            for i in 1..8 {
                w[8 + i] = (ex[i - 1] << 24) | (ex[i] >> 8);
            }
            hot_compress_words(&mut inner, &mut w);

            // Block 2: extra[31] || 0x80 || 0..0 || 1544 bits (0x608 = (64 + 129) * 8).
            w = [0u32; 16];
            w[0] = (ex[7] << 24) | 0x0080_0000;
            w[15] = 0x0000_0608;
            hot_compress_words(&mut inner, &mut w);
        } else {
            // Deterministic (97 B msg -> 161 B inner = 1288 bits = 0x508).
            w[8] = (h1_w[7] << 24) | 0x0080_0000;
            for slot in &mut w[9..15] {
                *slot = 0;
            }
            w[15] = 0x0000_0508;
            hot_compress_words(&mut inner, &mut w);
        }

        self.outer_finalize_into(&mut inner, out);
    }

    /// Compute `HMAC(self, tag_seq_30b || hedge_32b || attempt_le_4b)` (66 B message -> 130 B
    /// inner = 1040 bits = `0x0410`) directly in words for precomputed nonce pool derivation.
    #[inline(never)]
    fn mac_pool_nonce_into(
        &self,
        tag_seq_30b: &[u8; 30],
        hedge_32b: &[u8; 32],
        attempt: u32,
        out: &mut [u32; 8],
    ) {
        let att = attempt.to_le_bytes();
        let mut inner = [0u32; 8];
        hot_copy8(&mut inner, &self.inner_state);
        let mut w = [0u32; 16];
        // Pack Block 0 directly into `w[0..16]` without staging through a 64-byte stack buffer:
        // `tag_seq_30b[0..30] || hedge_32b[0..32] || att[0..2]`.
        let mut i = 0usize;
        while i < 7 {
            let off = i * 4;
            w[i] = be_u32(
                tag_seq_30b[off],
                tag_seq_30b[off + 1],
                tag_seq_30b[off + 2],
                tag_seq_30b[off + 3],
            );
            i += 1;
        }
        w[7] = be_u32(tag_seq_30b[28], tag_seq_30b[29], hedge_32b[0], hedge_32b[1]);
        let mut i = 0usize;
        while i < 7 {
            let off = 2 + i * 4;
            w[8 + i] = be_u32(
                hedge_32b[off],
                hedge_32b[off + 1],
                hedge_32b[off + 2],
                hedge_32b[off + 3],
            );
            i += 1;
        }
        w[15] = be_u32(hedge_32b[30], hedge_32b[31], att[0], att[1]);
        hot_compress_words(&mut inner, &mut w);

        // Block 1: att[2..4] || 0x80 || zeros || bit_len = (64 + 66) * 8 = 1040 (0x0410).
        w[0] = be_u32(att[2], att[3], 0x80, 0x00);
        hot_zeroize_u32s(&mut w[1..15]);
        w[15] = 0x0000_0410;
        hot_compress_words(&mut inner, &mut w);

        self.outer_finalize_into(&mut inner, out);
    }
}

/// Precompute the SHA-256 chaining state after Block 0 of RFC 6979 §3.2 step (d) directly into
/// caller-owned `out` (`LOW-8B-1`: zero unzeroized stack return temporary):
/// `SHA256_compress(HMAC_ZERO32_INNER, [0x01; 32] || 0x00 || priv_be[0..31])`.
///
/// Since `BioP256SignEngine` holds a fixed private key `d` across handshakes, precomputing this
/// 32-byte intermediate state once at boot saves 1 full SHA-256 block compression on EVERY
/// signature (100% bit-for-bit identical RFC 6979 & hedged outputs!).
pub(crate) fn precompute_rfc6979_step_d_block0_into(priv_be: &[u8; 32], out: &mut [u32; 8]) {
    let mut priv_w = be_bytes_to_be_words(priv_be);
    hot_copy8(out, &HMAC_ZERO32_INNER);
    let mut w = [0u32; 16];
    for slot in &mut w[0..8] {
        *slot = 0x0101_0101;
    }
    w[8] = priv_w[0] >> 8;
    for i in 1..8 {
        w[8 + i] = (priv_w[i - 1] << 24) | (priv_w[i] >> 8);
    }
    priv_w.zeroize();
    hot_compress_words(out, &mut w);
}

// =============================================================================
// Constant-Time P-256 Scalar Utilities
// =============================================================================

/// Write a 32-byte big-endian scalar directly into 8 little-endian `u32` words in place
/// (avoids transient `[u32; 8]` return-value stack copies for secret scalars).
#[inline]
pub(crate) fn write_be_bytes_as_le_words(be: &[u8; 32], out: &mut [u32; 8]) {
    for i in 0..8 {
        let off = 28 - i * 4;
        out[i] = be_u32(be[off], be[off + 1], be[off + 2], be[off + 3]);
    }
}

/// Convert a 32-byte big-endian scalar (SEC1 / RFC 6979 wire format) into 8 little-endian `u32`
/// words as consumed by Baochip-1x BIO P-256 FIFOs (`words[0]` = least-significant 32 bits).
#[inline]
pub fn be_bytes_to_le_words(be: &[u8; 32]) -> [u32; 8] {
    let mut out = [0u32; 8];
    write_be_bytes_as_le_words(be, &mut out);
    out
}

/// Serialize 8 little-endian `u32` words into 32 big-endian bytes directly into `dst`.
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
fn write_le_words_be(words: &[u32; 8], dst: &mut [u8; 32]) {
    let mut i = 0usize;
    while i < 8 {
        let w = words[i];
        let off = 28 - i * 4;
        dst[off] = (w >> 24) as u8;
        dst[off + 1] = (w >> 16) as u8;
        dst[off + 2] = (w >> 8) as u8;
        dst[off + 3] = w as u8;
        i += 1;
    }
}

/// Convert 8 little-endian `u32` words from Baochip-1x BIO P-256 FIFOs into 32 big-endian bytes.
#[inline]
pub fn le_words_to_be_bytes(words: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    write_le_words_be(words, &mut out);
    out
}

/// Constant-time subtraction `out = a - b` on 8 LE `u32` limbs using native 32-bit
/// `overflowing_sub`, returning final `borrow` (`0` or `1`).
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
fn sub_u256_le(a: &[u32; 8], b: &[u32; 8], out: &mut [u32; 8]) -> u32 {
    let mut borrow = 0u32;
    let mut i = 0usize;
    while i < 8 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = (b1 as u32) | (b2 as u32);
        i += 1;
    }
    borrow
}

/// Constant-time check: returns `Choice(1)` iff `a == 0`.
#[inline]
fn is_zero_u256_le(a: &[u32; 8]) -> Choice {
    let mut acc = 0u32;
    for &w in a {
        acc |= w;
    }
    acc.ct_eq(&0)
}

/// Constant-time borrow-only comparison: returns `Choice(1)` iff `a < b` (unsigned 256-bit LE limbs).
///
/// Runs entirely in registers with zero stack `diff` buffer and zero `zeroize`.
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
fn lt_u256_le(a: &[u32; 8], b: &[u32; 8]) -> Choice {
    let mut borrow = 0u32;
    let mut i = 0usize;
    while i < 8 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (_, b2) = d1.overflowing_sub(borrow);
        borrow = (b1 as u32) | (b2 as u32);
        i += 1;
    }
    Choice::from(borrow as u8)
}

/// Constant-time conditional selection on 8 LE `u32` limbs (`choice == 1 => b`, else `a`).
#[inline]
fn select_u256_le(a: &[u32; 8], b: &[u32; 8], choice: Choice) -> [u32; 8] {
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = u32::conditional_select(&a[i], &b[i], choice);
    }
    out
}

/// Constant-time classification of `w` against `[1, P256_N - 1]` (`LOW-12`).
///
/// Distinguishes retryable `w == 0` (RFC 6979 step h.3) from `w >= P256_N` (unreduced / faulted
/// hardware output that must immediately halt & scrub BIO SRAM with `HardwareFault`).
#[inline]
pub(crate) fn classify_scalar_le(w: &[u32; 8]) -> ScalarCheck {
    let is_zero = bool::from(is_zero_u256_le(w));
    let in_range = bool::from(lt_u256_le(w, &P256_N_LE));
    if !in_range {
        ScalarCheck::OutOfRange
    } else if is_zero {
        ScalarCheck::Zero
    } else {
        ScalarCheck::Valid
    }
}

/// Constant-time check: returns `Choice(1)` iff `1 <= w < P256_N` (8 little-endian `u32` limbs).
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
fn is_valid_scalar_ct(w: &[u32; 8]) -> Choice {
    !is_zero_u256_le(w) & lt_u256_le(w, &P256_N_LE)
}

/// Constant-time check: returns `true` iff `1 <= w < P256_N` (8 little-endian `u32` limbs).
#[inline]
pub(crate) fn is_valid_scalar_le(w: &[u32; 8]) -> bool {
    bool::from(is_valid_scalar_ct(w))
}

/// Constant-time check: returns `true` iff `1 <= w < P256_N` (8 big-endian `u32` words).
#[inline]
fn is_valid_scalar_be_words(be_w: &[u32; 8]) -> bool {
    let mut le = [
        be_w[7], be_w[6], be_w[5], be_w[4], be_w[3], be_w[2], be_w[1], be_w[0],
    ];
    let ok = is_valid_scalar_le(&le);
    le.zeroize();
    ok
}

/// Constant-time check: returns `true` iff `1 <= x < P256_N` (big-endian bytes).
#[inline]
pub fn is_valid_scalar_be(x_be: &[u8; 32]) -> bool {
    let mut w = be_bytes_to_le_words(x_be);
    let ok = is_valid_scalar_le(&w);
    w.zeroize();
    ok
}

/// Constant-time reduction `w mod P256_N` on 8 little-endian `u32` limbs (since `2^256 < 2*n`).
#[inline]
pub(crate) fn reduce_mod_n_le(w: &[u32; 8]) -> [u32; 8] {
    let mut diff = [0u32; 8];
    let borrow = sub_u256_le(w, &P256_N_LE, &mut diff);
    // If borrow == 0, then w >= n, so select `diff`; else select `w`.
    let out = select_u256_le(w, &diff, Choice::from((borrow ^ 1) as u8));
    diff.zeroize();
    out
}

/// Constant-time reduction `x mod P256_N` returning 8 big-endian `u32` words.
#[inline]
fn reduce_mod_n_be_words(x_be: &[u8; 32]) -> [u32; 8] {
    let mut le = be_bytes_to_le_words(x_be);
    let mut reduced = reduce_mod_n_le(&le);
    le.zeroize();
    let out = [
        reduced[7], reduced[6], reduced[5], reduced[4], reduced[3], reduced[2], reduced[1],
        reduced[0],
    ];
    reduced.zeroize();
    out
}

/// Constant-time reduction `x mod P256_N` for any 256-bit integer `x` (since `2^256 < 2*n`).
#[inline]
pub fn reduce_mod_n_be(x_be: &[u8; 32]) -> [u8; 32] {
    let mut w = be_bytes_to_le_words(x_be);
    let mut reduced = reduce_mod_n_le(&w);
    w.zeroize();
    let out = le_words_to_be_bytes(&reduced);
    reduced.zeroize();
    out
}

/// Constant-time low-S normalization on 8 little-endian `u32` limbs (`PRO-08-07`, `Helium #56 LOW-01`).
#[inline]
pub(crate) fn normalize_low_s_le(s_le: &[u32; 8]) -> ([u32; 8], Choice) {
    let mut s = reduce_mod_n_le(s_le);
    // s > floor(n/2)  <=>  floor(n/2) < s
    let is_high = lt_u256_le(&P256_HALF_N_LE, &s);
    let mut neg_s = [0u32; 8];
    let _ = sub_u256_le(&P256_N_LE, &s, &mut neg_s);
    let out = select_u256_le(&s, &neg_s, is_high);
    s.zeroize();
    neg_s.zeroize();
    (out, is_high)
}

/// Constant-time low-S normalization per BIP-62 / RFC 6979 / TLS best practice:
/// reduces `s` modulo `P256_N` (preventing underflow if an external caller passes `s >= n`,
/// `PRO-08-07`), then if `s > floor(n / 2)`, replaces `s` with `n - s`.
///
/// Returns `(normalized_s_be, was_high_s)`.
#[inline]
pub fn normalize_low_s_be(s_be: &[u8; 32]) -> ([u8; 32], bool) {
    let mut s_le = be_bytes_to_le_words(s_be);
    let (mut out_le, is_high) = normalize_low_s_le(&s_le);
    s_le.zeroize();
    let res = le_words_to_be_bytes(&out_le);
    out_le.zeroize();
    (res, bool::from(is_high))
}

// =============================================================================
// Constant-Time `.sram_hot` CIOS Montgomery Arithmetic mod n & Online ECDSA
// =============================================================================

/// Branchless constant-time mask (`0` or `0xFFFF_FFFF`) from a `0`/`1` flag guarded by
/// `core::hint::black_box` so LLVM cannot lower masked selection into secret-dependent branches.
#[inline(always)]
fn ct_mask_u32(flag01: u32) -> u32 {
    core::hint::black_box(0u32.wrapping_sub(flag01 & 1))
}

/// Constant-time branchless conditional select `out = if (flag01 & 1) != 0 { b } else { a }`
/// on 8 LE `u32` limbs using `ct_mask_u32` (`core::hint::black_box`), in `.sram_hot`.
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
fn ct_select_u256_le_into(a: &[u32; 8], b: &[u32; 8], flag01: u32, out: &mut [u32; 8]) {
    let mask = ct_mask_u32(flag01);
    let mut i = 0usize;
    while i < 8 {
        out[i] = a[i] ^ ((a[i] ^ b[i]) & mask);
        i += 1;
    }
}

/// In-place `.sram_hot` 8-limb CIOS Montgomery multiplication modulo NIST P-256 group order `n`:
/// writes `a * b * R^-1 mod n` (where `R = 2^256`) directly into `out` (zero `sret` copies).
///
/// Precondition: `b < n` (and `a < 2^256`; both `< n` in standard Montgomery use).
/// Runs in `.sram_hot` using fixed-cycle RV32M `mul`/`mulhu` instructions and branchless
/// `core::hint::black_box` conditional subtraction of [`P256_N_LE`], volatile-zeroizing all
/// intermediate stack words before returning.
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
fn mont_mul_n_le_into(a: &[u32; 8], b: &[u32; 8], out: &mut [u32; 8]) {
    let mut t = [0u32; 10];
    let mut i = 0usize;
    while i < 8 {
        // 1. Multiply-accumulate: t[0..9] += a[i] * b[0..8]
        let ai = a[i] as u64;
        let mut c: u64 = 0;
        let mut j = 0usize;
        while j < 8 {
            let prod = (t[j] as u64) + ai * (b[j] as u64) + c;
            t[j] = prod as u32;
            c = prod >> 32;
            j += 1;
        }
        let sum = (t[8] as u64) + c;
        t[8] = sum as u32;
        t[9] = (sum >> 32) as u32;

        // 2. Montgomery reduction step: m = t[0] * (-n^-1) mod 2^32, t = (t + m * n) / 2^32
        let m = t[0].wrapping_mul(P256_N0INV_N) as u64;
        let p0 = (t[0] as u64) + m * (P256_N_LE[0] as u64);
        let mut c: u64 = p0 >> 32;
        let mut j = 1usize;
        while j < 8 {
            let prod = (t[j] as u64) + m * (P256_N_LE[j] as u64) + c;
            t[j - 1] = prod as u32;
            c = prod >> 32;
            j += 1;
        }
        let sum = (t[8] as u64) + c;
        t[7] = sum as u32;
        t[8] = t[9].wrapping_add((sum >> 32) as u32);
        i += 1;
    }

    // Branchless conditional subtraction of P256_N_LE:
    // Since T < n + b < 2n, T >= n iff t[8] == 1 || borrow == 0.
    let mut diff = [0u32; 8];
    let mut borrow: u64 = 0;
    let mut j = 0usize;
    while j < 8 {
        let d = (t[j] as u64)
            .wrapping_sub(P256_N_LE[j] as u64)
            .wrapping_sub(borrow);
        diff[j] = d as u32;
        borrow = (d >> 63) & 1;
        j += 1;
    }
    let need_sub = t[8] | ((borrow as u32) ^ 1);
    let mask = ct_mask_u32(need_sub);
    let mut j = 0usize;
    while j < 8 {
        out[j] = t[j] ^ ((t[j] ^ diff[j]) & mask);
        j += 1;
    }
    hot_zeroize_u32s(&mut t);
    hot_zeroize_u32s(&mut diff);
}

/// Constant-time 8-limb CIOS Montgomery multiplication modulo NIST P-256 group order `n`:
/// computes `a * b * R^-1 mod n` where `R = 2^256`.
///
/// Precondition: `b < n` (and `a < 2^256`; both `< n` in standard Montgomery use).
#[inline]
pub fn mont_mul_n_le(a: &[u32; 8], b: &[u32; 8]) -> [u32; 8] {
    let mut out = [0u32; 8];
    mont_mul_n_le_into(a, b, &mut out);
    out
}

/// In-place `.sram_hot` constant-time modular addition `out = (a + b) mod P256_N` on 8 LE `u32`
/// limbs (inputs `a < n`, `b < n`), with branchless `black_box` select masks and zero `sret` copy.
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
fn add_mod_n_le_into(a: &[u32; 8], b: &[u32; 8], out: &mut [u32; 8]) {
    let mut sum = [0u32; 8];
    let mut carry: u64 = 0;
    let mut j = 0usize;
    while j < 8 {
        let acc = (a[j] as u64) + (b[j] as u64) + carry;
        sum[j] = acc as u32;
        carry = acc >> 32;
        j += 1;
    }

    let mut diff = [0u32; 8];
    let mut borrow: u64 = 0;
    let mut j = 0usize;
    while j < 8 {
        let d = (sum[j] as u64)
            .wrapping_sub(P256_N_LE[j] as u64)
            .wrapping_sub(borrow);
        diff[j] = d as u32;
        borrow = (d >> 63) & 1;
        j += 1;
    }
    let need_sub = (carry as u32) | ((borrow as u32) ^ 1);
    let mask = ct_mask_u32(need_sub);
    let mut j = 0usize;
    while j < 8 {
        out[j] = sum[j] ^ ((sum[j] ^ diff[j]) & mask);
        j += 1;
    }
    hot_zeroize_u32s(&mut sum);
    hot_zeroize_u32s(&mut diff);
}

/// Constant-time modular addition `(a + b) mod P256_N` on 8 little-endian `u32` limbs
/// (inputs `a < n`, `b < n`), running in `.sram_hot` with branchless `black_box` select masks.
#[inline]
pub fn add_mod_n_le(a: &[u32; 8], b: &[u32; 8]) -> [u32; 8] {
    let mut out = [0u32; 8];
    add_mod_n_le_into(a, b, &mut out);
    out
}

/// Constant-time DPA-masked online ECDSA P-256 signing finalization from a precomputed
/// single-use nonce `(r_le, k_inv_m_le)` where `k_inv_m_le = k^-1 * R mod n` and
/// `d_m_le = d * R mod n`.
///
/// Uses the 3-multiplication masked form so `d_m` is NEVER multiplied directly by public `r`:
/// 1. `t1 = MontMul(r, k^-1 * R) = r * k^-1 mod n` (uniformly random mask!)
/// 2. `t2 = MontMul(t1, d * R) = r * k^-1 * d mod n`
/// 3. `t3 = MontMul(z mod n, k^-1 * R) = z * k^-1 mod n`
/// 4. `s  = (t3 + t2) mod n = k^-1 * (z + r * d) mod n`
///
/// Returns `Some((sig_64b, was_high_s))` with strict low-S normalization, or `None` if `r` or `s`
/// is not in `[1, n - 1]`. Unconditionally volatile-zeroizes all stack intermediates before return.
#[inline(never)]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
pub fn sign_online_masked_le(
    z_le: &[u32; 8],
    d_m_le: &[u32; 8],
    r_le: &[u32; 8],
    k_inv_m_le: &[u32; 8],
) -> Option<([u8; 64], bool)> {
    let inputs_ok = is_valid_scalar_ct(r_le) & is_valid_scalar_ct(k_inv_m_le);
    if !bool::from(inputs_ok) {
        return None;
    }

    // Single flat scratch buffer for all secret intermediates (`z_red`, `t1`/`t3`/`neg_s`,
    // `t2`/`s_low_le`, `s_le`), written strictly in place via `*_into` helpers (zero `sret`
    // temporaries!) and volatile-zeroized with ONE `hot_zeroize_u32s` call on exit.
    let mut tmp = [[0u32; 8]; 3];
    let [s0, s1, s2] = &mut tmp;

    // s0 = z_le mod n (using s1 as subtraction scratch, branchless via `ct_mask_u32`).
    let z_borrow = sub_u256_le(z_le, &P256_N_LE, s1);
    ct_select_u256_le_into(z_le, s1, z_borrow ^ 1, s0);

    // 1. t1 = MontMul(r, k^-1 * R) -> s1
    mont_mul_n_le_into(r_le, k_inv_m_le, s1);
    // 2. t2 = MontMul(t1, d * R) -> s2
    mont_mul_n_le_into(s1, d_m_le, s2);
    // 3. t3 = MontMul(z_red, k^-1 * R) -> s1 (overwrites dead t1)
    mont_mul_n_le_into(s0, k_inv_m_le, s1);
    // 4. s_le = (t3 + t2) mod n -> s0 (overwrites dead z_red)
    add_mod_n_le_into(s1, s2, s0);

    let out = if bool::from(is_valid_scalar_ct(s0)) {
        // Low-S normalization without redundant `reduce_mod_n_le` (already `1 <= s_le < n`):
        // s1 = n - s_le, then branchless select into s2 (overwrites dead t2).
        let is_high = lt_u256_le(&P256_HALF_N_LE, s0);
        let _ = sub_u256_le(&P256_N_LE, s0, s1);
        ct_select_u256_le_into(s0, s1, is_high.unwrap_u8() as u32, s2);

        let mut sig = [0u8; 64];
        let (sig_r, sig_s) = sig.split_at_mut(32);
        if let (Ok(r_dst), Ok(s_dst)) = (
            <&mut [u8; 32]>::try_from(sig_r),
            <&mut [u8; 32]>::try_from(sig_s),
        ) {
            write_le_words_be(r_le, r_dst);
            write_le_words_be(s2, s_dst);
        }
        Some((sig, bool::from(is_high)))
    } else {
        None
    };

    hot_zeroize_u32s(tmp.as_flattened_mut());
    out
}

// =============================================================================
// RFC 6979 §3.2 / §3.6 Deterministic & Hedged DRBG + HedgeDrbg
// =============================================================================

/// RFC 6979 §3.2 HMAC-SHA256 DRBG for NIST P-256 (`qlen = 256`, `hlen = 256`).
///
/// Supports both pure RFC 6979 deterministic nonces (`extra_entropy = None`, bit-exact with
/// `p256::ecdsa::SigningKey::sign_prehash` and RFC 6979 Appendix A.2.5) and RFC 6979 §3.6
/// hedged nonces (`extra_entropy = Some(&trng_32b)`) for fault-injection defense-in-depth.
///
/// Intentionally non-`Clone` (`PRO-08-05`) to prevent accidental DRBG duplication and ECDSA
/// nonce reuse.
pub struct Rfc6979Drbg {
    k_mac: HotHmacKey,
    v: [u32; 8],
    first_candidate: bool,
}

impl Drop for Rfc6979Drbg {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Rfc6979Drbg {
    /// Inert zeroed DRBG slot for in-place engine storage (`MED-8B-1`).
    pub(crate) const fn empty() -> Self {
        Self {
            k_mac: HotHmacKey {
                inner_state: [0u32; 8],
                outer_state: [0u32; 8],
            },
            v: [0u32; 8],
            first_candidate: true,
        }
    }

    /// Volatile-zeroize `k_mac` (`inner_state` + `outer_state`) and `v` in place (`MED-8B-1`).
    pub(crate) fn zeroize(&mut self) {
        hot_zeroize_u32s(&mut self.k_mac.inner_state);
        hot_zeroize_u32s(&mut self.k_mac.outer_state);
        hot_zeroize_u32s(&mut self.v);
        self.first_candidate = true;
    }

    /// Checked constructor returning `None` if `priv_be` is not a valid P-256 scalar (`1 <= d < n`).
    pub fn try_new(
        priv_be: &[u8; 32],
        digest_be: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
    ) -> Option<Self> {
        if !is_valid_scalar_be(priv_be) {
            return None;
        }
        Some(Self::init_unchecked(None, priv_be, digest_be, extra_entropy))
    }

    /// Initialize an RFC 6979 §3.2 DRBG from private key `d` (`1 <= d < n`), 32-byte SHA-256
    /// prehash digest `h1`, and optional 32-byte §3.6 additional entropy `extra`.
    pub fn new(priv_be: &[u8; 32], digest_be: &[u8; 32], extra_entropy: Option<&[u8; 32]>) -> Self {
        debug_assert!(is_valid_scalar_be(priv_be), "Rfc6979Drbg requires 1 <= d < n");
        Self::init_unchecked(None, priv_be, digest_be, extra_entropy)
    }

    /// Initialize (or re-initialize) `self` strictly in place (`MED-8B-1`: zero struct moves,
    /// avoiding unzeroized copies of `v == k` or `k_mac` inside `Option<ActiveJob>`).
    pub(crate) fn init_in_place(
        &mut self,
        precomp_d0: Option<&[u32; 8]>,
        priv_be: &[u8; 32],
        digest_be: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
    ) {
        debug_assert!(is_valid_scalar_be(priv_be), "Rfc6979Drbg requires 1 <= d < n");
        // Step a/b/c: h1 -> bits2octets(h1) = digest mod n (for P-256 qlen == hlen == 256).
        let mut priv_w = be_bytes_to_be_words(priv_be);
        let mut h1_w = reduce_mod_n_be_words(digest_be);
        let mut extra_w = extra_entropy.map(be_bytes_to_be_words);

        // Pre-hashed `K = 0^32` HMAC key saves 2 SHA-256 block compressions; caching `k_mac`
        // across `(e, f)` and `(g, h)` saves 4 more; optional `precomp_d0` saves 1 more!
        hot_copy8(&mut self.k_mac.inner_state, &HMAC_ZERO32_INNER);
        hot_copy8(&mut self.k_mac.outer_state, &HMAC_ZERO32_OUTER);
        self.v = [0x0101_0101u32; 8];
        self.first_candidate = true;

        let mut k_next = [0u32; 8];
        // Step d/e (sep = 0x00, reusing optional `precomp_d0`):
        self.k_mac.mac_rfc6979_step_into(
            precomp_d0,
            &self.v,
            0x00,
            &priv_w,
            &h1_w,
            extra_w.as_ref(),
            &mut k_next,
        );
        self.k_mac.init_from_words(&k_next);
        k_next.zeroize();
        self.update_v();

        // Step f/g (sep = 0x01):
        self.k_mac.mac_rfc6979_step_into(
            None,
            &self.v,
            0x01,
            &priv_w,
            &h1_w,
            extra_w.as_ref(),
            &mut k_next,
        );
        self.k_mac.init_from_words(&k_next);
        k_next.zeroize();
        self.update_v();

        priv_w.zeroize();
        h1_w.zeroize();
        if let Some(ref mut ex) = extra_w {
            ex.zeroize();
        }
    }

    #[inline]
    fn update_v(&mut self) {
        let mut v_next = [0u32; 8];
        self.k_mac.mac_words8_into(&self.v, &mut v_next);
        self.v.zeroize();
        self.v = v_next;
        v_next.zeroize();
    }

    #[inline(never)]
    fn step_h3(&mut self) {
        let mut k_next = [0u32; 8];
        self.k_mac.mac_words8_sep0_into(&self.v, &mut k_next);
        // `LOW-13`: Re-key in place (zero 64-byte `sret` copy).
        self.k_mac.init_from_words(&k_next);
        k_next.zeroize();
        self.update_v();
    }

    fn init_unchecked(
        precomp_d0: Option<&[u32; 8]>,
        priv_be: &[u8; 32],
        digest_be: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
    ) -> Self {
        let mut drbg = Self::empty();
        drbg.init_in_place(precomp_d0, priv_be, digest_be, extra_entropy);
        drbg
    }

    /// Generate the next valid candidate scalar `k` in `[1, n - 1]` (big-endian bytes).
    ///
    /// Per RFC 6979 §3.2 step h: if the caller rejects a candidate (because `r == 0` or `s == 0`),
    /// calling `next_k()` again automatically performs the step h.3 reseed (`K = HMAC_K(V || 0x00);
    /// V = HMAC_K(V)`) before producing the next candidate.
    pub fn next_k(&mut self) -> [u8; 32] {
        if !self.first_candidate {
            self.step_h3();
        }
        self.first_candidate = false;

        loop {
            // For P-256 (qlen = 256, hlen = 256), a single HMAC output fills T (32 bytes).
            self.update_v();
            if is_valid_scalar_be_words(&self.v) {
                return be_words_to_be_bytes(&self.v);
            }
            self.step_h3();
        }
    }
}

/// Compact backtracking-resistant internal hedging DRBG (`PRO-09-3`, BoringSSL-style).
///
/// Generates fresh 32-byte RFC 6979 §3.6 `extra_entropy` for every `submit_sign` /
/// `submit_p256_sign` invocation and ratchets its internal key immediately after each draw.
/// Uses the in-place `HotHmacKey` (`LOW-13`: zero 64 B `sret` copies, 100% bit-exact).
pub(crate) struct HedgeDrbg {
    key_words: [u32; 8],
    counter: u64,
}

impl HedgeDrbg {
    const INIT_TAG: &'static [u8] = b"BAO-P256-HEDGE-INIT-v1";
    const RESEED_TAG: &'static [u8] = b"BAO-P256-HEDGE-RESEED-v1";
    const POOL_NONCE_TAG: &'static [u8] = b"BAO-P256-NONCE-POOL-v1";

    pub(crate) fn new(seed: &[u8; 32]) -> Self {
        let mut key_bytes = sha256_slices(&[Self::INIT_TAG, seed]);
        let key_words = be_bytes_to_be_words(&key_bytes);
        key_bytes.zeroize();
        Self {
            key_words,
            counter: 0,
        }
    }

    pub(crate) fn reseed(&mut self, entropy: &[u8; 32]) {
        let mut cur_bytes = be_words_to_be_bytes(&self.key_words);
        let mut next = sha256_slices(&[Self::RESEED_TAG, &cur_bytes, entropy]);
        cur_bytes.zeroize();
        self.key_words.zeroize();
        self.key_words = be_bytes_to_be_words(&next);
        next.zeroize();
    }

    /// Generate fresh 32-byte RFC 6979 §3.6 hedging entropy and immediately ratchet `self.key_words`.
    ///
    /// All 6 SHA-256 block compressions execute in place via `HotHmacKey` / `hot_compress_words`.
    pub(crate) fn next_entropy(&mut self, digest: &[u8; 32]) -> [u8; 32] {
        let ctr = self.counter.to_le_bytes();
        self.counter = self.counter.wrapping_add(1);

        // `LOW-13`: In-place key schedule initialization (zero 64-byte `sret` copy).
        let mut mac = HotHmacKey::from_zero32();
        mac.init_from_words(&self.key_words);

        // 1. out = HMAC(key, "OUT" || ctr_le(8) || digest(32))  [43 B -> 107 B = 856 bits = 0x358]
        let mut inner = mac.inner_state;
        let mut w = [0u32; 16];
        w[0] = be_u32(b'O', b'U', b'T', ctr[0]);
        w[1] = be_u32(ctr[1], ctr[2], ctr[3], ctr[4]);
        w[2] = be_u32(ctr[5], ctr[6], ctr[7], digest[0]);
        for i in 0..7 {
            let off = 1 + i * 4;
            w[3 + i] = be_u32(
                digest[off],
                digest[off + 1],
                digest[off + 2],
                digest[off + 3],
            );
        }
        w[10] = be_u32(digest[29], digest[30], digest[31], 0x80);
        w[15] = 0x0000_0358;
        hot_compress_words(&mut inner, &mut w);
        let mut out_words = [0u32; 8];
        mac.outer_finalize_into(&mut inner, &mut out_words);

        // 2. next_key = HMAC(key, "KEY" || ctr_le(8))  [11 B -> 75 B = 600 bits = 0x258]
        inner = mac.inner_state;
        w = [0u32; 16];
        w[0] = be_u32(b'K', b'E', b'Y', ctr[0]);
        w[1] = be_u32(ctr[1], ctr[2], ctr[3], ctr[4]);
        w[2] = be_u32(ctr[5], ctr[6], ctr[7], 0x80);
        w[15] = 0x0000_0258;
        hot_compress_words(&mut inner, &mut w);
        let mut next_key = [0u32; 8];
        mac.outer_finalize_into(&mut inner, &mut next_key);

        drop(mac);
        self.key_words.zeroize();
        self.key_words = next_key;
        next_key.zeroize();

        let out = be_words_to_be_bytes(&out_words);
        out_words.zeroize();
        out
    }

    /// Derive a fresh single-use P-256 nonce `k` in `[1, n - 1]` for the precomputed nonce pool.
    ///
    /// Mixes `(priv_be, b"BAO-P256-NONCE-POOL-v1" || refill_seq.to_le_bytes(), fresh_hedge_32b)`
    /// via HMAC-SHA256 with constant-time rejection sampling into `[1, n - 1]` and immediate
    /// `HedgeDrbg` ratcheting, volatile-zeroizing all secret intermediates before returning.
    pub(crate) fn derive_pool_nonce_k(&mut self, priv_be: &[u8; 32], refill_seq: u64) -> [u8; 32] {
        debug_assert_eq!(Self::POOL_NONCE_TAG.len(), 22);
        let mut tag_seq = [0u8; 30];
        tag_seq[..22].copy_from_slice(Self::POOL_NONCE_TAG);
        tag_seq[22..30].copy_from_slice(&refill_seq.to_le_bytes());

        // Domain-separated 32-byte context for ratcheted `next_entropy`.
        let mut ctx = [0u8; 32];
        ctx[..30].copy_from_slice(&tag_seq);
        let mut fresh_hedge = self.next_entropy(&ctx);
        ctx.zeroize();

        let mut priv_w = be_bytes_to_be_words(priv_be);
        let mut mac = HotHmacKey::from_zero32();
        mac.init_from_words(&priv_w);
        priv_w.zeroize();

        let mut cand_w = [0u32; 8];
        let mut attempt = 0u32;
        loop {
            mac.mac_pool_nonce_into(&tag_seq, &fresh_hedge, attempt, &mut cand_w);
            if is_valid_scalar_be_words(&cand_w) {
                let k_be = be_words_to_be_bytes(&cand_w);
                hot_zeroize_u32s(&mut cand_w);
                fresh_hedge.zeroize();
                tag_seq.zeroize();
                drop(mac);
                return k_be;
            }
            attempt = attempt.wrapping_add(1);
            if attempt == 0 {
                let mut re_ctx = [0u8; 32];
                re_ctx[..30].copy_from_slice(&tag_seq);
                re_ctx[31] = 1;
                fresh_hedge.zeroize();
                fresh_hedge = self.next_entropy(&re_ctx);
                re_ctx.zeroize();
            }
        }
    }
}

impl Drop for HedgeDrbg {
    fn drop(&mut self) {
        self.key_words.zeroize();
        self.counter.zeroize();
    }
}

/// Convenience one-shot RFC 6979 first candidate nonce `k` in `[1, n - 1]` (big-endian bytes).
pub fn rfc6979_first_k(
    priv_be: &[u8; 32],
    digest_be: &[u8; 32],
    extra_entropy: Option<&[u8; 32]>,
) -> [u8; 32] {
    let mut drbg = Rfc6979Drbg::new(priv_be, digest_be, extra_entropy);
    drbg.next_k()
}
