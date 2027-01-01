//! Compact, fast `#![no_std]` standard 64-bit Keccak-f[1600] (FIPS 202) for RV32IMAC & host.
//!
//! Uses standard little-endian `[u64; 25]` lanes with a 1-round-unrolled, lane-complemented,
//! constant-time permutation kept in XIP RRAM (not `.sram_hot`, since `BAOWEB-2K1P` runs 100% of
//! Keccak on BIO Cores `0 & 1`), eliminating all bit-interleave conversions, table lookups, and
//! intermediate XOF block buffers.
//!
//! All state buffers implement [`Zeroize`] and are volatile-zeroized on [`Drop`].

use zeroize::Zeroize;

/// SHA3-256 sponge rate in bytes (`(1600 - 512) / 8 = 136`).
pub const SHA3_256_RATE: usize = 136;
/// SHA3-512 sponge rate in bytes (`(1600 - 1024) / 8 = 72`).
pub const SHA3_512_RATE: usize = 72;
/// SHAKE128 sponge rate in bytes (`(1600 - 256) / 8 = 168` = `42` `u32` words).
pub const SHAKE128_RATE: usize = 168;
/// SHAKE128 sponge rate in little-endian `u32` words.
#[cfg(test)]
pub const SHAKE128_RATE_WORDS: usize = SHAKE128_RATE / 4;
/// SHAKE256 sponge rate in bytes (`(1600 - 512) / 8 = 136`).
#[cfg(test)]
pub const SHAKE256_RATE: usize = 136;

/// Domain separation byte for FIPS 202 SHA-3 (`01 || 10*1`).
const SHA3_DOMAIN: u8 = 0x06;
/// Domain separation byte for FIPS 202 SHAKE (`1111 || 10*1`).
const SHAKE_DOMAIN: u8 = 0x1F;

/// Standard FIPS 202 64-bit Keccak-f[1600] round constants.
const RC64: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808A,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808B,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008A,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000A,
    0x0000_0000_8000_808B,
    0x8000_0000_0000_008B,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800A,
    0x8000_0000_8000_000A,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// Standard 1600-bit Keccak sponge state (`200 B`, zeroized on [`Drop`]).
#[derive(Clone)]
pub struct KeccakState {
    lanes: [u64; 25],
}

impl Default for KeccakState {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl Zeroize for KeccakState {
    #[inline]
    fn zeroize(&mut self) {
        self.lanes.zeroize();
    }
}

impl Drop for KeccakState {
    #[inline]
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl KeccakState {
    /// Create an all-zero 1600-bit Keccak state.
    #[inline(always)]
    pub const fn new() -> Self {
        Self { lanes: [0u64; 25] }
    }

    /// XOR a single 64-bit lane given as two little-endian `u32` words into lane `lane_idx` (`0..25`).
    #[inline(always)]
    fn xor_lane_u32_pair(&mut self, lane_idx: usize, lo: u32, hi: u32) {
        self.lanes[lane_idx] ^= (lo as u64) | ((hi as u64) << 32);
    }

    /// XOR a single byte at byte offset `pos` (`0..200`) into the state.
    #[inline(always)]
    fn xor_byte(&mut self, pos: usize, byte: u8) {
        let lane = pos >> 3;
        let shift = (pos & 7) << 3;
        self.lanes[lane] ^= (byte as u64) << shift;
    }

    /// XOR an aligned slice of full 8-byte blocks into lanes `0..(data.len()/8)`.
    #[inline]
    fn xor_full_lanes(&mut self, data: &[u8]) {
        for (lane, chunk) in self.lanes.iter_mut().zip(data.chunks_exact(8)) {
            let lo = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let hi = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
            *lane ^= (lo as u64) | ((hi as u64) << 32);
        }
    }

    /// XOR arbitrary bytes starting at `*pos` using direct word-level (`u32::from_le_bytes`) loads
    /// whenever aligned, falling back to `xor_byte` only for unaligned edges (`< 4 B`).
    #[inline]
    fn xor_at_pos(&mut self, pos: &mut usize, mut data: &[u8]) {
        while !data.is_empty() && (*pos & 3) != 0 {
            self.xor_byte(*pos, data[0]);
            *pos += 1;
            data = &data[1..];
        }
        if data.len() >= 4 && (*pos & 7) == 4 {
            let hi = u32::from_le_bytes([data[0], data[1], data[2], data[3]]);
            self.lanes[*pos >> 3] ^= (hi as u64) << 32;
            *pos += 4;
            data = &data[4..];
        }
        let chunks = data.chunks_exact(8);
        let rem = chunks.remainder();
        for c in chunks {
            let lo = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
            let hi = u32::from_le_bytes([c[4], c[5], c[6], c[7]]);
            self.lanes[*pos >> 3] ^= (lo as u64) | ((hi as u64) << 32);
            *pos += 8;
        }
        let mut tail = rem;
        if tail.len() >= 4 {
            let lo = u32::from_le_bytes([tail[0], tail[1], tail[2], tail[3]]);
            self.lanes[*pos >> 3] ^= lo as u64;
            *pos += 4;
            tail = &tail[4..];
        }
        for &b in tail {
            self.xor_byte(*pos, b);
            *pos += 1;
        }
    }

    /// Read little-endian `u32` word `word_idx` (`0..50`) directly from the state.
    #[inline(always)]
    fn read_word(&self, word_idx: usize) -> u32 {
        let v = self.lanes[word_idx >> 1];
        if (word_idx & 1) == 0 {
            v as u32
        } else {
            (v >> 32) as u32
        }
    }

    /// Extract a full `SHAKE128` 168-byte (`42` little-endian `u32` words) rate block directly into `out`.
    #[cfg(test)]
    #[inline]
    pub(crate) fn extract_shake128_block_words(&self, out: &mut [u32; SHAKE128_RATE_WORDS]) {
        let mut lane = 0usize;
        while lane < 21 {
            let v = self.lanes[lane];
            out[lane * 2] = v as u32;
            out[lane * 2 + 1] = (v >> 32) as u32;
            lane += 1;
        }
    }

    /// Execute the 24-round Keccak-f[1600] permutation in-place.
    #[inline(always)]
    pub fn permute(&mut self) {
        keccak_f1600(&mut self.lanes);
    }

    /// Absorb `data` into the sponge at `rate` bytes/block (`pos` tracks current offset in `[0, rate)`).
    fn absorb_into(&mut self, rate: usize, pos: &mut usize, mut data: &[u8]) {
        // Complete partial block if any.
        if *pos != 0 {
            let take = (rate - *pos).min(data.len());
            self.xor_at_pos(pos, &data[..take]);
            data = &data[take..];
            if *pos == rate {
                self.permute();
                *pos = 0;
            }
        }

        // Full-rate blocks using fast lane-aligned XOR.
        while data.len() >= rate {
            self.xor_full_lanes(&data[..rate]);
            self.permute();
            data = &data[rate..];
        }

        // Trailing partial bytes (word-aligned fast path).
        if !data.is_empty() {
            self.xor_at_pos(pos, data);
        }
    }

    /// Apply domain separation + multi-rate pad10*1 and permute once.
    #[inline]
    fn finalize_absorb(&mut self, rate: usize, pos: usize, domain: u8) {
        self.xor_byte(pos, domain);
        self.xor_byte(rate - 1, 0x80);
        self.permute();
    }

    /// Extract `out.len()` bytes (`<= 200`) starting at byte offset `start` of the current state.
    fn extract_bytes_at(&self, start: usize, mut out: &mut [u8]) {
        let mut pos = start;
        while !out.is_empty() && (pos & 3) != 0 {
            let w = self.read_word(pos >> 2);
            out[0] = (w >> ((pos & 3) << 3)) as u8;
            pos += 1;
            out = &mut out[1..];
        }
        while out.len() >= 4 {
            let b = self.read_word(pos >> 2).to_le_bytes();
            out[0] = b[0];
            out[1] = b[1];
            out[2] = b[2];
            out[3] = b[3];
            pos += 4;
            out = &mut out[4..];
        }
        while !out.is_empty() {
            let w = self.read_word(pos >> 2);
            out[0] = (w >> ((pos & 3) << 3)) as u8;
            pos += 1;
            out = &mut out[1..];
        }
    }

    /// Extract `out.len()` bytes (`<= 200`) starting at byte 0 of the current state.
    #[inline]
    fn extract_bytes_from_zero(&self, out: &mut [u8]) {
        self.extract_bytes_at(0, out);
    }
}

/// Core 24-round, 1-round-unrolled, lane-complemented, constant-time Keccak-f[1600] permutation.
///
/// Kept in XIP RRAM (not `.sram_hot`) because `BAOWEB-2K1P` executes 100% of Keccak on BIO
/// Cores `0 & 1` (reclaiming `-2.96 KiB` of `.sram_hot`!).
///
/// Lane-complementing invariant: lanes `{1, 2, 8, 12, 17, 20}` are stored bitwise-inverted inside
/// the 24-round loop, reducing Chi NOTs from 25 -> 8 per round while fusing Theta's column-parity
/// accumulation into each round's row outputs and keeping compile-time constant `RHO` rotations &
/// `PI` lane moves with ZERO table loads and ZERO bit-interleave conversion!
#[inline(never)]
pub fn keccak_f1600(a: &mut [u64; 25]) {
    // Enter lane-complemented representation for S = {1, 2, 8, 12, 17, 20}.
    a[1] = !a[1];
    a[2] = !a[2];
    a[8] = !a[8];
    a[12] = !a[12];
    a[17] = !a[17];
    a[20] = !a[20];

    let mut b = [0u64; 25];
    let mut src: &mut [u64; 25] = a;
    let mut dst: &mut [u64; 25] = &mut b;

    // Initial column parities (updated incrementally during each round's row outputs).
    let mut c0 = src[0] ^ src[5] ^ src[10] ^ src[15] ^ src[20];
    let mut c1 = src[1] ^ src[6] ^ src[11] ^ src[16] ^ src[21];
    let mut c2 = src[2] ^ src[7] ^ src[12] ^ src[17] ^ src[22];
    let mut c3 = src[3] ^ src[8] ^ src[13] ^ src[18] ^ src[23];
    let mut c4 = src[4] ^ src[9] ^ src[14] ^ src[19] ^ src[24];

    for &rc in &RC64 {
        // Theta D[x] (with S = {1, 2, 8, 12, 17, 20}: d0 = ~D0, d1 = D1, d2 = D2, d3 = ~D3, d4 = D4)
        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);

        // Row 0: B pattern (C, U, C, C, U) -> desired A' pattern (U, C, C, U, U)
        {
            let b0 = src[0] ^ d0;
            let b1 = (src[6] ^ d1).rotate_left(44);
            let b2 = (src[12] ^ d2).rotate_left(43);
            let b3 = (src[18] ^ d3).rotate_left(21);
            let b4 = (src[24] ^ d4).rotate_left(14);
            let o0 = (b0 ^ (b1 | b2)) ^ rc;
            let o1 = b1 ^ (!b2 | b3);
            let o2 = b2 ^ (b3 & b4);
            let o3 = b3 ^ (b4 | b0);
            let o4 = b4 ^ (b0 & b1);
            dst[0] = o0;
            dst[1] = o1;
            dst[2] = o2;
            dst[3] = o3;
            dst[4] = o4;
            c0 = o0;
            c1 = o1;
            c2 = o2;
            c3 = o3;
            c4 = o4;
        }

        // Row 1: B pattern (C, U, C, U, U) -> desired A' pattern (U, U, U, C, U)
        {
            let b0 = (src[3] ^ d3).rotate_left(28);
            let b1 = (src[9] ^ d4).rotate_left(20);
            let b2 = (src[10] ^ d0).rotate_left(3);
            let b3 = (src[16] ^ d1).rotate_left(45);
            let b4 = (src[22] ^ d2).rotate_left(61);
            let o0 = b0 ^ (b1 | b2);
            let o1 = b1 ^ (b2 & b3);
            let o2 = b2 ^ (b3 | !b4);
            let o3 = b3 ^ (b4 | b0);
            let o4 = b4 ^ (b0 & b1);
            dst[5] = o0;
            dst[6] = o1;
            dst[7] = o2;
            dst[8] = o3;
            dst[9] = o4;
            c0 ^= o0;
            c1 ^= o1;
            c2 ^= o2;
            c3 ^= o3;
            c4 ^= o4;
        }

        // Row 2: B pattern (C, U, C, U, U) -> desired A' pattern (U, U, C, U, U)
        {
            let b0 = (src[1] ^ d1).rotate_left(1);
            let b1 = (src[7] ^ d2).rotate_left(6);
            let b2 = (src[13] ^ d3).rotate_left(25);
            let b3 = (src[19] ^ d4).rotate_left(8);
            let b4 = (src[20] ^ d0).rotate_left(18);
            let o0 = b0 ^ (b1 | b2);
            let o1 = b1 ^ (b2 & b3);
            let o2 = b2 ^ (!b3 & b4);
            let o3 = b3 ^ !(b4 | b0);
            let o4 = b4 ^ (b0 & b1);
            dst[10] = o0;
            dst[11] = o1;
            dst[12] = o2;
            dst[13] = o3;
            dst[14] = o4;
            c0 ^= o0;
            c1 ^= o1;
            c2 ^= o2;
            c3 ^= o3;
            c4 ^= o4;
        }

        // Row 3: B pattern (U, C, U, C, C) -> desired A' pattern (U, U, C, U, U)
        {
            let b0 = (src[4] ^ d4).rotate_left(27);
            let b1 = (src[5] ^ d0).rotate_left(36);
            let b2 = (src[11] ^ d1).rotate_left(10);
            let b3 = (src[17] ^ d2).rotate_left(15);
            let b4 = (src[23] ^ d3).rotate_left(56);
            let o0 = b0 ^ (b1 & b2);
            let o1 = b1 ^ (b2 | b3);
            let o2 = b2 ^ (!b3 | b4);
            let o3 = b3 ^ !(b4 & b0);
            let o4 = b4 ^ (b0 | b1);
            dst[15] = o0;
            dst[16] = o1;
            dst[17] = o2;
            dst[18] = o3;
            dst[19] = o4;
            c0 ^= o0;
            c1 ^= o1;
            c2 ^= o2;
            c3 ^= o3;
            c4 ^= o4;
        }

        // Row 4: B pattern (C, U, U, C, U) -> desired A' pattern (C, U, U, U, U)
        {
            let b0 = (src[2] ^ d2).rotate_left(62);
            let b1 = (src[8] ^ d3).rotate_left(55);
            let b2 = (src[14] ^ d4).rotate_left(39);
            let b3 = (src[15] ^ d0).rotate_left(41);
            let b4 = (src[21] ^ d1).rotate_left(2);
            let o0 = b0 ^ (!b1 & b2);
            let o1 = b1 ^ !(b2 | b3);
            let o2 = b2 ^ (b3 & b4);
            let o3 = b3 ^ (b4 | b0);
            let o4 = b4 ^ (b0 & b1);
            dst[20] = o0;
            dst[21] = o1;
            dst[22] = o2;
            dst[23] = o3;
            dst[24] = o4;
            c0 ^= o0;
            c1 ^= o1;
            c2 ^= o2;
            c3 ^= o3;
            c4 ^= o4;
        }

        core::mem::swap(&mut src, &mut dst);
    }

    // After 24 (even) swaps, `src` is `a` and `dst` is `b`.
    b.zeroize();

    // Restore complemented lanes S = {1, 2, 8, 12, 17, 20}.
    a[1] = !a[1];
    a[2] = !a[2];
    a[8] = !a[8];
    a[12] = !a[12];
    a[17] = !a[17];
    a[20] = !a[20];
}

/// FIPS 202 `SHA3-256(data)` (`H(ek)` in FIPS 203 ML-KEM).
pub fn sha3_256(data: &[u8]) -> [u8; 32] {
    let mut st = KeccakState::new();
    let mut pos = 0usize;
    st.absorb_into(SHA3_256_RATE, &mut pos, data);
    st.finalize_absorb(SHA3_256_RATE, pos, SHA3_DOMAIN);
    let mut out = [0u8; 32];
    st.extract_bytes_from_zero(&mut out);
    out
}

/// FIPS 202 `SHA3-512(data)`.
#[cfg(test)]
pub fn sha3_512(data: &[u8]) -> [u8; 64] {
    let mut st = KeccakState::new();
    let mut pos = 0usize;
    st.absorb_into(SHA3_512_RATE, &mut pos, data);
    st.finalize_absorb(SHA3_512_RATE, pos, SHA3_DOMAIN);
    let mut out = [0u8; 64];
    st.extract_bytes_from_zero(&mut out);
    out
}

/// Zero-copy `SHA3-512(a || b)` writing directly into `out` (`G(m || H(ek))` in FIPS 203
/// ML-KEM-768 Encaps), avoiding unzeroized by-value `[u8; 64]` stack return copies (`MLKEM-17-M01`).
pub fn sha3_512_pair_into(a: &[u8], b: &[u8], out: &mut [u8; 64]) {
    let mut st = KeccakState::new();
    let mut pos = 0usize;
    st.absorb_into(SHA3_512_RATE, &mut pos, a);
    st.absorb_into(SHA3_512_RATE, &mut pos, b);
    st.finalize_absorb(SHA3_512_RATE, pos, SHA3_DOMAIN);
    st.extract_bytes_from_zero(out);
}

/// Test-only by-value `SHA3-512(a || b)` convenience helper (`MLKEM-20-L02`: gated to `#[cfg(test)]`
/// so production callers always use zero-copy [`sha3_512_pair_into`] into a `Drop`-zeroized buffer).
#[cfg(test)]
pub fn sha3_512_pair(a: &[u8], b: &[u8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    sha3_512_pair_into(a, b, &mut out);
    out
}

/// Streaming FIPS 202 `SHAKE128` XOF (used for `SampleNTT(rho || b0 || b1)` and `CMD_SAMPLENTT_MAC`).
///
/// Reads directly from the standard little-endian [`KeccakState`] (`204 B` total, saving 168 B of
/// stack and eliminating redundant block copies on every refill!).
pub struct Shake128 {
    state: KeccakState,
    /// Current byte cursor within the squeezed 168-byte rate block (`0..=168`).
    /// When `offset == SHAKE128_RATE`, the next squeeze permutes first.
    offset: usize,
}

impl Zeroize for Shake128 {
    #[inline]
    fn zeroize(&mut self) {
        self.state.zeroize();
        self.offset = 0;
    }
}

impl Drop for Shake128 {
    #[inline]
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Default for Shake128 {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl Shake128 {
    /// Construct a zeroed, uninitialized `Shake128` for in-place initialization via
    /// [`Self::init_mlkem`] without an `sret` return temporary (`MLKEM-20-L03`).
    #[inline(always)]
    pub const fn empty() -> Self {
        Self {
            state: KeccakState::new(),
            offset: 0,
        }
    }

    /// Construct a `SHAKE128` XOF over arbitrary input bytes.
    #[cfg(test)]
    pub fn new(input: &[u8]) -> Self {
        let mut state = KeccakState::new();
        let mut pos = 0usize;
        state.absorb_into(SHAKE128_RATE, &mut pos, input);
        state.finalize_absorb(SHAKE128_RATE, pos, SHAKE_DOMAIN);
        Self { state, offset: 0 }
    }

    /// In-place ML-KEM `XOF(rho || b0 || b1)` initializer (34-byte single-block absorb),
    /// eliminating any `sret` stack temporary (`MLKEM-20-L03`).
    ///
    /// Note FIPS 203 indexing:
    /// - `A_hat[i][j] = SampleNTT(rho, j, i)`
    /// - `(A_hat^T)[i][j] = SampleNTT(rho, i, j)`
    pub fn init_mlkem(&mut self, rho: &[u8; 32], b0: u8, b1: u8) {
        self.state.zeroize();
        self.offset = 0;
        self.state.xor_full_lanes(rho);
        // Bytes 32, 33 = b0, b1; byte 34 = SHAKE_DOMAIN (0x1F) all in lane 4!
        let lane4_lo = (b0 as u32) | ((b1 as u32) << 8) | ((SHAKE_DOMAIN as u32) << 16);
        self.state.xor_lane_u32_pair(4, lane4_lo, 0);
        // Pad terminator 0x80 at byte 167 (lane 20, byte 7 = hi bit 31).
        self.state.xor_lane_u32_pair(20, 0, 0x8000_0000);
        self.state.permute();
    }

    /// Fast ML-KEM `XOF(rho || b0 || b1)` constructor (34-byte single-block absorb).
    ///
    /// Prefer [`Self::empty`] + [`Self::init_mlkem`] on stack-constrained RV32 paths (`MLKEM-20-L03`).
    #[cfg(test)]
    pub fn new_mlkem(rho: &[u8; 32], b0: u8, b1: u8) -> Self {
        let mut xof = Self::empty();
        xof.init_mlkem(rho, b0, b1);
        xof
    }

    #[inline]
    fn refill(&mut self) {
        self.state.permute();
        self.offset = 0;
    }

    /// Squeeze the next full `168`-byte (`42`-word) block directly into `out`.
    ///
    /// Fast-paths block-aligned offsets (`offset == 0` or `offset >= SHAKE128_RATE`) and safely
    /// falls back to [`Self::squeeze_words`] if called mid-block (`MLKEM-17-L01`).
    #[cfg(test)]
    pub fn squeeze_block_words(&mut self, out: &mut [u32; SHAKE128_RATE_WORDS]) {
        if self.offset != 0 && self.offset < SHAKE128_RATE {
            self.squeeze_words(out);
            return;
        }
        if self.offset >= SHAKE128_RATE {
            self.refill();
        }
        self.state.extract_shake128_block_words(out);
        self.offset = SHAKE128_RATE;
    }

    /// Streaming word squeeze for `CMD_SAMPLENTT_MAC` (little-endian `u32` words).
    #[cfg(test)]
    pub fn squeeze_words(&mut self, out: &mut [u32]) {
        // Align to 4-byte boundary if bytes were previously squeezed; in normal use offset % 4 == 0.
        if (self.offset & 3) != 0 {
            let mut byte_buf = [0u8; 4];
            for slot in out.iter_mut() {
                self.squeeze_bytes(&mut byte_buf);
                *slot = u32::from_le_bytes(byte_buf);
            }
            byte_buf.zeroize();
            return;
        }

        let mut dst = 0usize;
        while dst < out.len() {
            if self.offset >= SHAKE128_RATE {
                self.refill();
            }
            let word_off = self.offset >> 2;
            let avail = SHAKE128_RATE_WORDS - word_off;
            let take = avail.min(out.len() - dst);
            let mut i = 0usize;
            while i < take {
                out[dst + i] = self.state.read_word(word_off + i);
                i += 1;
            }
            dst += take;
            self.offset += take << 2;
        }
    }

    /// Streaming byte squeeze (for FIPS 202 KATs and `sw_encaps`).
    pub fn squeeze_bytes(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.offset >= SHAKE128_RATE {
                self.refill();
            }
            let avail = SHAKE128_RATE - self.offset;
            let take = avail.min(out.len());
            self.state.extract_bytes_at(self.offset, &mut out[..take]);
            self.offset += take;
            out = &mut out[take..];
        }
    }
}

/// Streaming FIPS 202 `SHAKE256` XOF.
#[cfg(test)]
pub struct Shake256 {
    state: KeccakState,
    offset: usize,
}

#[cfg(test)]
impl Zeroize for Shake256 {
    #[inline]
    fn zeroize(&mut self) {
        self.state.zeroize();
        self.offset = 0;
    }
}

#[cfg(test)]
impl Drop for Shake256 {
    #[inline]
    fn drop(&mut self) {
        self.zeroize();
    }
}

#[cfg(test)]
impl Shake256 {
    /// Construct a `SHAKE256` XOF over arbitrary input bytes.
    pub fn new(input: &[u8]) -> Self {
        let mut state = KeccakState::new();
        let mut pos = 0usize;
        state.absorb_into(SHAKE256_RATE, &mut pos, input);
        state.finalize_absorb(SHAKE256_RATE, pos, SHAKE_DOMAIN);
        Self { state, offset: 0 }
    }

    /// Squeeze arbitrary number of bytes.
    pub fn squeeze_bytes(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.offset >= SHAKE256_RATE {
                self.state.permute();
                self.offset = 0;
            }
            let take = (SHAKE256_RATE - self.offset).min(out.len());
            self.state.extract_bytes_at(self.offset, &mut out[..take]);
            self.offset += take;
            out = &mut out[take..];
        }
    }
}

/// FIPS 203 `PRF_2(seed, nonce) = SHAKE256(seed || nonce, 128)` for `eta1 = eta2 = 2` (ML-KEM-768).
///
/// Single Keccak-f[1600] permutation (`33 B` input < `136 B` rate, `128 B` output < `136 B` rate).
pub fn shake256_prf(seed: &[u8; 32], nonce: u8, out: &mut [u8; 128]) {
    let mut state = KeccakState::new();
    state.xor_full_lanes(seed);
    // Byte 32 = nonce, byte 33 = SHAKE_DOMAIN (0x1F) in lane 4 lo.
    let lane4_lo = (nonce as u32) | ((SHAKE_DOMAIN as u32) << 8);
    state.xor_lane_u32_pair(4, lane4_lo, 0);
    // Pad terminator 0x80 at byte 135 (lane 16, byte 7 = hi bit 31).
    state.xor_lane_u32_pair(16, 0, 0x8000_0000);
    state.permute();
    state.extract_bytes_from_zero(out);
}

/// FIPS 203 `PRF_2(seed, nonce)` returning `32` little-endian `u32` words directly for BIO FIFO streaming.
#[cfg(test)]
pub fn shake256_prf_words(seed: &[u8; 32], nonce: u8, out: &mut [u32; 32]) {
    let mut state = KeccakState::new();
    state.xor_full_lanes(seed);
    let lane4_lo = (nonce as u32) | ((SHAKE_DOMAIN as u32) << 8);
    state.xor_lane_u32_pair(4, lane4_lo, 0);
    state.xor_lane_u32_pair(16, 0, 0x8000_0000);
    state.permute();
    let mut lane = 0usize;
    while lane < 16 {
        let v = state.lanes[lane];
        out[lane * 2] = v as u32;
        out[lane * 2 + 1] = (v >> 32) as u32;
        lane += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex_to_bytes<const N: usize>(s: &str) -> [u8; N] {
        assert_eq!(s.len(), N * 2);
        let mut out = [0u8; N];
        let b = s.as_bytes();
        for i in 0..N {
            let hi = (b[2 * i] as char).to_digit(16).unwrap() as u8;
            let lo = (b[2 * i + 1] as char).to_digit(16).unwrap() as u8;
            out[i] = (hi << 4) | lo;
        }
        out
    }

    #[test]
    fn nist_fips202_sha3_256_vectors() {
        // Empty string
        assert_eq!(
            sha3_256(b""),
            hex_to_bytes::<32>(
                "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
            )
        );
        // "abc"
        assert_eq!(
            sha3_256(b"abc"),
            hex_to_bytes::<32>(
                "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
            )
        );
        // Multi-block: 200 bytes of 0xA3 (NIST FIPS 202 standard vector)
        let msg200 = [0xA3u8; 200];
        assert_eq!(
            sha3_256(&msg200),
            hex_to_bytes::<32>(
                "79f38adec5c20307a98ef76e8324afbfd46cfd81b22e3973c65fa1bd9de31787"
            )
        );
        // Exact rate boundary (136 bytes) and rate-1 boundary (135 bytes, domain|0x80 in same byte)
        let msg136 = [0x42u8; 136];
        assert_eq!(
            sha3_256(&msg136),
            hex_to_bytes::<32>(
                "8df3ccb0056a17ca5002a8b54e23ea11c17231b16a9641cd05ebeb1f2f52ad62"
            )
        );
        let msg135 = [0x42u8; 135];
        assert_eq!(
            sha3_256(&msg135),
            hex_to_bytes::<32>(
                "bf74b197d7905c23664c1ad645cea270c7ce1fddce5d69dd79aa8b0a5705ca21"
            )
        );
    }

    #[test]
    fn nist_fips202_sha3_512_vectors() {
        // Empty string
        assert_eq!(
            sha3_512(b""),
            hex_to_bytes::<64>(
                "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6\
                 15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
            )
        );
        // "abc"
        assert_eq!(
            sha3_512(b"abc"),
            hex_to_bytes::<64>(
                "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e\
                 10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
            )
        );
        // Pair API matches concatenated input across block boundary (72 B) and unaligned split lengths
        for split in [0usize, 1, 3, 4, 5, 7, 8, 31, 32, 33, 64] {
            let mut full = [0u8; 100];
            for (i, b) in full.iter_mut().enumerate() {
                *b = (i as u8).wrapping_mul(37).wrapping_add(11);
            }
            let (a, b) = full.split_at(split);
            assert_eq!(sha3_512_pair(a, b), sha3_512(&full), "split={split}");
            let mut pair_out = [0u8; 64];
            sha3_512_pair_into(a, b, &mut pair_out);
            assert_eq!(pair_out, sha3_512(&full), "split={split}");
        }
    }

    #[test]
    fn nist_fips202_shake128_and_shake256_vectors() {
        // SHAKE128("") first 32 bytes
        let mut x128 = Shake128::new(b"");
        let mut out32 = [0u8; 32];
        x128.squeeze_bytes(&mut out32);
        assert_eq!(
            out32,
            hex_to_bytes::<32>(
                "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
            )
        );

        // SHAKE128("abc") first 32 bytes
        let mut x128_abc = Shake128::new(b"abc");
        x128_abc.squeeze_bytes(&mut out32);
        assert_eq!(
            out32,
            hex_to_bytes::<32>(
                "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"
            )
        );

        // SHAKE128 streaming squeeze_words matches multi-block squeeze_bytes (504 B = 3 blocks = 126 words)
        let rho = [0x5Au8; 32];
        let mut seed34 = [0u8; 34];
        seed34[..32].copy_from_slice(&rho);
        seed34[32] = 2;
        seed34[33] = 1;
        let mut by_bytes = [0u8; 504];
        Shake128::new(&seed34).squeeze_bytes(&mut by_bytes);

        let mut by_words = [0u32; 126];
        let mut fast_xof = Shake128::new_mlkem(&rho, 2, 1);
        fast_xof.squeeze_words(&mut by_words[..42]);
        fast_xof.squeeze_words(&mut by_words[42..100]);
        fast_xof.squeeze_words(&mut by_words[100..126]);
        for (i, &w) in by_words.iter().enumerate() {
            assert_eq!(w.to_le_bytes(), by_bytes[i * 4..i * 4 + 4]);
        }

        // SHAKE256("") first 32 bytes
        let mut x256 = Shake256::new(b"");
        x256.squeeze_bytes(&mut out32);
        assert_eq!(
            out32,
            hex_to_bytes::<32>(
                "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
            )
        );

        // SHAKE256("abc") first 32 bytes
        let mut x256_abc = Shake256::new(b"abc");
        x256_abc.squeeze_bytes(&mut out32);
        assert_eq!(
            out32,
            hex_to_bytes::<32>(
                "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
            )
        );

        // shake256_prf & shake256_prf_words match general Shake256(seed || nonce)
        let mut seed33 = [0u8; 33];
        seed33[..32].copy_from_slice(&rho);
        seed33[32] = 5;
        let mut expected_prf = [0u8; 128];
        Shake256::new(&seed33).squeeze_bytes(&mut expected_prf);

        let mut got_prf = [0u8; 128];
        shake256_prf(&rho, 5, &mut got_prf);
        assert_eq!(got_prf, expected_prf);

        let mut got_words = [0u32; 32];
        shake256_prf_words(&rho, 5, &mut got_words);
        for (i, &w) in got_words.iter().enumerate() {
            assert_eq!(w.to_le_bytes(), expected_prf[i * 4..i * 4 + 4]);
        }

        // MLKEM-17-L01: squeeze_block_words safely handles mid-block offsets (both word-aligned & unaligned)
        let mut ref_bytes = [0u8; 173];
        Shake128::new(b"misaligned").squeeze_bytes(&mut ref_bytes);

        let mut xof_unaligned = Shake128::new(b"misaligned");
        let mut prefix5 = [0u8; 5];
        xof_unaligned.squeeze_bytes(&mut prefix5);
        assert_eq!(prefix5, ref_bytes[..5]);
        let mut blk = [0u32; SHAKE128_RATE_WORDS];
        xof_unaligned.squeeze_block_words(&mut blk);
        for (i, &w) in blk.iter().enumerate() {
            assert_eq!(w.to_le_bytes(), ref_bytes[5 + i * 4..5 + i * 4 + 4]);
        }
    }
}
