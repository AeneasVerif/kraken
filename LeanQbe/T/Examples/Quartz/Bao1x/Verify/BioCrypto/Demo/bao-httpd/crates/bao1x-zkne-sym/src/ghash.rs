//! Pluggable GHASH (`GF(2^128)`) engine for AES-128-GCM (NIST SP 800-38D).
//!
//! Because Baochip-1x's VexRiscv core does NOT implement `Zbkc` (`clmul`/`clmulh`)
//! and the SCE has no hardware GHASH engine, this module provides:
//!
//! 1. [`GhashBackend`]: A clean trait decoupling AES-128-GCM from the GHASH
//!    implementation so backends swap transparently at zero abstraction cost.
//! 2. [`CtBmulGhash`]: The default Day-1 backend using BearSSL's strict
//!    constant-time `bmul32` + 2-level Karatsuba (`9 × bmul32` per 16 B block),
//!    with **zero secret table lookups** and **zero D-cache side channels**.
//! 3. [`BioGhashBackend`]: A plug-in hook for Baochip-1x BIO-BDMA Shoup GHASH
//!    (`ghash_shoup22_1core` on Core 3 or 4-core `H^4` on IFRAM0 DMA buffers),
//!    matching the exact FIFO word layout `[num_blocks, H0..H3]` of
//!    `exploratory/sym-opt/ghash_shoup22_1core.S`, with automatic fallback to
//!    [`CtBmulGhash`] for tiny records or when BIO is unavailable.

use zeroize::Zeroize;

/// Pluggable `GF(2^128)` GHASH backend trait for AES-128-GCM.
pub trait GhashBackend {
    /// Precomputed per-key GHASH state derived from `H = AES_K(0^128)`.
    type KeyState;

    /// Initialize per-key GHASH state from 16-byte big-endian hash subkey `H`.
    fn init_key(&self, h: &[u8; 16]) -> Self::KeyState;

    /// Compile-time zeroed placeholder `KeyState` for `const fn` cache slots (`Helium #119 MED-1`).
    const ZEROED_KEY: Self::KeyState;

    /// Update `dst` strictly in place from 16-byte big-endian hash subkey `H`, avoiding
    /// unzeroized `sret` stack temporaries on RV32 (`Helium #119 MED-1`).
    #[inline]
    fn rekey_in_place(&self, h: &[u8; 16], dst: &mut Self::KeyState) {
        *dst = self.init_key(h);
    }

    /// Volatile-zeroize `dst` in place (`Helium #119 MED-1`).
    fn zeroize_key(dst: &mut Self::KeyState)
    where
        Self: Sized;

    /// Optional hook to scrub any hardware-cached GHASH key (`Helium #119 INFO-1`).
    #[inline]
    fn clear_cached_key(&self) {}

    /// Multiply-accumulate zero or more complete 16-byte blocks into big-endian `y`.
    ///
    /// Only `blocks.len() & !15` bytes are processed (any trailing `< 16` bytes are ignored).
    fn update_blocks(&self, key: &Self::KeyState, y: &mut [u8; 16], blocks: &[u8]);

    /// Update `y` with arbitrary-length `data`, zero-padding any final partial 16-byte block.
    fn update_padded(&self, key: &Self::KeyState, y: &mut [u8; 16], data: &[u8]) {
        let full_len = data.len() & !15;
        if full_len > 0 {
            self.update_blocks(key, y, &data[..full_len]);
        }
        let rem = data.len() - full_len;
        if rem > 0 {
            let mut tail = [0u8; 16];
            tail[..rem].copy_from_slice(&data[full_len..]);
            self.update_blocks(key, y, &tail);
        }
    }

    /// Compute full NIST SP 800-38D GHASH over `aad`, `ciphertext`, and the 128-bit
    /// length block `be64(aad.len() * 8) || be64(ciphertext.len() * 8)`.
    fn ghash_aad_and_ct(&self, key: &Self::KeyState, aad: &[u8], ciphertext: &[u8]) -> [u8; 16] {
        let mut y = [0u8; 16];
        self.update_padded(key, &mut y, aad);
        self.update_padded(key, &mut y, ciphertext);
        let len_block = ghash_length_block(aad.len(), ciphertext.len());
        self.update_blocks(key, &mut y, &len_block);
        y
    }

    /// Optional pipelined AES-128-CTR + GHASH fast path (`OPT-4C`): encrypts `buf` in place
    /// starting at counter `2` while concurrently streaming completed ciphertext stripes to an
    /// asynchronous GHASH co-processor (e.g. BIO Core 3). Returns `Some(ghash_s)` on success,
    /// or `None` to run the standard sequential `ctr_xor_in_place` + `ghash_aad_and_ct` path.
    #[inline]
    fn encrypt_gcm_pipelined(
        &self,
        _aes: &crate::aes128::Aes128Key,
        _key: &Self::KeyState,
        _nonce: &[u8; 12],
        _aad: &[u8],
        _buf: &mut [u8],
    ) -> Option<[u8; 16]> {
        None
    }

    /// Optional fused 1-pass TLS 1.3 record encrypt + pipelined GHASH fast path (`OPT-5I`):
    /// streams `plaintext` + trailing 1-byte `inner_type` directly into `dst_ct`
    /// (`dst_ct.len() == plaintext.len() + 1`) starting at counter `2` while concurrently
    /// streaming completed ciphertext blocks straight from registers to an asynchronous GHASH
    /// co-processor (e.g. BIO Core 3). Returns `Some(ghash_s)` on success, or `None` to fall
    /// back cleanly to zero-copy `ctr_xor_stream` + `ghash_aad_and_ct` (never mutating `plaintext`).
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn encrypt_gcm_pipelined_tls_record(
        &self,
        _aes: &crate::aes128::Aes128Key,
        _key: &Self::KeyState,
        _nonce: &[u8; 12],
        _aad: &[u8],
        _plaintext: &[u8],
        _inner_type: u8,
        _dst_ct: &mut [u8],
    ) -> Option<[u8; 16]> {
        None
    }

    /// Execute `f` with a stack-scoped idle callback invoked while waiting on asynchronous
    /// GHASH hardware (e.g. BIO Core 3). Defaults to running `f()` directly.
    #[inline]
    fn with_idle_poll<R>(&self, _on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R
    where
        Self: Sized,
    {
        f()
    }
}

/// Build the NIST SP 800-38D 16-byte GHASH length block:
/// `be64(aad_len_bytes * 8) || be64(ct_len_bytes * 8)`.
///
/// Precondition: `aad_len_bytes < 2^61` and `ct_len_bytes < 2^61` (enforced by
/// `check_gcm_lengths` in `gcm.rs`).
#[inline]
pub fn ghash_length_block(aad_len_bytes: usize, ct_len_bytes: usize) -> [u8; 16] {
    let aad_bits = (aad_len_bytes as u64).wrapping_mul(8);
    let ct_bits = (ct_len_bytes as u64).wrapping_mul(8);
    let mut blk = [0u8; 16];
    blk[0..8].copy_from_slice(&aad_bits.to_be_bytes());
    blk[8..16].copy_from_slice(&ct_bits.to_be_bytes());
    blk
}

// ============================================================================
// Default Day-1 Backend: Constant-Time BearSSL `bmul32` + Karatsuba GHASH
// ============================================================================

/// Strict constant-time software GHASH using BearSSL-style `bmul32` + 2-level Karatsuba.
///
/// Zero lookup tables, zero secret-dependent branches, zero D-cache side channels.
#[derive(Debug, Default, Clone, Copy)]
pub struct CtBmulGhash;

/// Precomputed bit-reversed Karatsuba subkey words for [`CtBmulGhash`] (36 bytes).
#[derive(Clone)]
pub struct CtBmulKey {
    h0: u32,
    h1: u32,
    h2: u32,
    h3: u32,
    h01: u32,
    h23: u32,
    h02: u32,
    h13: u32,
    h0123: u32,
}

impl CtBmulKey {
    /// Zeroed placeholder key for in-place initialization (`Helium #119 MED-1`).
    pub const fn zeroed() -> Self {
        Self {
            h0: 0,
            h1: 0,
            h2: 0,
            h3: 0,
            h01: 0,
            h23: 0,
            h02: 0,
            h13: 0,
            h0123: 0,
        }
    }

    /// Recompute bit-reversed polynomial words and Karatsuba sums strictly in place (`Helium #119 MED-1`).
    #[inline]
    pub fn rekey_in_place(&mut self, h: &[u8; 16]) {
        let [h0, h1, h2, h3] = block_to_poly_words(h);
        self.h0 = h0;
        self.h1 = h1;
        self.h2 = h2;
        self.h3 = h3;
        self.h01 = h0 ^ h1;
        self.h23 = h2 ^ h3;
        self.h02 = h0 ^ h2;
        self.h13 = h1 ^ h3;
        self.h0123 = self.h01 ^ self.h23;
    }

    /// Precompute bit-reversed polynomial words and Karatsuba sums from `H`.
    #[inline]
    pub fn new(h: &[u8; 16]) -> Self {
        let mut k = Self::zeroed();
        k.rekey_in_place(h);
        k
    }

    /// Best-effort volatile zeroization of the GHASH subkey.
    pub fn zeroize(&mut self) {
        self.h0.zeroize();
        self.h1.zeroize();
        self.h2.zeroize();
        self.h3.zeroize();
        self.h01.zeroize();
        self.h23.zeroize();
        self.h02.zeroize();
        self.h13.zeroize();
        self.h0123.zeroize();
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    fn mul_poly_in_place(&self, y: &mut [u32; 4]) {
        let [y0, y1, y2, y3] = *y;

        // 2-level Karatsuba 128x128 carry-less multiply (9 calls to bmul32)
        let (lo0, lo1, lo2, lo3) = clmul64(y0, y1, self.h0, self.h1, self.h01);
        let (hi0, hi1, hi2, hi3) = clmul64(y2, y3, self.h2, self.h3, self.h23);
        let (md0, md1, md2, md3) = clmul64(y0 ^ y2, y1 ^ y3, self.h02, self.h13, self.h0123);

        let m0 = md0 ^ lo0 ^ hi0;
        let m1 = md1 ^ lo1 ^ hi1;
        let m2 = md2 ^ lo2 ^ hi2;
        let m3 = md3 ^ lo3 ^ hi3;

        let z0 = lo0;
        let z1 = lo1;
        let z2 = lo2 ^ m0;
        let z3 = lo3 ^ m1;
        let z4 = hi0 ^ m2;
        let z5 = hi1 ^ m3;
        let z6 = hi2;
        let z7 = hi3;

        // Reduce 255-bit polynomial (z0..z7) modulo x^128 + x^7 + x^2 + x + 1.
        // Because deg(z) <= 254, bit 31 of z7 is always 0, and overflow of
        // (z4..z7) * (1 + x + x^2 + x^7) past degree 127 has degree <= 5.
        let ov = (z7 >> 31) ^ (z7 >> 30) ^ (z7 >> 25);
        let r0 =
            z4 ^ (z4 << 1) ^ (z4 << 2) ^ (z4 << 7) ^ ov ^ (ov << 1) ^ (ov << 2) ^ (ov << 7);
        let r1 = z5 ^ (z5 << 1) ^ (z5 << 2) ^ (z5 << 7) ^ (z4 >> 31) ^ (z4 >> 30) ^ (z4 >> 25);
        let r2 = z6 ^ (z6 << 1) ^ (z6 << 2) ^ (z6 << 7) ^ (z5 >> 31) ^ (z5 >> 30) ^ (z5 >> 25);
        let r3 = z7 ^ (z7 << 1) ^ (z7 << 2) ^ (z7 << 7) ^ (z6 >> 31) ^ (z6 >> 30) ^ (z6 >> 25);

        y[0] = z0 ^ r0;
        y[1] = z1 ^ r1;
        y[2] = z2 ^ r2;
        y[3] = z3 ^ r3;
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    fn xor_poly_block_and_mul(&self, acc: &mut [u32; 4], blk: &[u8; 16]) {
        let x = block_to_poly_words(blk);
        acc[0] ^= x[0];
        acc[1] ^= x[1];
        acc[2] ^= x[2];
        acc[3] ^= x[3];
        self.mul_poly_in_place(acc);
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    fn update_poly_padded(&self, y: &mut [u32; 4], data: &[u8]) {
        let mut chunks = data.chunks_exact(16);
        for chunk in &mut chunks {
            if let Ok(blk) = <&[u8; 16]>::try_from(chunk) {
                self.xor_poly_block_and_mul(y, blk);
            }
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut tail = [0u8; 16];
            tail[..rem.len()].copy_from_slice(rem);
            self.xor_poly_block_and_mul(y, &tail);
        }
    }
}

impl Drop for CtBmulKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl GhashBackend for CtBmulGhash {
    type KeyState = CtBmulKey;

    const ZEROED_KEY: Self::KeyState = CtBmulKey::zeroed();

    #[inline]
    fn init_key(&self, h: &[u8; 16]) -> Self::KeyState {
        CtBmulKey::new(h)
    }

    #[inline]
    fn rekey_in_place(&self, h: &[u8; 16], dst: &mut Self::KeyState) {
        dst.rekey_in_place(h);
    }

    #[inline]
    fn zeroize_key(dst: &mut Self::KeyState) {
        dst.zeroize();
    }

    fn update_blocks(&self, key: &Self::KeyState, y: &mut [u8; 16], blocks: &[u8]) {
        let mut acc = block_to_poly_words(y);
        for chunk in blocks.chunks_exact(16) {
            if let Ok(blk) = <&[u8; 16]>::try_from(chunk) {
                key.xor_poly_block_and_mul(&mut acc, blk);
            }
        }
        *y = poly_words_to_block(acc);
        acc.zeroize();
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    fn ghash_aad_and_ct(&self, key: &Self::KeyState, aad: &[u8], ciphertext: &[u8]) -> [u8; 16] {
        let mut acc = [0u32; 4];
        key.update_poly_padded(&mut acc, aad);
        key.update_poly_padded(&mut acc, ciphertext);
        let len_blk = ghash_length_block(aad.len(), ciphertext.len());
        key.xor_poly_block_and_mul(&mut acc, &len_blk);
        let out = poly_words_to_block(acc);
        acc.zeroize();
        out
    }
}

/// BearSSL-style constant-time 32×32 → 64-bit carry-less multiplication (`bmul32`).
///
/// Uses 4-bit masked lanes (`0x1111_1111`..`0x8888_8888`) so the maximum bit-sum
/// in any lane is 8 (fits in 4 bits with zero cross-lane carry). Compiles to
/// 16 RV32IM `mul`/`mulhu` instructions with zero branches and zero table lookups
/// (`1,193 us` per 4 KiB AES-128-GCM on Baochip-1x VexRiscv).
///
/// Kept `#[inline(never)]` in `.sram_hot` so 9-call Karatsuba in [`CtBmulKey::mul_poly_in_place`]
/// stays ~650 B instead of 3,356 B (`Elegance #11 #4`).
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
#[inline(never)]
pub(crate) fn bmul32(x: u32, y: u32) -> u64 {
    let x0 = (x & 0x1111_1111) as u64;
    let x1 = (x & 0x2222_2222) as u64;
    let x2 = (x & 0x4444_4444) as u64;
    let x3 = (x & 0x8888_8888) as u64;

    let y0 = (y & 0x1111_1111) as u64;
    let y1 = (y & 0x2222_2222) as u64;
    let y2 = (y & 0x4444_4444) as u64;
    let y3 = (y & 0x8888_8888) as u64;

    let z0 = ((x0 * y0) ^ (x1 * y3) ^ (x2 * y2) ^ (x3 * y1)) & 0x1111_1111_1111_1111;
    let z1 = ((x0 * y1) ^ (x1 * y0) ^ (x2 * y3) ^ (x3 * y2)) & 0x2222_2222_2222_2222;
    let z2 = ((x0 * y2) ^ (x1 * y1) ^ (x2 * y0) ^ (x3 * y3)) & 0x4444_4444_4444_4444;
    let z3 = ((x0 * y3) ^ (x1 * y2) ^ (x2 * y1) ^ (x3 * y0)) & 0x8888_8888_8888_8888;

    z0 | z1 | z2 | z3
}

/// 64×64 → 128-bit Karatsuba carry-less multiply using 3 calls to [`bmul32`].
#[inline(always)]
fn clmul64(a0: u32, a1: u32, b0: u32, b1: u32, b01: u32) -> (u32, u32, u32, u32) {
    let p0 = bmul32(a0, b0);
    let p1 = bmul32(a1, b1);
    let pm = bmul32(a0 ^ a1, b01) ^ p0 ^ p1;
    (
        p0 as u32,
        ((p0 >> 32) as u32) ^ (pm as u32),
        ((pm >> 32) as u32) ^ (p1 as u32),
        (p1 >> 32) as u32,
    )
}

/// Reverse bits within each of the 4 bytes of a `u32` (3 SWAR stages, no byte-swap).
///
/// Notice that `rev_bits_in_bytes(u32::from_le_bytes(b)) == rev32(u32::from_be_bytes(b))`,
/// mapping NIST SP 800-38D big-endian bit-0 (MSB of byte 0) directly to bit 0 of word 0.
#[inline(always)]
fn rev_bits_in_bytes(mut x: u32) -> u32 {
    x = ((x & 0x5555_5555) << 1) | ((x >> 1) & 0x5555_5555);
    x = ((x & 0x3333_3333) << 2) | ((x >> 2) & 0x3333_3333);
    ((x & 0x0f0f_0f0f) << 4) | ((x >> 4) & 0x0f0f_0f0f)
}

#[inline(always)]
fn block_to_poly_words(b: &[u8; 16]) -> [u32; 4] {
    [
        rev_bits_in_bytes(u32::from_le_bytes([b[0], b[1], b[2], b[3]])),
        rev_bits_in_bytes(u32::from_le_bytes([b[4], b[5], b[6], b[7]])),
        rev_bits_in_bytes(u32::from_le_bytes([b[8], b[9], b[10], b[11]])),
        rev_bits_in_bytes(u32::from_le_bytes([b[12], b[13], b[14], b[15]])),
    ]
}

#[inline(always)]
fn poly_words_to_block(w: [u32; 4]) -> [u8; 16] {
    let b0 = rev_bits_in_bytes(w[0]).to_le_bytes();
    let b1 = rev_bits_in_bytes(w[1]).to_le_bytes();
    let b2 = rev_bits_in_bytes(w[2]).to_le_bytes();
    let b3 = rev_bits_in_bytes(w[3]).to_le_bytes();
    [
        b0[0], b0[1], b0[2], b0[3], b1[0], b1[1], b1[2], b1[3], b2[0], b2[1], b2[2], b2[3], b3[0],
        b3[1], b3[2], b3[3],
    ]
}

// ============================================================================
// BIO DMA Shoup GHASH Hook (`BioGhashBackend`)
// ============================================================================
//
// Matches the exact FIFO word layout of `exploratory/sym-opt/ghash_shoup22_1core.S`:
//   - Header on FIFO0: `[num_blocks, H_w0, H_w1, H_w2, H_w3]`
//   - Blocks on FIFO0 (or IFRAM0 DMA): `[X_w0, X_w1, X_w2, X_w3]` per 16-byte block
//   - Output on FIFO2: `[Y_w0, Y_w1, Y_w2, Y_w3]`
// where `w0 = be32(bytes[12..16])` (LSW) .. `w3 = be32(bytes[0..4])` (MSW).

/// Convert a 16-byte big-endian GHASH block into the 4-word `[w0, w1, w2, w3]`
/// representation expected by Baochip-1x BIO Shoup GHASH (`ghash_shoup22_1core.S`).
#[inline]
pub fn block_to_bio_words(block: &[u8; 16]) -> [u32; 4] {
    [
        u32::from_be_bytes([block[12], block[13], block[14], block[15]]),
        u32::from_be_bytes([block[8], block[9], block[10], block[11]]),
        u32::from_be_bytes([block[4], block[5], block[6], block[7]]),
        u32::from_be_bytes([block[0], block[1], block[2], block[3]]),
    ]
}

/// Convert the 4-word `[w0, w1, w2, w3]` output from BIO Shoup GHASH back into a
/// 16-byte big-endian GHASH tag/accumulator block.
#[inline]
pub fn bio_words_to_block(words: [u32; 4]) -> [u8; 16] {
    let b3 = words[3].to_be_bytes();
    let b2 = words[2].to_be_bytes();
    let b1 = words[1].to_be_bytes();
    let b0 = words[0].to_be_bytes();
    [
        b3[0], b3[1], b3[2], b3[3], b2[0], b2[1], b2[2], b2[3], b1[0], b1[1], b1[2], b1[3], b0[0],
        b0[1], b0[2], b0[3],
    ]
}

/// Descriptor for a single BIO Shoup GHASH job over AAD + ciphertext + length block.
///
/// Borrows `h_words` by reference (never copying the secret GHASH subkey `H` onto the stack)
/// and redacts `h_words` in [`core::fmt::Debug`].
#[derive(Clone, Copy)]
pub struct BioGhashJob<'a> {
    /// Borrowed hash subkey `H = AES_K(0^128)` in BIO word order `[H_w0, H_w1, H_w2, H_w3]`.
    pub h_words: &'a [u32; 4],
    /// Associated authenticated data (will be zero-padded to a 16-byte boundary).
    pub aad: &'a [u8],
    /// Ciphertext bytes (may live directly in uncached IFRAM0 for zero-copy BIO DMA!).
    pub ciphertext: &'a [u8],
    /// Final 16-byte length block `be64(aad_bits) || be64(ct_bits)`.
    pub len_block: [u8; 16],
}

impl core::fmt::Debug for BioGhashJob<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("BioGhashJob")
            .field("h_words", &"[REDACTED]")
            .field("aad_len", &self.aad.len())
            .field("ciphertext_len", &self.ciphertext.len())
            .finish()
    }
}

/// Total number of 16-byte GHASH blocks (padded AAD + padded CT + 1 length block),
/// returning `None` if the count exceeds `u32::MAX` (possible only on 64-bit targets).
#[inline]
pub const fn ghash_total_blocks(aad_len: usize, ct_len: usize) -> Option<u32> {
    let aad_blks = (aad_len as u64).div_ceil(16);
    let ct_blks = (ct_len as u64).div_ceil(16);
    let Some(sum) = aad_blks.checked_add(ct_blks) else {
        return None;
    };
    let Some(total) = sum.checked_add(1) else {
        return None;
    };
    if total <= u32::MAX as u64 {
        Some(total as u32)
    } else {
        None
    }
}

impl<'a> BioGhashJob<'a> {
    /// Total number of 16-byte GHASH blocks (padded AAD + padded CT + 1 length block),
    /// returning `None` if the count exceeds `u32::MAX` (possible only on 64-bit targets).
    #[inline]
    pub fn total_blocks(&self) -> Option<u32> {
        ghash_total_blocks(self.aad.len(), self.ciphertext.len())
    }

    /// 5-word FIFO0 header `[num_blocks, H_w0, H_w1, H_w2, H_w3]` for `ghash_shoup22_1core.S`.
    ///
    /// Returns `None` if `total_blocks()` overflows `u32`. Callers should zeroize the returned
    /// array after writing it to FIFO0 (or push `total_blocks` and `job.h_words` directly).
    #[inline]
    pub fn header_words(&self) -> Option<[u32; 5]> {
        let n = self.total_blocks()?;
        Some([
            n,
            self.h_words[0],
            self.h_words[1],
            self.h_words[2],
            self.h_words[3],
        ])
    }

    /// Check whether `self.ciphertext` is non-empty, 4-byte aligned, and resides inside
    /// Baochip-1x usable uncached `IFRAM0` DMA range (`0x5000_0080..=0x5001_F000`, strictly
    /// above the 128 B `IframMailbox` at `0x5000_0000..0x5000_0080` and below the 4 KiB
    /// `boot1`/console UART TX buffer at `0x5001_F000..0x5002_0000`), eligible for
    /// zero-cache-flush BIO AHB 32-bit DMA bursts. (DMA transports must handle any trailing
    /// `< 16`-byte block.)
    #[inline]
    pub fn ciphertext_in_ifram(&self) -> bool {
        is_ifram_dma_range(self.ciphertext.as_ptr() as usize, self.ciphertext.len())
    }

    /// Stream every 16-byte block of the job as BIO words `[w0, w1, w2, w3]` in exact
    /// NIST SP 800-38D order (padded AAD → padded ciphertext → length block).
    pub fn for_each_block_words(&self, mut emit: impl FnMut([u32; 4])) {
        emit_padded_blocks(self.aad, &mut emit);
        emit_padded_blocks(self.ciphertext, &mut emit);
        emit(block_to_bio_words(&self.len_block));
    }
}

/// Pure integer bounds check for Baochip-1x usable uncached `IFRAM0` DMA range
/// (`0x5000_0080..=0x5001_F000`, 4-byte aligned, non-empty, non-overflowing; `ZKNE-44-HT1`).
#[inline]
pub(crate) const fn is_ifram_dma_range(start: usize, len: usize) -> bool {
    if len == 0 || (start & 3) != 0 {
        return false;
    }
    let Some(end) = start.checked_add(len) else {
        return false;
    };
    start >= 0x5000_0080 && end <= 0x5001_F000
}

fn emit_padded_blocks(data: &[u8], emit: &mut impl FnMut([u32; 4])) {
    let full_len = data.len() & !15;
    let mut offset = 0;
    while offset < full_len {
        let b = &data[offset..offset + 16];
        emit([
            u32::from_be_bytes([b[12], b[13], b[14], b[15]]),
            u32::from_be_bytes([b[8], b[9], b[10], b[11]]),
            u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
            u32::from_be_bytes([b[0], b[1], b[2], b[3]]),
        ]);
        offset += 16;
    }
    let rem = data.len() - full_len;
    if rem > 0 {
        let mut tail = [0u8; 16];
        tail[..rem].copy_from_slice(&data[full_len..]);
        emit(block_to_bio_words(&tail));
    }
}

/// Hardware/driver transport trait for Baochip-1x BIO Shoup GHASH offload.
///
/// Implement this trait in the silicon HAL (`bao1x-hal` / bare-metal BIO driver)
/// to drive Core 3 (`ghash_shoup22_1core.bin`) or 4-core `H^4` Shoup GHASH via
/// APB FIFOs or IFRAM0 DMA descriptors.
pub trait BioGhashTransport {
    /// Return `true` if the BIO GHASH firmware is loaded and idle/ready.
    fn is_ready(&self) -> bool;

    /// Execute the GHASH job on BIO and return the resulting 4 words `[Y_w0..Y_w3]`,
    /// or `None` to fall back transparently to [`CtBmulGhash`].
    fn execute_ghash(&self, job: &BioGhashJob<'_>) -> Option<[u32; 4]>;

    /// Optional pipelined AES-128-CTR + BIO GHASH encrypt (`OPT-4C`): overlaps VexRiscv
    /// `Zkne` AES-CTR encryption of chunk `k+1` with BIO Core 3 Shoup GHASH of chunk `k`.
    /// Returns `Some([Y_w0..Y_w3])` (already encrypted `buf` in place) or `None` for fallback.
    #[inline]
    fn execute_pipelined_encrypt(
        &self,
        _aes: &crate::aes128::Aes128Key,
        _h_words: &[u32; 4],
        _nonce: &[u8; 12],
        _aad: &[u8],
        _buf: &mut [u8],
    ) -> Option<[u32; 4]> {
        None
    }

    /// Optional fused 1-pass TLS 1.3 record encrypt + BIO GHASH (`OPT-5I`): streams `plaintext`
    /// (e.g. XIP RRAM) + trailing 1-byte `inner_type` through VexRiscv `Zkne` AES-CTR directly
    /// into `dst_ct` while simultaneously staging BIO-ordered ciphertext words straight from
    /// registers into `IFRAM0_GHASH_BUF`, overlapping stripe `k+1` CTR with BIO Core 3 GHASH of
    /// stripe `k`. Returns `Some([Y_w0..Y_w3])` on success or `None` for transparent fallback.
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn execute_pipelined_encrypt_tls_record(
        &self,
        _aes: &crate::aes128::Aes128Key,
        _h_words: &[u32; 4],
        _nonce: &[u8; 12],
        _aad: &[u8],
        _plaintext: &[u8],
        _inner_type: u8,
        _dst_ct: &mut [u8],
    ) -> Option<[u32; 4]> {
        None
    }

    /// Execute `f` with a stack-scoped idle callback invoked while polling hardware completion.
    #[inline]
    fn with_idle_poll<R>(&self, _on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R
    where
        Self: Sized,
    {
        f()
    }

    /// Optional hook to scrub any hardware-cached GHASH key (`Helium #119 INFO-1`).
    #[inline]
    fn clear_cached_key(&self) -> bool {
        false
    }
}

/// Pluggable [`GhashBackend`] backed by Baochip-1x BIO Shoup GHASH with automatic
/// fallback to [`CtBmulGhash`] for small payloads or when BIO is busy/unloaded.
#[derive(Debug, Clone)]
pub struct BioGhashBackend<T: BioGhashTransport> {
    transport: T,
    /// Minimum total GHASH blocks required to justify BIO Shoup table/FIFO dispatch.
    min_blocks_for_offload: u32,
}

impl<T: BioGhashTransport> BioGhashBackend<T> {
    /// Default offload threshold (4 blocks = 64 B; below this, inline `CtBmulGhash`
    /// avoids BIO FIFO/table-setup latency).
    pub const DEFAULT_MIN_BLOCKS: u32 = 4;

    /// Create a new BIO-accelerated GHASH backend with the default offload threshold.
    #[inline]
    pub const fn new(transport: T) -> Self {
        Self {
            transport,
            min_blocks_for_offload: Self::DEFAULT_MIN_BLOCKS,
        }
    }

    /// Create a new BIO-accelerated GHASH backend with a custom block threshold.
    #[inline]
    pub const fn with_threshold(transport: T, min_blocks_for_offload: u32) -> Self {
        Self {
            transport,
            min_blocks_for_offload,
        }
    }

    /// Borrow the underlying BIO transport.
    #[inline]
    pub const fn transport(&self) -> &T {
        &self.transport
    }

    /// Return `true` when total GHASH blocks meet the offload threshold and BIO is ready.
    #[inline]
    pub fn can_offload(&self, aad_len: usize, ct_len: usize) -> bool {
        ghash_total_blocks(aad_len, ct_len)
            .is_some_and(|n_blks| n_blks >= self.min_blocks_for_offload)
            && self.transport.is_ready()
    }
}

/// Per-key state for [`BioGhashBackend`]: caches precomputed BIO word order (`h_words`) and
/// fallback [`CtBmulKey`] (52 bytes total, zeroized on `Drop`) so cached key hits in
/// [`crate::ZkneSymCrypto`] eliminate per-record `block_to_bio_words`, `CtBmulKey::new`, and
/// `CtBmulKey::drop` across both bulk and keep-alive records (`Neon #40 Rank 5`).
#[derive(Clone)]
pub struct BioGhashKey {
    h_words: [u32; 4],
    ct_key: CtBmulKey,
    #[cfg(test)]
    h: [u8; 16],
}

impl BioGhashKey {
    /// Zeroed placeholder key for in-place cache slots (`Helium #119 MED-1`).
    pub const fn zeroed() -> Self {
        Self {
            h_words: [0u32; 4],
            ct_key: CtBmulKey::zeroed(),
            #[cfg(test)]
            h: [0u8; 16],
        }
    }

    /// Recompute BIO word order and fallback `CtBmulKey` strictly in place (`Helium #119 MED-1` /
    /// `Helium #120 MED-1`: writes `h_words[0..4]` directly without an `sret` stack copy of `H`).
    #[inline]
    pub fn rekey_in_place(&mut self, h: &[u8; 16]) {
        self.h_words[0] = u32::from_be_bytes([h[12], h[13], h[14], h[15]]);
        self.h_words[1] = u32::from_be_bytes([h[8], h[9], h[10], h[11]]);
        self.h_words[2] = u32::from_be_bytes([h[4], h[5], h[6], h[7]]);
        self.h_words[3] = u32::from_be_bytes([h[0], h[1], h[2], h[3]]);
        self.ct_key.rekey_in_place(h);
        #[cfg(test)]
        {
            self.h = *h;
        }
    }

    /// Volatile-zeroize all secret GHASH subkey fields in place.
    #[inline]
    pub fn zeroize(&mut self) {
        self.h_words.zeroize();
        self.ct_key.zeroize();
        #[cfg(test)]
        self.h.zeroize();
    }

    #[inline]
    fn new(h: &[u8; 16]) -> Self {
        let mut k = Self::zeroed();
        k.rekey_in_place(h);
        k
    }

    /// Return `H` in BIO Shoup GHASH word order `[H_w0, H_w1, H_w2, H_w3]`.
    ///
    /// # Security
    /// The returned `[u32; 4]` contains the secret GHASH authentication subkey `H`; callers
    /// MUST volatile-zeroize the returned array (e.g., via `zeroize::Zeroize`) once no longer needed.
    #[cfg(test)]
    #[inline]
    pub(crate) fn h_words(&self) -> [u32; 4] {
        self.h_words
    }

    /// Borrow the raw 16-byte big-endian GHASH hash subkey `H`.
    ///
    /// # Security
    /// Callers MUST NOT copy the returned bytes into long-lived unzeroized storage; any stack
    /// or buffer copy of `H` MUST be volatile-zeroized after use.
    #[cfg(test)]
    #[inline]
    pub(crate) const fn h_bytes(&self) -> &[u8; 16] {
        &self.h
    }
}

impl Drop for BioGhashKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl<T: BioGhashTransport> GhashBackend for BioGhashBackend<T> {
    type KeyState = BioGhashKey;

    const ZEROED_KEY: Self::KeyState = BioGhashKey::zeroed();

    #[inline]
    fn init_key(&self, h: &[u8; 16]) -> Self::KeyState {
        BioGhashKey::new(h)
    }

    #[inline]
    fn rekey_in_place(&self, h: &[u8; 16], dst: &mut Self::KeyState) {
        dst.rekey_in_place(h);
    }

    #[inline]
    fn zeroize_key(dst: &mut Self::KeyState) {
        dst.zeroize();
    }

    #[inline]
    fn clear_cached_key(&self) {
        let _ = self.transport.clear_cached_key();
    }

    #[inline]
    fn update_blocks(&self, key: &Self::KeyState, y: &mut [u8; 16], blocks: &[u8]) {
        CtBmulGhash.update_blocks(&key.ct_key, y, blocks);
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    fn ghash_aad_and_ct(&self, key: &Self::KeyState, aad: &[u8], ciphertext: &[u8]) -> [u8; 16] {
        if self.can_offload(aad.len(), ciphertext.len()) {
            let job = BioGhashJob {
                h_words: &key.h_words,
                aad,
                ciphertext,
                len_block: ghash_length_block(aad.len(), ciphertext.len()),
            };
            if let Some(y_words) = self.transport.execute_ghash(&job) {
                return bio_words_to_block(y_words);
            }
        }
        CtBmulGhash.ghash_aad_and_ct(&key.ct_key, aad, ciphertext)
    }

    #[inline]
    fn encrypt_gcm_pipelined(
        &self,
        aes: &crate::aes128::Aes128Key,
        key: &Self::KeyState,
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Option<[u8; 16]> {
        if !self.can_offload(aad.len(), buf.len()) {
            return None;
        }
        self.transport
            .execute_pipelined_encrypt(aes, &key.h_words, nonce, aad, buf)
            .map(bio_words_to_block)
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline]
    fn encrypt_gcm_pipelined_tls_record(
        &self,
        aes: &crate::aes128::Aes128Key,
        key: &Self::KeyState,
        nonce: &[u8; 12],
        aad: &[u8],
        plaintext: &[u8],
        inner_type: u8,
        dst_ct: &mut [u8],
    ) -> Option<[u8; 16]> {
        if plaintext.len().checked_add(1) != Some(dst_ct.len())
            || !self.can_offload(aad.len(), dst_ct.len())
        {
            return None;
        }
        self.transport
            .execute_pipelined_encrypt_tls_record(
                aes,
                &key.h_words,
                nonce,
                aad,
                plaintext,
                inner_type,
                dst_ct,
            )
            .map(bio_words_to_block)
    }

    #[inline]
    fn with_idle_poll<R>(&self, on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R {
        self.transport.with_idle_poll(on_idle, f)
    }
}

/// Default [`GhashBackend`] for all targets:
/// - Pure-register constant-time [`CtBmulGhash`] (4-lane `bmul32` + 2-level Karatsuba,
///   0 memory loads, 0 D-cache side channels, 0 IFRAM0 bus contention).
pub type DefaultGhash = CtBmulGhash;

impl CtBmulGhash {
    /// Compile-time unit instance for `const fn` constructors.
    pub const DEFAULT: Self = Self;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn low07_ciphertext_in_ifram_bounds_check() {
        // ZKNE-44-HT1: Test integer range bounds directly via `is_ifram_dma_range` without
        // ever calling `slice::from_raw_parts` on unallocated/non-dereferenceable addresses!
        assert!(!is_ifram_dma_range(0x5000_0000, 16));
        assert!(!is_ifram_dma_range(0x5000_007C, 16));
        assert!(is_ifram_dma_range(0x5000_0080, 16));
        assert!(is_ifram_dma_range(0x5000_1000, 16_384));
        assert!(is_ifram_dma_range(0x5001_EFF0, 16));
        assert!(!is_ifram_dma_range(0x5001_EFF4, 16));
        assert!(!is_ifram_dma_range(0x5001_F000, 16));
        assert!(!is_ifram_dma_range(0x5002_0000, 16));
        assert!(!is_ifram_dma_range(0x5000_0082, 16));
        assert!(!is_ifram_dma_range(0x5000_0080, 0));
        assert!(!is_ifram_dma_range(usize::MAX - 3, 16));

        // Verify real stack slice delegates cleanly to `is_ifram_dma_range` (always false on host).
        let h_words = [0u32; 4];
        let stack_ct = [0u8; 32];
        let job = BioGhashJob {
            h_words: &h_words,
            aad: &[],
            ciphertext: &stack_ct,
            len_block: [0u8; 16],
        };
        assert!(!job.ciphertext_in_ifram());

        // Exercise crate-internal `BioGhashKey::h_words` / `h_bytes` accessors and caller zeroize.
        let key = BioGhashKey::new(&[0x12u8; 16]);
        assert_eq!(key.h_bytes(), &[0x12u8; 16]);
        let mut hw = key.h_words();
        assert_eq!(hw, [0x1212_1212; 4]);
        hw.zeroize();
        assert_eq!(hw, [0; 4]);
    }
}
