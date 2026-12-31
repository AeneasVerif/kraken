//! AES-128 block cipher and AES-128-CTR streaming engine.
//!
//! - On `riscv32` (Baochip-1x VexRiscv with `AesZknPlugin` — `Zkne`/`Zknd`), uses
//!   hardware scalar crypto instructions (`aes32esmi` / `aes32esi`) via inline assembly,
//!   completely avoiding the Baochip-1x SCE AES engine (erratum `BLEP-007`).
//! - On host targets (e.g. `x86_64`, `aarch64`), provides a strict constant-time
//!   bitsliced software AES-128 implementation (zero S-box lookup tables) so unit
//!   and NIST KAT tests run identically on the host.

use zeroize::Zeroize;

/// Maximum single-call GCTR payload length (`2^36` bytes = `2^32` 16-byte blocks) to prevent
/// 32-bit counter wraparound on 64-bit targets (on RV32, `usize::MAX < 2^32` already holds).
const MAX_GCTR_BYTES: u64 = 1u64 << 36;

/// Pre-expanded AES-128 encryption round keys (11 rounds × 4 little-endian words = 176 B).
#[repr(C, align(4))]
pub struct Aes128Key {
    rk: [u32; 44],
}

impl Aes128Key {
    /// Zeroed placeholder for in-place initialization via [`Self::rekey`] (crate-internal).
    #[inline]
    pub(crate) const fn zeroed() -> Self {
        Self { rk: [0u32; 44] }
    }

    /// Expand a 16-byte AES-128 key into 11 round keys.
    #[inline]
    pub fn new(key: &[u8; 16]) -> Self {
        let mut out = Self { rk: [0u32; 44] };
        out.rekey(key);
        out
    }

    /// Re-expand a fresh 16-byte AES-128 key directly into `self.rk` in place
    /// (zero 176 B stack copy of expanded round keys — `MED-03`).
    #[inline]
    pub fn rekey(&mut self, key: &[u8; 16]) {
        #[cfg(target_arch = "riscv32")]
        {
            // SAFETY: Baochip-1x VexRiscv implements the ratified RV32 Zkne extension
            // (`AesZknPlugin`). All modified registers are explicitly clobbered.
            unsafe {
                aes128_key_schedule_zkne(&mut self.rk, key);
            }
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            aes128_key_schedule_sw(&mut self.rk, key);
        }
    }

    /// Encrypt a single 16-byte block in place.
    #[inline]
    pub fn encrypt_block(&self, block: &mut [u8; 16]) {
        let mut out = [0u32; 4];
        self.encrypt_words_into(bytes_to_words(block), &mut out);
        *block = words_to_bytes(out);
        out.zeroize();
    }

    /// Encrypt a single 16-byte block represented as 4 little-endian 32-bit words,
    /// writing directly into caller-owned `out` (zero RV32 `sret` stack copy — `MED-02`).
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(always)]
    pub fn encrypt_words_into(&self, state: [u32; 4], out: &mut [u32; 4]) {
        #[cfg(target_arch = "riscv32")]
        {
            // SAFETY: Baochip-1x VexRiscv implements RV32 Zkne (`aes32esmi` / `aes32esi`).
            unsafe {
                aes128_encrypt_words_zkne(&self.rk, state[0], state[1], state[2], state[3], out);
            }
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            aes128_encrypt_words_sw(&self.rk, state, out);
        }
    }

    /// XOR a 16-byte GHASH accumulator/tag in place with `AES_K(J0)` where
    /// `J0 = nonce || be32(1)` (NIST SP 800-38D tag blinding).
    ///
    /// Fast 4B-aligned path stays compact in `.sram_hot`; unaligned inputs delegate to cold
    /// [`Self::xor_j0_unaligned`] in `.text` (`Neon #40 Rank 6`).
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    pub fn xor_j0(&self, nonce: &[u8; 12], tag: &mut [u8; 16]) {
        #[cfg(target_endian = "little")]
        if (((nonce.as_ptr() as usize) | (tag.as_mut_ptr() as usize)) & 3) == 0 {
            let np = nonce.as_ptr() as *const u32;
            let tp = tag.as_mut_ptr() as *mut u32;
            let c_word = u32::from_le_bytes(1u32.to_be_bytes());
            let mut ks = [0u32; 4];
            // SAFETY: `nonce` (`[u8; 12]`) and `tag` (`[u8; 16]`) are both 4-byte aligned.
            unsafe {
                self.encrypt_words_into([np.read(), np.add(1).read(), np.add(2).read(), c_word], &mut ks);
                tp.write(tp.read() ^ ks[0]);
                tp.add(1).write(tp.add(1).read() ^ ks[1]);
                tp.add(2).write(tp.add(2).read() ^ ks[2]);
                tp.add(3).write(tp.add(3).read() ^ ks[3]);
            }
            ks.zeroize();
            return;
        }
        self.xor_j0_unaligned(nonce, tag);
    }

    #[cold]
    #[inline(never)]
    fn xor_j0_unaligned(&self, nonce: &[u8; 12], tag: &mut [u8; 16]) {
        let n0 = u32::from_le_bytes([nonce[0], nonce[1], nonce[2], nonce[3]]);
        let n1 = u32::from_le_bytes([nonce[4], nonce[5], nonce[6], nonce[7]]);
        let n2 = u32::from_le_bytes([nonce[8], nonce[9], nonce[10], nonce[11]]);
        let c_word = u32::from_le_bytes(1u32.to_be_bytes());
        let mut ks = [0u32; 4];
        self.encrypt_words_into([n0, n1, n2, c_word], &mut ks);
        let mut t = bytes_to_words(tag);
        t[0] ^= ks[0];
        t[1] ^= ks[1];
        t[2] ^= ks[2];
        t[3] ^= ks[3];
        *tag = words_to_bytes(t);
        ks.zeroize();
    }

    /// Apply AES-128-CTR (NIST SP 800-38D `GCTR`) in place over `buf`.
    ///
    /// Uses 96-bit `nonce` and big-endian 32-bit counter starting at `initial_counter`
    /// (wrapping modulo 2^32 per NIST SP 800-38D `inc_32`).
    ///
    /// # Panics
    /// Panics on 64-bit targets if `buf.len() > 2^36` bytes (which would wrap the 32-bit counter
    /// back onto already-used keystream blocks). Unreachable on 32-bit RV32.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    pub fn ctr_xor_in_place(&self, nonce: &[u8; 12], initial_counter: u32, buf: &mut [u8]) {
        assert!(
            (buf.len() as u64) <= MAX_GCTR_BYTES,
            "AES-CTR single-call buffer exceeds 2^36 bytes"
        );
        let p = buf.as_mut_ptr();
        // SAFETY: `p` is valid for reads and writes of `buf.len()` bytes with mutable provenance;
        // `dma_dst` is null (no DMA emission).
        unsafe {
            self.ctr_xor_raw_core(
                nonce,
                initial_counter,
                p,
                p,
                buf.len(),
                core::ptr::null_mut(),
            );
        }
    }

    /// Apply AES-128-CTR in place over `buf` while writing each complete 16-byte ciphertext
    /// block directly to `dma_dst` in BIO GHASH word order
    /// `[be32(b12..16), be32(b8..12), be32(b4..8), be32(b0..4)]` via 4 inline `write_volatile`
    /// stores (zero indirect vtable calls).
    ///
    /// Returns `false` if `buf.len() > 2^36` bytes or if `dma_dst` is non-null and misaligned.
    ///
    /// # Safety
    /// If `dma_dst` is non-null, it must be 4-byte aligned, disjoint from `buf`, and disjoint
    /// from `self` and `nonce`, and valid for volatile writes of `(buf.len() >> 4) * 4` `u32` words.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[must_use]
    pub unsafe fn ctr_xor_in_place_to_dma_ptr(
        &self,
        nonce: &[u8; 12],
        initial_counter: u32,
        buf: &mut [u8],
        dma_dst: *mut u32,
    ) -> bool {
        if (buf.len() as u64) > MAX_GCTR_BYTES
            || (!dma_dst.is_null() && ((dma_dst as usize) & 3) != 0)
        {
            return false;
        }
        let p = buf.as_mut_ptr();
        // SAFETY: `p` is valid for reads/writes of `buf.len()` bytes; caller guarantees `dma_dst`.
        unsafe {
            self.ctr_xor_raw_core(nonce, initial_counter, p, p, buf.len(), dma_dst);
        }
        true
    }

    /// Stream AES-128-CTR directly from `src` into `dst` (`dst[i] = src[i] ^ keystream[i]`)
    /// with zero intermediate `memcpy`.
    ///
    /// Designed for Baochip-1x zero-copy static asset serving: VexRiscv reads plaintext
    /// directly from XIP RRAM (`src`) and writes ciphertext straight into an uncached
    /// IFRAM USB-HS TX ring (`dst`) in 32-bit word bursts.
    ///
    /// Returns `false` if `src.len() != dst.len()` or `src.len() > 2^36` bytes.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[must_use]
    pub fn ctr_xor_stream(
        &self,
        nonce: &[u8; 12],
        initial_counter: u32,
        src: &[u8],
        dst: &mut [u8],
    ) -> bool {
        if src.len() != dst.len() || (src.len() as u64) > MAX_GCTR_BYTES {
            return false;
        }
        // SAFETY: `src` and `dst` have equal length, are valid for reads/writes respectively,
        // and are non-overlapping by Rust's aliasing rules; `dma_dst` is null.
        unsafe {
            self.ctr_xor_raw_core(
                nonce,
                initial_counter,
                src.as_ptr(),
                dst.as_mut_ptr(),
                src.len(),
                core::ptr::null_mut(),
            );
        }
        true
    }

    /// Stream AES-128-CTR directly from `src` into `dst` (`dst[i] = src[i] ^ keystream[i]`)
    /// with zero intermediate `memcpy`, writing each complete 16-byte ciphertext block straight
    /// from registers to `dma_dst` in BIO GHASH word order
    /// `[be32(b12..16), be32(b8..12), be32(b4..8), be32(b0..4)]` via 4 inline `write_volatile`
    /// stores (zero indirect vtable calls).
    ///
    /// Any trailing `< 16`-byte partial tail is still encrypted into `dst` without writing to
    /// `dma_dst`. Returns `false` if `src.len() != dst.len()`, `src.len() > 2^36` bytes, or
    /// `dma_dst` is non-null and misaligned.
    ///
    /// # Safety
    /// If `dma_dst` is non-null, it must be 4-byte aligned, disjoint from `src` and `dst`, and
    /// disjoint from `self` and `nonce`, and valid for volatile writes of `(src.len() >> 4) * 4`
    /// `u32` words.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[must_use]
    pub unsafe fn ctr_xor_stream_to_dma_ptr(
        &self,
        nonce: &[u8; 12],
        initial_counter: u32,
        src: &[u8],
        dst: &mut [u8],
        dma_dst: *mut u32,
    ) -> bool {
        if src.len() != dst.len()
            || (src.len() as u64) > MAX_GCTR_BYTES
            || (!dma_dst.is_null() && ((dma_dst as usize) & 3) != 0)
        {
            return false;
        }
        // SAFETY: `src` and `dst` have equal length and are non-overlapping; caller guarantees
        // `dma_dst` is valid, 4-byte aligned, and disjoint from `src`/`dst`.
        unsafe {
            self.ctr_xor_raw_core(
                nonce,
                initial_counter,
                src.as_ptr(),
                dst.as_mut_ptr(),
                src.len(),
                dma_dst,
            );
        }
        true
    }

    /// Stream AES-128-CTR directly from `src` into `dst` (`dst[i] = src[i] ^ keystream[i]`)
    /// and emit each complete 16-byte ciphertext block to `on_block` in BIO GHASH word order
    /// `[be32(b12..16), be32(b8..12), be32(b4..8), be32(b0..4)]`.
    ///
    /// Used by host tests and mock HALs where [`crate::BioCore3Hal::dma_buf_mut_ptr`] returns
    /// `None`; silicon BIO offload uses [`Self::ctr_xor_stream_to_dma_ptr`] directly in `.sram_hot`.
    #[must_use]
    pub fn ctr_xor_stream_with_block_sink(
        &self,
        nonce: &[u8; 12],
        initial_counter: u32,
        src: &[u8],
        dst: &mut [u8],
        mut on_block: impl FnMut([u32; 4]),
    ) -> bool {
        if !self.ctr_xor_stream(nonce, initial_counter, src, dst) {
            return false;
        }
        let full_bytes = dst.len() & !15;
        for blk in dst[..full_bytes].chunks_exact(16) {
            let b: &[u8; 16] = blk.try_into().unwrap();
            on_block(crate::ghash::block_to_bio_words(b));
        }
        true
    }

    /// Encrypt `src` (`0..=15` trailing plaintext bytes) plus the 1-byte TLS 1.3 `inner_type`
    /// into `dst` (`dst.len() == src.len() + 1`) using AES-128-CTR counter `counter`, and
    /// return the resulting zero-padded 16-byte ciphertext block in BIO GHASH word order
    /// `[be32(b12..16), be32(b8..12), be32(b4..8), be32(b0..4)]`.
    ///
    /// Returns `None` if `src.len() >= 16` or `dst.len() != src.len() + 1`.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    pub fn ctr_xor_tls_tail_bio_words(
        &self,
        nonce: &[u8; 12],
        counter: u32,
        src: &[u8],
        inner_type: u8,
        dst: &mut [u8],
    ) -> Option<[u32; 4]> {
        let rem = src.len();
        if rem >= 16 || dst.len() != rem + 1 {
            return None;
        }
        let n0 = u32::from_le_bytes([nonce[0], nonce[1], nonce[2], nonce[3]]);
        let n1 = u32::from_le_bytes([nonce[4], nonce[5], nonce[6], nonce[7]]);
        let n2 = u32::from_le_bytes([nonce[8], nonce[9], nonce[10], nonce[11]]);
        let c_word = u32::from_le_bytes(counter.to_be_bytes());
        let mut ks = [0u32; 4];
        self.encrypt_words_into([n0, n1, n2, c_word], &mut ks);
        let mut ks_bytes = words_to_bytes(ks);
        ks.zeroize();

        let mut ct_block = [0u8; 16];
        for i in 0..rem {
            let c = src[i] ^ ks_bytes[i];
            dst[i] = c;
            ct_block[i] = c;
        }
        let c_type = inner_type ^ ks_bytes[rem];
        dst[rem] = c_type;
        ct_block[rem] = c_type;

        crate::zeroize_bytes(&mut ks_bytes);
        Some(crate::ghash::block_to_bio_words(&ct_block))
    }

    /// Single shared `.sram_hot` AES-128-CTR core loop handling in-place (`src == dst`),
    /// disjoint streaming, and optional direct volatile BIO DMA emission (`dma_dst != null`)
    /// with zero indirect vtable calls (`Elegance #11 #1`).
    ///
    /// Preserves 4× `lw` / 4× `sw` word bursts for aligned pointers while avoiding 4×–8×
    /// monomorphization and `#[inline(always)]` code-size explosion across callers.
    ///
    /// # Safety
    /// - `src` must be valid for reads of `len` bytes, `dst` must be valid for writes of `len` bytes,
    ///   and either `src == dst` (from a single mutable provenance) or `[src..src+len)` and
    ///   `[dst..dst+len)` must not overlap.
    /// - If `dma_dst` is non-null, it must be 4-byte aligned, disjoint from `src`/`dst`, and
    ///   disjoint from `self` and `nonce`, and valid for volatile writes of `(len >> 4) * 4` `u32`
    ///   words.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    unsafe fn ctr_xor_raw_core(
        &self,
        nonce: &[u8; 12],
        initial_counter: u32,
        src: *const u8,
        dst: *mut u8,
        len: usize,
        mut dma_dst: *mut u32,
    ) {
        let n0 = u32::from_le_bytes([nonce[0], nonce[1], nonce[2], nonce[3]]);
        let n1 = u32::from_le_bytes([nonce[4], nonce[5], nonce[6], nonce[7]]);
        let n2 = u32::from_le_bytes([nonce[8], nonce[9], nonce[10], nonce[11]]);
        let mut ctr = initial_counter;
        let full_bytes = len & !15;
        let mut ks = [0u32; 4];

        // Helium #56 INFO-02 / Helium #59 INFO-01: Hoist the 4-byte alignment check outside the
        // 16-byte block loop so LLVM emits clean 4x `lw` + 4x `sw` word bursts on aligned buffers
        // (zero per-block alignment branches, zero 16x `lbu` + 16x `sb` byte loops).
        // Reading all 4 words before writing all 4 words guarantees zero UB for both identical
        // in-place aliasing (`src == dst`) and disjoint streaming buffers.
        if (((src as usize) | (dst as usize)) & 3) == 0 {
            let mut sp = src as *const u32;
            let mut dp = dst as *mut u32;
            let mut blocks = full_bytes >> 4;
            while blocks != 0 {
                let c_word = u32::from_le_bytes(ctr.to_be_bytes());
                ctr = ctr.wrapping_add(1);
                self.encrypt_words_into([n0, n1, n2, c_word], &mut ks);
                // SAFETY: `sp` and `dp` are 4-byte aligned, stay within `full_bytes <= len`,
                // all 4 word reads complete before any word write, and non-null `dma_dst` is
                // caller-validated for `(full_bytes >> 4) * 4` aligned volatile `u32` writes.
                unsafe {
                    let p0 = u32::from_le(core::ptr::read(sp));
                    let p1 = u32::from_le(core::ptr::read(sp.add(1)));
                    let p2 = u32::from_le(core::ptr::read(sp.add(2)));
                    let p3 = u32::from_le(core::ptr::read(sp.add(3)));
                    let v0 = p0 ^ ks[0];
                    let v1 = p1 ^ ks[1];
                    let v2 = p2 ^ ks[2];
                    let v3 = p3 ^ ks[3];
                    core::ptr::write(dp, v0.to_le());
                    core::ptr::write(dp.add(1), v1.to_le());
                    core::ptr::write(dp.add(2), v2.to_le());
                    core::ptr::write(dp.add(3), v3.to_le());
                    if !dma_dst.is_null() {
                        core::ptr::write_volatile(dma_dst, v3.swap_bytes());
                        core::ptr::write_volatile(dma_dst.add(1), v2.swap_bytes());
                        core::ptr::write_volatile(dma_dst.add(2), v1.swap_bytes());
                        core::ptr::write_volatile(dma_dst.add(3), v0.swap_bytes());
                        dma_dst = dma_dst.add(4);
                    }
                    sp = sp.add(4);
                    dp = dp.add(4);
                }
                blocks -= 1;
            }
        } else {
            let mut offset = 0usize;
            while offset < full_bytes {
                let c_word = u32::from_le_bytes(ctr.to_be_bytes());
                ctr = ctr.wrapping_add(1);
                self.encrypt_words_into([n0, n1, n2, c_word], &mut ks);
                // SAFETY: `offset + 16 <= full_bytes <= len`; unaligned word reads complete
                // before unaligned word writes, and non-null `dma_dst` is caller-validated.
                unsafe {
                    let sp = src.add(offset) as *const u32;
                    let dp = dst.add(offset) as *mut u32;
                    let p0 = u32::from_le(core::ptr::read_unaligned(sp));
                    let p1 = u32::from_le(core::ptr::read_unaligned(sp.add(1)));
                    let p2 = u32::from_le(core::ptr::read_unaligned(sp.add(2)));
                    let p3 = u32::from_le(core::ptr::read_unaligned(sp.add(3)));
                    let v0 = p0 ^ ks[0];
                    let v1 = p1 ^ ks[1];
                    let v2 = p2 ^ ks[2];
                    let v3 = p3 ^ ks[3];
                    core::ptr::write_unaligned(dp, v0.to_le());
                    core::ptr::write_unaligned(dp.add(1), v1.to_le());
                    core::ptr::write_unaligned(dp.add(2), v2.to_le());
                    core::ptr::write_unaligned(dp.add(3), v3.to_le());
                    if !dma_dst.is_null() {
                        core::ptr::write_volatile(dma_dst, v3.swap_bytes());
                        core::ptr::write_volatile(dma_dst.add(1), v2.swap_bytes());
                        core::ptr::write_volatile(dma_dst.add(2), v1.swap_bytes());
                        core::ptr::write_volatile(dma_dst.add(3), v0.swap_bytes());
                        dma_dst = dma_dst.add(4);
                    }
                }
                offset += 16;
            }
        }

        let rem = len - full_bytes;
        if rem > 0 {
            let c_word = u32::from_le_bytes(ctr.to_be_bytes());
            self.encrypt_words_into([n0, n1, n2, c_word], &mut ks);
            let mut ks_bytes = words_to_bytes(ks);
            // SAFETY: `full_bytes + i < len` for all `i < rem`.
            unsafe {
                for i in 0..rem {
                    let s = src.add(full_bytes + i).read();
                    dst.add(full_bytes + i).write(s ^ ks_bytes[i]);
                }
            }
            crate::zeroize_bytes(&mut ks_bytes);
        }
        ks.zeroize();
    }

    /// Best-effort volatile zeroization of expanded round keys.
    pub fn zeroize(&mut self) {
        self.rk.zeroize();
    }
}

impl Drop for Aes128Key {
    fn drop(&mut self) {
        self.zeroize();
    }
}

#[inline(always)]
fn bytes_to_words(b: &[u8; 16]) -> [u32; 4] {
    [
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
        u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
    ]
}

#[inline(always)]
fn words_to_bytes(w: [u32; 4]) -> [u8; 16] {
    let b0 = w[0].to_le_bytes();
    let b1 = w[1].to_le_bytes();
    let b2 = w[2].to_le_bytes();
    let b3 = w[3].to_le_bytes();
    [
        b0[0], b0[1], b0[2], b0[3], b1[0], b1[1], b1[2], b1[3], b2[0], b2[1], b2[2], b2[3], b3[0],
        b3[1], b3[2], b3[3],
    ]
}

// ============================================================================
// VexRiscv RV32 Zkne Hardware Backend (aes32esmi / aes32esi)
// ============================================================================

#[cfg(target_arch = "riscv32")]
#[inline(never)]
unsafe fn aes128_key_schedule_zkne(rk: &mut [u32; 44], key: &[u8; 16]) {
    let rkp = rk.as_mut_ptr();
    let keyp = key.as_ptr();
    // SAFETY: Caller guarantees RV32 Zkne support, valid 44-word `rk` buffer, and valid
    // 16-byte `key` buffer. Raw key bytes are loaded strictly inside `asm!` using only
    // `{k0..k3, t0, t1}`, all of which are scrubbed before exit (`LOW-01`).
    unsafe {
        core::arch::asm!(
            ".option push",
            ".option arch, +zkne",
            // Load 4 little-endian key words (alignment-safe, only touches scrubbed regs)
            "lbu     {k0},  0({keyp})",
            "lbu     {t0},  1({keyp})",
            "lbu     {t1},  2({keyp})",
            "slli    {t0}, {t0}, 8",
            "slli    {t1}, {t1}, 16",
            "or      {k0}, {k0}, {t0}",
            "lbu     {t0},  3({keyp})",
            "or      {k0}, {k0}, {t1}",
            "slli    {t0}, {t0}, 24",
            "or      {k0}, {k0}, {t0}",

            "lbu     {k1},  4({keyp})",
            "lbu     {t0},  5({keyp})",
            "lbu     {t1},  6({keyp})",
            "slli    {t0}, {t0}, 8",
            "slli    {t1}, {t1}, 16",
            "or      {k1}, {k1}, {t0}",
            "lbu     {t0},  7({keyp})",
            "or      {k1}, {k1}, {t1}",
            "slli    {t0}, {t0}, 24",
            "or      {k1}, {k1}, {t0}",

            "lbu     {k2},  8({keyp})",
            "lbu     {t0},  9({keyp})",
            "lbu     {t1}, 10({keyp})",
            "slli    {t0}, {t0}, 8",
            "slli    {t1}, {t1}, 16",
            "or      {k2}, {k2}, {t0}",
            "lbu     {t0}, 11({keyp})",
            "or      {k2}, {k2}, {t1}",
            "slli    {t0}, {t0}, 24",
            "or      {k2}, {k2}, {t0}",

            "lbu     {k3}, 12({keyp})",
            "lbu     {t0}, 13({keyp})",
            "lbu     {t1}, 14({keyp})",
            "slli    {t0}, {t0}, 8",
            "slli    {t1}, {t1}, 16",
            "or      {k3}, {k3}, {t0}",
            "lbu     {t0}, 15({keyp})",
            "or      {k3}, {k3}, {t1}",
            "slli    {t0}, {t0}, 24",
            "or      {k3}, {k3}, {t0}",

            "addi    {rke}, {rkp}, 160",
            "li      {rcon}, 1",
            "2:",
            "sw      {k0},  0({rkp})",
            "sw      {k1},  4({rkp})",
            "sw      {k2},  8({rkp})",
            "sw      {k3}, 12({rkp})",
            "beq     {rkp}, {rke}, 3f",
            "addi    {rkp}, {rkp}, 16",
            "xor     {k0}, {k0}, {rcon}",
            // RotWord(k3) = ROR32(k3, 8) (no Zbb `rori` on VexRiscv)
            "srli    {t1}, {k3}, 8",
            "slli    {t0}, {k3}, 24",
            "or      {t0}, {t0}, {t1}",
            // SubWord(RotWord(k3)) XORed into k0 via hardware aes32esi
            "aes32esi {k0}, {k0}, {t0}, 0",
            "aes32esi {k0}, {k0}, {t0}, 1",
            "aes32esi {k0}, {k0}, {t0}, 2",
            "aes32esi {k0}, {k0}, {t0}, 3",
            "xor     {k1}, {k1}, {k0}",
            "xor     {k2}, {k2}, {k1}",
            "xor     {k3}, {k3}, {k2}",
            // Branchless GF(2^8) xtime(rcon) mod 0x11b
            "slli    {t0}, {rcon}, 1",
            "srli    {t1}, {t0}, 8",
            "neg     {t1}, {t1}",
            "andi    {t1}, {t1}, 0x1b",
            "xor     {rcon}, {t0}, {t1}",
            "andi    {rcon}, {rcon}, 0xff",
            "j       2b",
            "3:",
            // PRO-05 LOW-03 / LOW-01: scrub key-recoverable Round 10 key & scratch registers before exit.
            "li      {k0}, 0",
            "li      {k1}, 0",
            "li      {k2}, 0",
            "li      {k3}, 0",
            "li      {t0}, 0",
            "li      {t1}, 0",
            ".option pop",
            rkp = inout(reg) rkp => _,
            keyp = in(reg) keyp,
            k0 = out(reg) _,
            k1 = out(reg) _,
            k2 = out(reg) _,
            k3 = out(reg) _,
            rke = out(reg) _,
            rcon = out(reg) _,
            t0 = out(reg) _,
            t1 = out(reg) _,
            options(nostack),
        );
    }
}

#[cfg(target_arch = "riscv32")]
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
#[inline(never)]
unsafe fn aes128_encrypt_words_zkne(
    rk: &[u32; 44],
    s0: u32,
    s1: u32,
    s2: u32,
    s3: u32,
    out: &mut [u32; 4],
) {
    let rkp = rk.as_ptr();
    let outp = out.as_mut_ptr();
    // SAFETY: Caller guarantees RV32 Zkne support, 44-word `rk` array, and valid 4-word `out`.
    // All clobbered registers are explicitly declared as inout/out operands.
    // Operations are interleaved across the 4 state columns to eliminate
    // RAW pipeline bubbles on VexRiscv.
    unsafe {
        core::arch::asm!(
            ".option push",
            ".option arch, +zkne",
            "addi    {rke}, {rkp}, 160",
            // Round 0: AddRoundKey
            "lw      {t0},  0({rkp})",
            "lw      {t1},  4({rkp})",
            "lw      {t2},  8({rkp})",
            "lw      {t3}, 12({rkp})",
            "xor     {s0}, {s0}, {t0}",
            "xor     {s1}, {s1}, {t1}",
            "xor     {s2}, {s2}, {t2}",
            "xor     {s3}, {s3}, {t3}",
            // Rounds 1..9 (2 rounds per loop iteration: R1+R2, R3+R4, R5+R6, R7+R8, R9->exit)
            "2:",
            "lw      {t0}, 16({rkp})",
            "lw      {t1}, 20({rkp})",
            "lw      {t2}, 24({rkp})",
            "lw      {t3}, 28({rkp})",
            "aes32esmi {t0}, {t0}, {s0}, 0",
            "aes32esmi {t1}, {t1}, {s1}, 0",
            "aes32esmi {t2}, {t2}, {s2}, 0",
            "aes32esmi {t3}, {t3}, {s3}, 0",
            "aes32esmi {t0}, {t0}, {s1}, 1",
            "aes32esmi {t1}, {t1}, {s2}, 1",
            "aes32esmi {t2}, {t2}, {s3}, 1",
            "aes32esmi {t3}, {t3}, {s0}, 1",
            "aes32esmi {t0}, {t0}, {s2}, 2",
            "aes32esmi {t1}, {t1}, {s3}, 2",
            "aes32esmi {t2}, {t2}, {s0}, 2",
            "aes32esmi {t3}, {t3}, {s1}, 2",
            "aes32esmi {t0}, {t0}, {s3}, 3",
            "aes32esmi {t1}, {t1}, {s0}, 3",
            "aes32esmi {t2}, {t2}, {s1}, 3",
            "aes32esmi {t3}, {t3}, {s2}, 3",
            "lw      {s0}, 32({rkp})",
            "lw      {s1}, 36({rkp})",
            "lw      {s2}, 40({rkp})",
            "lw      {s3}, 44({rkp})",
            "addi    {rkp}, {rkp}, 32",
            "beq     {rkp}, {rke}, 3f",
            "aes32esmi {s0}, {s0}, {t0}, 0",
            "aes32esmi {s1}, {s1}, {t1}, 0",
            "aes32esmi {s2}, {s2}, {t2}, 0",
            "aes32esmi {s3}, {s3}, {t3}, 0",
            "aes32esmi {s0}, {s0}, {t1}, 1",
            "aes32esmi {s1}, {s1}, {t2}, 1",
            "aes32esmi {s2}, {s2}, {t3}, 1",
            "aes32esmi {s3}, {s3}, {t0}, 1",
            "aes32esmi {s0}, {s0}, {t2}, 2",
            "aes32esmi {s1}, {s1}, {t3}, 2",
            "aes32esmi {s2}, {s2}, {t0}, 2",
            "aes32esmi {s3}, {s3}, {t1}, 2",
            "aes32esmi {s0}, {s0}, {t3}, 3",
            "aes32esmi {s1}, {s1}, {t0}, 3",
            "aes32esmi {s2}, {s2}, {t1}, 3",
            "aes32esmi {s3}, {s3}, {t2}, 3",
            "j       2b",
            // Round 10: Final round (SubBytes + ShiftRows + AddRoundKey, no MixColumns)
            "3:",
            "aes32esi {s0}, {s0}, {t0}, 0",
            "aes32esi {s1}, {s1}, {t1}, 0",
            "aes32esi {s2}, {s2}, {t2}, 0",
            "aes32esi {s3}, {s3}, {t3}, 0",
            "aes32esi {s0}, {s0}, {t1}, 1",
            "aes32esi {s1}, {s1}, {t2}, 1",
            "aes32esi {s2}, {s2}, {t3}, 1",
            "aes32esi {s3}, {s3}, {t0}, 1",
            "aes32esi {s0}, {s0}, {t2}, 2",
            "aes32esi {s1}, {s1}, {t3}, 2",
            "aes32esi {s2}, {s2}, {t0}, 2",
            "aes32esi {s3}, {s3}, {t1}, 2",
            "aes32esi {s0}, {s0}, {t3}, 3",
            "aes32esi {s1}, {s1}, {t0}, 3",
            "aes32esi {s2}, {s2}, {t1}, 3",
            "aes32esi {s3}, {s3}, {t2}, 3",
            // MED-02: write ciphertext/keystream directly into caller-owned `out` (zero RV32 `sret` copy).
            "sw      {s0},  0({outp})",
            "sw      {s1},  4({outp})",
            "sw      {s2},  8({outp})",
            "sw      {s3}, 12({outp})",
            // PRO-05 LOW-03 / MED-02: scrub Round 9 & Round 10 state registers before return.
            "li      {t0}, 0",
            "li      {t1}, 0",
            "li      {t2}, 0",
            "li      {t3}, 0",
            "li      {s0}, 0",
            "li      {s1}, 0",
            "li      {s2}, 0",
            "li      {s3}, 0",
            ".option pop",
            rkp = inout(reg) rkp => _,
            outp = in(reg) outp,
            rke = out(reg) _,
            s0 = inout(reg) s0 => _,
            s1 = inout(reg) s1 => _,
            s2 = inout(reg) s2 => _,
            s3 = inout(reg) s3 => _,
            t0 = out(reg) _,
            t1 = out(reg) _,
            t2 = out(reg) _,
            t3 = out(reg) _,
            options(nostack),
        );
    }
}

// ============================================================================
// Portable Constant-Time Bitsliced AES-128 Fallback (Host / Non-RV32)
// ============================================================================
//
// Zero lookup tables: Boyar-Peralta 115-gate bitsliced S-box operating on all
// 16 state bytes in parallel (8 x u16), plus SWAR GF(2^8) MixColumns.

#[cfg(any(not(target_arch = "riscv32"), test))]
const RCON: [u32; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

/// Boyar-Peralta constant-time AES S-box over 16 parallel bytes packed in 8 bit-planes.
/// Bit `i` of `q[b]` is bit `b` of byte `i` (`b = 0` is LSB, `b = 7` is MSB).
#[cfg(any(not(target_arch = "riscv32"), test))]
#[inline(always)]
pub(crate) fn ct_sbox_16(q: &mut [u16; 8]) {
    // Boyar & Peralta (2010), "A new combinational logic minimization technique with
    // applications to cryptology" (exact circuit verified across all 256 byte values).
    let x0 = q[7];
    let x1 = q[6];
    let x2 = q[5];
    let x3 = q[4];
    let x4 = q[3];
    let x5 = q[2];
    let x6 = q[1];
    let x7 = q[0];

    // Top linear transformation
    let y14 = x3 ^ x5;
    let y13 = x0 ^ x6;
    let y9 = x0 ^ x3;
    let y8 = x0 ^ x5;
    let t0 = x1 ^ x2;
    let y1 = t0 ^ x7;
    let y4 = y1 ^ x3;
    let y12 = y13 ^ y14;
    let y2 = y1 ^ x0;
    let y5 = y1 ^ x6;
    let y3 = y5 ^ y8;
    let t1 = x4 ^ y12;
    let y15 = t1 ^ x5;
    let y20 = t1 ^ x1;
    let y6 = y15 ^ x7;
    let y10 = y15 ^ t0;
    let y11 = y20 ^ y9;
    let y7 = x7 ^ y11;
    let y17 = y10 ^ y11;
    let y19 = y10 ^ y8;
    let y16 = t0 ^ y11;
    let y21 = y13 ^ y16;
    let y18 = x0 ^ y16;

    // Middle non-linear transformation (GF(2^4) inversion)
    let t2 = y12 & y15;
    let t3 = y3 & y6;
    let t4 = t3 ^ t2;
    let t5 = y4 & x7;
    let t6 = t5 ^ t2;
    let t7 = y13 & y16;
    let t8 = y5 & y1;
    let t9 = t8 ^ t7;
    let t10 = y2 & y7;
    let t11 = t10 ^ t7;
    let t12 = y9 & y11;
    let t13 = y14 & y17;
    let t14 = t13 ^ t12;
    let t15 = y8 & y10;
    let t16 = t15 ^ t12;
    let t17 = t4 ^ t14;
    let t18 = t6 ^ t16;
    let t19 = t9 ^ t14;
    let t20 = t11 ^ t16;
    let t21 = t17 ^ y20;
    let t22 = t18 ^ y19;
    let t23 = t19 ^ y21;
    let t24 = t20 ^ y18;

    let t25 = t21 ^ t22;
    let t26 = t21 & t23;
    let t27 = t24 ^ t26;
    let t28 = t25 & t27;
    let t29 = t28 ^ t22;
    let t30 = t23 ^ t24;
    let t31 = t22 ^ t26;
    let t32 = t31 & t30;
    let t33 = t32 ^ t24;
    let t34 = t23 ^ t33;
    let t35 = t27 ^ t33;
    let t36 = t24 & t35;
    let t37 = t36 ^ t34;
    let t38 = t27 ^ t36;
    let t39 = t29 & t38;
    let t40 = t25 ^ t39;

    let t41 = t40 ^ t37;
    let t42 = t29 ^ t33;
    let t43 = t29 ^ t40;
    let t44 = t33 ^ t37;
    let t45 = t42 ^ t41;
    let z0 = t44 & y15;
    let z1 = t37 & y6;
    let z2 = t33 & x7;
    let z3 = t43 & y16;
    let z4 = t40 & y1;
    let z5 = t29 & y7;
    let z6 = t42 & y11;
    let z7 = t45 & y17;
    let z8 = t41 & y10;
    let z9 = t44 & y12;
    let z10 = t37 & y3;
    let z11 = t33 & y4;
    let z12 = t43 & y13;
    let z13 = t40 & y5;
    let z14 = t29 & y2;
    let z15 = t42 & y9;
    let z16 = t45 & y14;
    let z17 = t41 & y8;

    // Bottom linear transformation + affine constant 0x63
    let t46 = z15 ^ z16;
    let t47 = z10 ^ z11;
    let t48 = z5 ^ z13;
    let t49 = z9 ^ z10;
    let t50 = z2 ^ z12;
    let t51 = z2 ^ z5;
    let t52 = z7 ^ z8;
    let t53 = z0 ^ z3;
    let t54 = z6 ^ z7;
    let t55 = z16 ^ z17;
    let t56 = z12 ^ t48;
    let t57 = t50 ^ t53;
    let t58 = z4 ^ t46;
    let t59 = z3 ^ t54;
    let t60 = t46 ^ t57;
    let t61 = z14 ^ t57;
    let t62 = t52 ^ t58;
    let t63 = t49 ^ t58;
    let t64 = z4 ^ t59;
    let t65 = t61 ^ t62;
    let t66 = z1 ^ t63;
    let s0 = t59 ^ t63;
    let s6 = t56 ^ !t62;
    let s7 = t48 ^ !t60;
    let t67 = t64 ^ t65;
    let s3 = t53 ^ t66;
    let s4 = t51 ^ t66;
    let s5 = t47 ^ t65;
    let s1 = t64 ^ !s3;
    let s2 = t55 ^ !t67;

    q[7] = s0;
    q[6] = s1;
    q[5] = s2;
    q[4] = s3;
    q[3] = s4;
    q[2] = s5;
    q[1] = s6;
    q[0] = s7;
}

#[cfg(any(not(target_arch = "riscv32"), test))]
#[inline(always)]
fn sub_bytes_words_ct(s: [u32; 4]) -> [u32; 4] {
    let bytes = words_to_bytes(s);
    let mut q = [0u16; 8];
    for (shift, &byte) in bytes.iter().enumerate() {
        let b = byte as u16;
        for bit in 0..8 {
            q[bit] |= ((b >> bit) & 1) << shift;
        }
    }

    ct_sbox_16(&mut q);

    let mut out = [0u8; 16];
    for (shift, dst) in out.iter_mut().enumerate() {
        let mut b = 0u8;
        for bit in 0..8 {
            b |= (((q[bit] >> shift) & 1) as u8) << bit;
        }
        *dst = b;
    }
    bytes_to_words(&out)
}

#[cfg(any(not(target_arch = "riscv32"), test))]
#[inline(always)]
fn sub_word_ct(word: u32) -> u32 {
    sub_bytes_words_ct([word, 0, 0, 0])[0]
}

#[cfg(any(not(target_arch = "riscv32"), test))]
#[inline(always)]
fn shift_rows_words(s: [u32; 4]) -> [u32; 4] {
    core::array::from_fn(|i| {
        (s[i] & 0x0000_00ff)
            | (s[(i + 1) & 3] & 0x0000_ff00)
            | (s[(i + 2) & 3] & 0x00ff_0000)
            | (s[(i + 3) & 3] & 0xff00_0000)
    })
}

#[cfg(any(not(target_arch = "riscv32"), test))]
#[inline(always)]
fn xtime4(x: u32) -> u32 {
    ((x & 0x7f7f_7f7f) << 1) ^ (((x & 0x8080_8080) >> 7) * 0x1b)
}

#[cfg(any(not(target_arch = "riscv32"), test))]
#[inline(always)]
fn mix_column(c: u32) -> u32 {
    let c1 = c.rotate_right(8);
    let c2 = c.rotate_right(16);
    let c3 = c.rotate_right(24);
    xtime4(c ^ c1) ^ c1 ^ c2 ^ c3
}

#[cfg(any(not(target_arch = "riscv32"), test))]
fn aes128_key_schedule_sw(rk: &mut [u32; 44], key: &[u8; 16]) {
    rk[..4].copy_from_slice(&bytes_to_words(key));

    let mut r = 0;
    while r < 10 {
        let base = r * 4;
        let t = sub_word_ct(rk[base + 3].rotate_right(8)) ^ RCON[r];
        rk[base + 4] = rk[base] ^ t;
        rk[base + 5] = rk[base + 1] ^ rk[base + 4];
        rk[base + 6] = rk[base + 2] ^ rk[base + 5];
        rk[base + 7] = rk[base + 3] ^ rk[base + 6];
        r += 1;
    }
}

#[cfg(any(not(target_arch = "riscv32"), test))]
fn aes128_encrypt_words_sw(rk: &[u32; 44], state: [u32; 4], out: &mut [u32; 4]) {
    let mut s = [
        state[0] ^ rk[0],
        state[1] ^ rk[1],
        state[2] ^ rk[2],
        state[3] ^ rk[3],
    ];

    let mut r = 1;
    while r < 10 {
        s = sub_bytes_words_ct(s);
        s = shift_rows_words(s);
        let base = r * 4;
        s[0] = mix_column(s[0]) ^ rk[base];
        s[1] = mix_column(s[1]) ^ rk[base + 1];
        s[2] = mix_column(s[2]) ^ rk[base + 2];
        s[3] = mix_column(s[3]) ^ rk[base + 3];
        r += 1;
    }

    s = sub_bytes_words_ct(s);
    s = shift_rows_words(s);
    out[0] = s[0] ^ rk[40];
    out[1] = s[1] ^ rk[41];
    out[2] = s[2] ^ rk[42];
    out[3] = s[3] ^ rk[43];
    s.zeroize();
}
