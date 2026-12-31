//! Slim hardened hardware X25519 & fail-closed SCE TRNG helpers for `bao1x-httpd`:
//! - [`PkeEphemeralX25519`]: Truly non-blocking two-phase **zero-SCERAM** (`PIR_PCORE = 0xFF`,
//!   `0x3BFF` X25519 + async `0x27FF` EDM2I, direct `PKERAM` AHB `0x4002_4000`, `MIMMCR=0`)
//!   ephemeral X25519 backend with boot-once `ECINIT`, zero `SCERAM` contention with concurrent
//!   SCE SHA-256 `combohash` (eliminating silicon bug `pke.sv:904-905`), targeted `PKE_AR = 0xFF`
//!   8 KiB `PKERAM` wipe, RFC 7748 boot KAT, RFC 7748 all-zero rejection, 40-slot async queue,
//!   64-entry volatile ephemeral keypool, and **50 ms hardware hang timeout (`F-13`)** covering
//!   both phases.
//! - `pke_clock_init` (`riscv32`): Configures PLL1 (`CGU_PLLQ` upper byte `0x2300`) and `CGU_FDPKE = 0xFF`
//!   while preserving PLL0 (`700 MHz fclk / 350 MHz aclk`).
//! - [`collect_trng_seed_512`]: **Fail-closed (`F-01`/`F-02`/`Helium #127 HIGH-3`)** hardware SCE
//!   TRNG seeder trying raw `SFR_BUF` FIRST (bypassing `lfsr129`, fixed 2-word guardband discard,
//!   full NIST SP 800-90B §4.4 health check over all 1,024 raw analog RO bits) and falling back
//!   to FIFO-5 `RNG_BUF_B` ONLY after a mandatory 16-word raw `SFR_BUF` pre-probe + saturated
//!   `sr_hlthtest_errcnt` check; returns `Err(last_sr)` on hardware fault — ZERO `rdcycle` fallback!

use bao_traits::{AsyncX25519, CryptoError, CryptoPoll, JobId};
use bao1x_zkne_sym::Aes128CtrDrbg;
use zeroize::Zeroize;

/// RFC 7748 §6.1 Test Vector 1 scalar (`k`).
pub const RFC7748_V1_SK: [u8; 32] = [
    0xa5, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d, 0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e,
    0xdd, 0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18, 0x50, 0x6a, 0x22, 0x44, 0xba, 0x44,
    0x9a, 0xc4,
];

/// RFC 7748 §6.1 Test Vector 1 peer u-coordinate (`u`).
pub const RFC7748_V1_U: [u8; 32] = [
    0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb, 0x35, 0x94, 0xc1, 0xa4, 0x24, 0xb1, 0x5f,
    0x7c, 0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b, 0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab,
    0x1c, 0x4c,
];

/// RFC 7748 §6.1 Test Vector 1 expected shared secret (`X25519(k, u)`).
pub const RFC7748_V1_EXP: [u8; 32] = [
    0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90, 0x8e, 0x94, 0xea, 0x4d, 0xf2, 0x8d, 0x08,
    0x4f, 0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7, 0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2,
    0x85, 0x52,
];

/// RFC 7748 §6.1 Test Vector 2 scalar (`k`).
pub const RFC7748_V2_SK: [u8; 32] = [
    0x4b, 0x66, 0xe9, 0xd4, 0xd1, 0xb4, 0x67, 0x3c, 0x5a, 0xd2, 0x26, 0x91, 0x95, 0x7d, 0x6a,
    0xf5, 0xc1, 0x1b, 0x64, 0x21, 0xe0, 0xea, 0x01, 0xd4, 0x2c, 0xa4, 0x16, 0x9e, 0x79, 0x18,
    0xba, 0x0d,
];

/// RFC 7748 §6.1 Test Vector 2 peer u-coordinate (`u`).
pub const RFC7748_V2_U: [u8; 32] = [
    0xe5, 0x21, 0x0f, 0x12, 0x78, 0x68, 0x11, 0xd3, 0xf4, 0xb7, 0x95, 0x9d, 0x05, 0x38, 0xae,
    0x2c, 0x31, 0xdb, 0xe7, 0x10, 0x6f, 0xc0, 0x3c, 0x3e, 0xfc, 0x4c, 0xd5, 0x49, 0xc7, 0x15,
    0xa4, 0x93,
];

/// RFC 7748 §6.1 Test Vector 2 expected shared secret (`X25519(k, u)`).
pub const RFC7748_V2_EXP: [u8; 32] = [
    0x95, 0xcb, 0xde, 0x94, 0x76, 0xe8, 0x90, 0x7d, 0x7a, 0xad, 0xe4, 0x5c, 0xb4, 0xb8, 0x73,
    0xf8, 0x8b, 0x59, 0x5a, 0x68, 0x79, 0x9f, 0xa1, 0x52, 0xe6, 0xf8, 0xf7, 0x64, 0x7a, 0xac,
    0x79, 0x57,
];

/// RFC 7748 §6.1 Diffie-Hellman Alice private scalar (`a`).
pub const RFC7748_ALICE_SK: [u8; 32] = [
    0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66,
    0x45, 0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a, 0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9,
    0x2c, 0x2a,
];

/// RFC 7748 §6.1 Diffie-Hellman Alice public key (`X25519(a, 9)`).
pub const RFC7748_ALICE_PK: [u8; 32] = [
    0x85, 0x20, 0xf0, 0x09, 0x89, 0x30, 0xa7, 0x54, 0x74, 0x8b, 0x7d, 0xdc, 0xb4, 0x3e, 0xf7,
    0x5a, 0x0d, 0xbf, 0x3a, 0x0d, 0x26, 0x38, 0x1a, 0xf4, 0xeb, 0xa4, 0xa9, 0x8e, 0xaa, 0x9b,
    0x4e, 0x6a,
];

/// RFC 7748 §6.1 Diffie-Hellman Bob private scalar (`b`).
pub const RFC7748_BOB_SK: [u8; 32] = [
    0x5d, 0xab, 0x08, 0x7e, 0x62, 0x4a, 0x8a, 0x4b, 0x79, 0xe1, 0x7f, 0x8b, 0x83, 0x80, 0x0e,
    0xe6, 0x6f, 0x3b, 0xb1, 0x29, 0x26, 0x18, 0xb6, 0xfd, 0x1c, 0x2f, 0x8b, 0x27, 0xff, 0x88,
    0xe0, 0xeb,
];

/// RFC 7748 §6.1 Diffie-Hellman Bob public key (`X25519(b, 9)`).
pub const RFC7748_BOB_PK: [u8; 32] = [
    0xde, 0x9e, 0xdb, 0x7d, 0x7b, 0x7d, 0xc1, 0xb4, 0xd3, 0x5b, 0x61, 0xc2, 0xec, 0xe4, 0x35,
    0x37, 0x3f, 0x83, 0x43, 0xc8, 0x5b, 0x78, 0x67, 0x4d, 0xad, 0xfc, 0x7e, 0x14, 0x6f, 0x88,
    0x2b, 0x4f,
];

/// RFC 7748 §6.1 Diffie-Hellman shared secret (`X25519(a, B) == X25519(b, A)`).
pub const RFC7748_DH_EXP: [u8; 32] = [
    0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1, 0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f,
    0x25, 0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33, 0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16,
    0x17, 0x42,
];

/// Baseline safe `PLL1` dividers `(q1, q2) = (3, 4)` (`2,100 MHz / 12 = 175.0 MHz`).
pub const PKE_BASELINE_DIVIDERS: (u8, u8) = (3, 4);
/// Baseline `clkpke` frequency in MHz at `2,100 MHz` shared VCO.
pub const PKE_BASELINE_MHZ: u32 = 175;
/// Safe `PLL1` frequency-scaling ladder strictly within `PKERAM`'s `<= 300 MHz` datasheet limit
/// at `2,100 MHz` shared VCO: `210.0`, `233.3`, `262.5`, and `300.0 MHz`.
pub const PKE_LADDER: &[(u8, u8)] = &[(2, 5), (3, 3), (2, 4), (1, 7)];

/// X25519 Montgomery basepoint (`u = 9`).
pub const X25519_BASEPOINT: [u8; 32] = {
    let mut b = [0u8; 32];
    b[0] = 9;
    b
};

/// RFC 6979 Appendix A.2.5 official P-256 private scalar (`d`) for 3+1-core BIO P-256 boot KAT.
pub const RFC6979_P256_KAT_D: [u8; 32] = [
    0xc9, 0xaf, 0xa9, 0xd8, 0x45, 0xba, 0x75, 0x16, 0x6b, 0x5c, 0x21, 0x57, 0x67, 0xb1, 0xd6,
    0x93, 0x4e, 0x50, 0xc3, 0xdb, 0x36, 0xe8, 0x9b, 0x12, 0x7b, 0x8a, 0x62, 0x2b, 0x12, 0x0f,
    0x67, 0x21,
];

/// RFC 6979 Appendix A.2.5 SHA-256("test") prehash digest (`z`).
pub const RFC6979_P256_KAT_Z: [u8; 32] = [
    0x9f, 0x86, 0xd0, 0x81, 0x88, 0x4c, 0x7d, 0x65, 0x9a, 0x2f, 0xea, 0xa0, 0xc5, 0x5a, 0xd0,
    0x15, 0xa3, 0xbf, 0x4f, 0x1b, 0x2b, 0x0b, 0x82, 0x2c, 0xd1, 0x5d, 0x6c, 0x15, 0xb0, 0xf0,
    0x0a, 0x08,
];

/// RFC 6979 Appendix A.2.5 expected low-S ECDSA P-256 signature (`r || s`) for ("test", SHA-256).
pub const RFC6979_P256_KAT_SIG: [u8; 64] = [
    0xf1, 0xab, 0xb0, 0x23, 0x51, 0x83, 0x51, 0xcd, 0x71, 0xd8, 0x81, 0x56, 0x7b, 0x1e, 0xa6,
    0x63, 0xed, 0x3e, 0xfc, 0xf6, 0xc5, 0x13, 0x2b, 0x35, 0x4f, 0x28, 0xd3, 0xb0, 0xb7, 0xd3,
    0x83, 0x67, 0x01, 0x9f, 0x41, 0x13, 0x74, 0x2a, 0x2b, 0x14, 0xbd, 0x25, 0x92, 0x6b, 0x49,
    0xc6, 0x49, 0x15, 0x5f, 0x26, 0x7e, 0x60, 0xd3, 0x81, 0x4b, 0x4c, 0x0c, 0xc8, 0x42, 0x50,
    0xe4, 0x6f, 0x00, 0x83,
];

/// Async X25519 queue capacity (`40` slots, unified with `MAX_HANDSHAKES` and BIO P-256).
pub const X25519_QUEUE_CAP: usize = 40;
/// Volatile ephemeral `(sk, pk)` pool depth (`64` entries to absorb 2x `c=32` bursts).
pub const PKE_POOL_CAP: usize = 64;
/// Low-pool watermark below which `dispatch_next` alternates 1 `PoolRefill` : 1 `Handshake` DH.
const PKE_LOW_POOL_WATERMARK: usize = 4;
/// Hard per-operation PKE hang timeout (`50 ms`, ~30x nominal `1.70 ms` runtime, `F-13`).
pub const PKE_OP_TIMEOUT_MS: u64 = 50;

#[cfg(any(target_arch = "riscv32", test))]
#[inline]
fn is_all_zero_ct(buf: &[u8; 32]) -> bool {
    use subtle::ConstantTimeEq;
    bool::from(buf.ct_eq(&[0u8; 32]))
}

#[inline]
fn clamp_x25519_scalar(k: &mut [u8; 32]) {
    k[0] &= 248;
    k[31] &= 127;
    k[31] |= 64;
}

/// Constant-time Montgomery domain conversion for Curve25519 u-coordinates:
/// computes `Mont(u) = (u_masked * 2^256) mod (2^255 - 19) = (u_masked * 38) mod p`
/// in 8 little-endian `u32` limbs, completely branchlessly.
///
/// Clears bit 255 of `u_le` per RFC 7748 §5 in register (zero stack copy of `u_le`,
/// skipping redundant pre-reduction per `I-3`), multiplies by `38 = 2^256 mod p`, folds bits
/// `>= 255` via `2^255 ≡ 19 (mod p)` (yielding `sum <= (2^255 - 1) + 37 * 19 = 2^255 + 702 < 2p`
/// in 256 bits), and performs a single constant-time conditional subtraction of `p`.
#[cfg_attr(not(any(target_arch = "riscv32", test)), allow(dead_code))]
#[inline]
pub(crate) fn ct_mont_u25519(u_le: &[u8; 32]) -> [u32; 8] {
    // Multiply 255-bit masked `u_le` (`<= 2^255 - 1`) by `38` into 8 LE `u32` limbs + carry (`<= 18`).
    let mut prod = [0u32; 8];
    let mut carry: u64 = 0;
    for i in 0..8 {
        let mut w = u32::from_le_bytes([
            u_le[i * 4],
            u_le[i * 4 + 1],
            u_le[i * 4 + 2],
            u_le[i * 4 + 3],
        ]);
        if i == 7 {
            // RFC 7748 §5: clear MSB bit 255 in register (`I-3`: no pre-reduction needed since
            // `sum < 2p` for all `0 <= u_masked <= 2^255 - 1`).
            w &= 0x7FFF_FFFF;
        }
        let acc = (w as u64) * 38u64 + carry;
        prod[i] = acc as u32;
        carry = acc >> 32;
    }

    // Split 261-bit `prod || carry` at bit 255:
    // `top = (u * 38) >> 255 <= 37`, `low = (u * 38) & (2^255 - 1)`.
    let top = (carry << 1) | ((prod[7] >> 31) as u64);
    prod[7] &= 0x7FFF_FFFF;

    // Fold `top * 2^255 ≡ top * 19 (mod p)`: `sum <= (2^255 - 1) + 37 * 19 = 2^255 + 702 < 2p`.
    // Fits in 256 bits (`add_carry` out of bit 255 is strictly 0).
    let mut add_carry = top * 19u64;
    for limb in &mut prod {
        let s = (*limb as u64) + add_carry;
        *limb = s as u32;
        add_carry = s >> 32;
    }

    // Single constant-time conditional subtraction of `p = 2^255 - 19`.
    let mut diff = [0u32; 8];
    let mut borrow: u64 = 0;
    for i in 0..8 {
        let p_i = match i {
            0 => 0xFFFF_FFEDu64,
            7 => 0x7FFF_FFFFu64,
            _ => 0xFFFF_FFFFu64,
        };
        let d = (prod[i] as u64).wrapping_sub(p_i).wrapping_sub(borrow);
        diff[i] = d as u32;
        borrow = (d >> 63) & 1;
    }
    // `mask = 0xFFFF_FFFF` iff `prod >= p` (`borrow == 0`), else `0x0000_0000`.
    // `I-7`: `black_box` prevents LLVM from lowering the conditional select to a secret-dependent
    // branch (`beq`/`bne`) on RV32IMAC.
    let mask = core::hint::black_box((borrow as u32).wrapping_sub(1));
    let inv_mask = core::hint::black_box(!mask);
    for i in 0..8 {
        prod[i] = (diff[i] & mask) | (prod[i] & inv_mask);
    }
    // `L-1`: Zeroize intermediate `diff` limbs derived from `u_le`.
    diff.zeroize();
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    prod
}

#[inline]
fn wipe_32(buf: &mut [u8; 32]) {
    buf.zeroize();
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[cfg(target_arch = "riscv32")]
#[inline]
fn mmio_fence() {
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    unsafe {
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
    }
}

// ---------------------------------------------------------------------------
// SCE PKE PLL1 Clock Init & Auto-Sweeping Frequency Scaling (`175 -> 300 MHz`)
// ---------------------------------------------------------------------------

/// Ensure `CGU_SEC[12] == 0` (no clock skipping) and `CGU_FDPKE == 0xFF` (full `clkpll1` rate),
/// committing via `CGU_SET = 0x32` and reading both registers back to verify.
#[cfg(target_arch = "riscv32")]
#[inline]
unsafe fn ensure_pke_cgu_unthrottled() -> Result<(), CryptoError> {
    use bao1x_boot_rt::regs::{
        CGUSET_COMMIT, SYSCTRL_SFR_CGUFDPKE, SYSCTRL_SFR_CGUSEC, SYSCTRL_SFR_CGUSET, memory_fence,
        reg_read, reg_write,
    };

    unsafe {
        let sec = reg_read(SYSCTRL_SFR_CGUSEC);
        if (sec & (1u32 << 12)) != 0 {
            reg_write(SYSCTRL_SFR_CGUSEC, sec & !(1u32 << 12));
            memory_fence();
        }
        reg_write(SYSCTRL_SFR_CGUFDPKE, 0xFF);
        memory_fence();
        reg_write(SYSCTRL_SFR_CGUSET, CGUSET_COMMIT);
        memory_fence();

        if (reg_read(SYSCTRL_SFR_CGUSEC) & (1u32 << 12)) != 0
            || (reg_read(SYSCTRL_SFR_CGUFDPKE) & 0xFF) != 0xFF
        {
            return Err(CryptoError::HardwareFault);
        }
        Ok(())
    }
}

/// Configure Baochip-1x PLL1 baseline divider `(3, 4)` (`0x2300`, divide VCO by 12 = 175 MHz),
/// clear `CGU_SEC[12]`, and set `CGU_FDPKE = 0xFF` (`CGU_SET = 0x32`) while preserving PLL0
/// (`700 MHz fclk / 350 MHz aclk`).
#[cfg(target_arch = "riscv32")]
#[inline(never)]
pub unsafe fn pke_clock_init() -> Result<(), CryptoError> {
    unsafe {
        bao1x_boot_rt::clocks::set_pke_pll1_dividers(
            PKE_BASELINE_DIVIDERS.0,
            PKE_BASELINE_DIVIDERS.1,
        )
        .map_err(|()| CryptoError::HardwareFault)?;
        ensure_pke_cgu_unthrottled()
    }
}

/// Run an `iters`-iteration RFC 7748 §6.1 stress KAT on `backend` covering:
/// - First `iters / 2` iterations: RFC 7748 Test Vector 1 & Alice-to-Bob DH (`alice_sk * bob_pk`).
/// - Second `iters - iters / 2` iterations: RFC 7748 Test Vector 2 / Bob-to-Alice DH
///   (`bob_sk * alice_pk`) AND basepoint scalar multiplication (`alice_sk * 9 == alice_pk`).
///
/// Every single operation exercises both Montgomery scalar multiplication (`PKE_FN_X25519`) and
/// modular inversion (`PKE_FN_EDM2I`), checking bit-exact output equality and ZERO `SCE_ERRFR & 0xCC`
/// hardware errors.
pub fn run_pke_stress_kat<B: PkeHwBackend>(backend: &mut B, iters: usize) -> bool {
    let half = iters / 2;
    for i in 0..half {
        let (sk, u, exp) = if (i & 1) == 0 {
            (&RFC7748_V1_SK, &RFC7748_V1_U, &RFC7748_V1_EXP)
        } else {
            (&RFC7748_ALICE_SK, &RFC7748_BOB_PK, &RFC7748_DH_EXP)
        };
        let Ok(got) = PkeEphemeralX25519::run_blocking_once(backend, sk, u) else {
            return false;
        };
        if got != *exp || backend.has_hw_error() {
            return false;
        }
    }
    for i in 0..iters.saturating_sub(half) {
        let (sk, u, exp) = if (i & 1) == 0 {
            (&RFC7748_V2_SK, &RFC7748_V2_U, &RFC7748_V2_EXP)
        } else {
            (&RFC7748_BOB_SK, &RFC7748_ALICE_PK, &RFC7748_DH_EXP)
        };
        let Ok(got) = PkeEphemeralX25519::run_blocking_once(backend, sk, u) else {
            return false;
        };
        if got != *exp || backend.has_hw_error() {
            return false;
        }
        let Ok(got_pk) =
            PkeEphemeralX25519::run_blocking_once(backend, &RFC7748_ALICE_SK, &X25519_BASEPOINT)
        else {
            return false;
        };
        if got_pk != RFC7748_ALICE_PK || backend.has_hw_error() {
            return false;
        }
    }
    true
}

#[cfg(any(target_arch = "riscv32", test))]
fn sweep_pke_clock_with<B: PkeHwBackend, FSet, FMeas, FWdt>(
    backend: &mut B,
    mut set_dividers: FSet,
    mut measure_mhz: FMeas,
    mut feed_wdt: FWdt,
) -> Result<(u32, u8, u8), CryptoError>
where
    FSet: FnMut(u8, u8) -> Result<(), CryptoError>,
    FMeas: FnMut() -> u32,
    FWdt: FnMut(),
{
    let mut best = PKE_BASELINE_DIVIDERS;

    for &(q1, q2) in PKE_LADDER {
        feed_wdt();
        let step_ok = set_dividers(q1, q2).is_ok() && run_pke_stress_kat(backend, 64);
        if step_ok {
            best = (q1, q2);
        } else {
            feed_wdt();
            set_dividers(best.0, best.1)?;
            backend.reset_and_wipe();
            // `L-3`: Force full `SCE_RESETRAM` + `ECINIT` re-latch of `opt_n0`/`PkeQ`
            // before the 16-iter revert KAT so any glitched flip-flop recovers cleanly.
            backend.force_reinit();
            if !run_pke_stress_kat(backend, 16) {
                return Err(CryptoError::HardwareFault);
            }
            break;
        }
    }

    let live_mhz = measure_mhz();
    Ok((live_mhz, best.0, best.1))
}

/// Safely auto-sweep SCE PKE `PLL1` dividers from the verified `(3, 4)` (`175 MHz`) baseline up
/// through [`PKE_LADDER`] (`210.0 -> 233.3 -> 262.5 -> 300.0 MHz`, strictly `<= 300 MHz` `PKERAM`
/// datasheet ceiling), validating each step with a 64-iteration RFC 7748 stress KAT.
///
/// On any `set_pke_pll1_dividers` error, CGU verification error, `SCE_ERRFR & 0xCC` fault, or
/// bit-exact KAT mismatch, immediately reverts to the last passing divider pair `best`, calls
/// `backend.reset_and_wipe()`, re-verifies 16 RFC 7748 KAT iterations at `best` (failing closed
/// with `Err(CryptoError::HardwareFault)` if revert or revert KAT fails per `MED-1`), and stops.
///
/// Returns `Ok((live_mhz, best_q1, best_q2))` using live `CGU_FSFREQ0` hardware telemetry (`0` if
/// freqmeter readback is unavailable per `LOW-3`).
///
/// # Safety
/// Must be called in M-mode during boot strictly BEFORE USB-HS bring-up, `init_sce_sha256_hw()`,
/// `warm_pool()`, and `init_p256_signer()` so `PLL1` relocks never drop `clktop` mid-enumeration
/// (`MED-2`) and `reset_and_wipe()` never touches `HASHRAM` or concurrent crypto/USB state.
#[inline(never)]
pub unsafe fn pke_clock_sweep_max_stable(
    backend: &mut MmioPkeBackend,
) -> Result<(u32, u8, u8), CryptoError> {
    #[cfg(target_arch = "riscv32")]
    {
        sweep_pke_clock_with(
            backend,
            |q1, q2| unsafe {
                bao1x_boot_rt::clocks::set_pke_pll1_dividers(q1, q2)
                    .map_err(|()| CryptoError::HardwareFault)?;
                ensure_pke_cgu_unthrottled()
            },
            || bao1x_boot_rt::clocks::measure_pke_freq_hz().unwrap_or(0) / 1_000_000,
            bao1x_boot_rt::wdt_feed,
        )
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        let _ = backend;
        Ok((PKE_BASELINE_MHZ, PKE_BASELINE_DIVIDERS.0, PKE_BASELINE_DIVIDERS.1))
    }
}

// ---------------------------------------------------------------------------
// Non-Blocking Hardware SCE PKE X25519 Backend (`PKE_FN_X25519`, `MIMMCR=0`)
// ---------------------------------------------------------------------------

/// Low-level non-blocking hardware abstraction for SCE PKE `PKE_FN_X25519`.
pub trait PkeHwBackend {
    fn start_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<(), CryptoError>;
    fn is_done(&mut self) -> bool;
    /// Whether this backend runs `PKE_FN_EDM2I` as a separate asynchronous phase
    /// (`start_finish_m2i()` -> wait `is_done()` -> `finish_x25519()`).
    fn needs_async_m2i(&self) -> bool {
        false
    }
    /// Phase 2 kick: kick `EDM2I` (`PIR_PCORE = 0xFF`, `0x27FF`) non-blockingly directly on the
    /// in-place `(X2, Z2)` result in `PKERAM_Q0X` / `PKERAM_Q0Z` (ZERO `SCERAM` / SDMA traffic,
    /// `0 us` CPU spin).
    fn start_finish_m2i(&mut self) -> Result<(), CryptoError> {
        Ok(())
    }
    fn finish_x25519(&mut self) -> Result<[u8; 32], CryptoError>;
    /// Reset PKE control state and wipe `PKERAM` (or fallback SCE reset) after a stalled op (`F-13`).
    fn reset_and_wipe(&mut self);
    /// Force full re-initialization (`SCE_RESETRAM` + `ECINIT` to re-latch `opt_n0`/`PkeQ`) on
    /// the next operation, e.g. after reverting from an unstable PLL1 frequency step (`L-3`).
    fn force_reinit(&mut self) {}
    /// Return `true` if hardware reports any sticky PKE/SCERAM error (`SCE_ERRFR & 0xCC`).
    fn has_hw_error(&self) -> bool {
        false
    }
}

/// Bare-metal Baochip-1x MMIO implementation of zero-SCERAM non-blocking SCE PKE X25519
/// (`PIR_PCORE = 0xFF` + direct `PKERAM` AHB `0x4002_4000`, Wave 6C).
#[derive(Debug)]
pub struct MmioPkeBackend {
    initialized: bool,
}

impl MmioPkeBackend {
    /// # Safety
    /// Caller must hold exclusive M-mode ownership of SCE PKE (`0x4002_4000..0x4002_6000`,
    /// `0x4002_8000..0x4002_D000`).
    pub const unsafe fn new() -> Self {
        Self { initialized: false }
    }
}

#[cfg(target_arch = "riscv32")]
mod mmio_pke {
    use super::*;
    use core::ptr::{read_volatile, write_volatile};

    const SCE_BASE: usize = 0x4002_0000;
    const PKERAM_BASE: usize = 0x4002_4000;
    const SCE_CTRL_BASE: usize = 0x4002_8000;
    const SCE_PKE_BASE: usize = 0x4002_C000;

    const SCE_SCEMODE: usize = SCE_CTRL_BASE + 0x00;
    const SCE_SUBCLKEN: usize = SCE_CTRL_BASE + 0x04;
    const SCE_BUSYSR: usize = SCE_CTRL_BASE + 0x10;
    const SCE_ERRFR: usize = SCE_CTRL_BASE + 0x18;
    const SCE_RESETRAM: usize = SCE_CTRL_BASE + 0x1C;
    const SCE_FIFOEN: usize = SCE_CTRL_BASE + 0x30;

    const SCE_BUSY_PKE: u32 = 1 << 2;
    const SCE_BUSY_RAMCLR: u32 = 1 << 8;
    const SCE_RESETRAM_CTRL: u32 = 0x5A;
    const SCE_RESETRAM_CLEAR: u32 = 0xA5;

    const PKE_AR_START: u32 = 0x5A;
    const PKE_AR_RAMCLR: u32 = 0xFF;
    // `CRIT-1` (OneQuota Neon #4 RTL proof: `pke.sv:302`, `sce.sv:249`):
    // `PKE_FR[4:0]` = `{chnlx_done, chnli_done, chnlo_done, pcore_done, mfsm_done}` — bits `[4:1]`
    // are normal stage-completion flags, NOT error bits! Actual PKE/SCERAM errors live in
    // `SCE_ERRFR` (`0x4002_8018`): bits `[7:6]` SCERAM error + bits `[3:2]` PKE error = `0xCC`
    // (preserving `combohash` bits `[5:4]`).
    const PKE_FR_MFSM_DONE: u32 = 0x01;
    const PKE_FR_CLEAR_ALL: u32 = 0x1F;
    // `L-2`: Split PKE-only errors `[3:2]` (`0x0C`) from shared SCERAM errors `[7:6]` (`0xC0`)
    // so steady-state `pke_kick()` clears only `0x0C` without swallowing unread `0xC0` errors.
    const SCE_ERR_PKE_ONLY_MASK: u32 = 0x0C;
    const SCE_ERR_SCERAM_MASK: u32 = 0xC0;
    const SCE_ERR_PKE_MASK: u32 = SCE_ERR_SCERAM_MASK | SCE_ERR_PKE_ONLY_MASK;

    const PKE_CRFUNC: usize = SCE_PKE_BASE + 0x00;
    const PKE_AR: usize = SCE_PKE_BASE + 0x04;
    const PKE_SRMFSM: usize = SCE_PKE_BASE + 0x08;
    const PKE_SRMFSM_MODINVRDY: u32 = 1 << 8;
    const PKE_FR: usize = SCE_PKE_BASE + 0x0C;
    const PKE_OPTNW: usize = SCE_PKE_BASE + 0x10;
    const PKE_OPTEW: usize = SCE_PKE_BASE + 0x14;
    const PKE_OPTRW: usize = SCE_PKE_BASE + 0x18;
    const PKE_OPTLTX: usize = SCE_PKE_BASE + 0x1C;
    const PKE_OPTMASK: usize = SCE_PKE_BASE + 0x20;
    const PKE_MIMMCR: usize = SCE_PKE_BASE + 0x24;
    const PKE_PCON: usize = SCE_PKE_BASE + 0x30;

    /// `SCERAM` segment `PCON` (`0x4002_0800`), used ONLY ONCE at boot for `ECINIT`
    /// (while `combohash` is strictly idle) to latch `opt_n0` and `PkeQ` in hardware.
    const PKE_SEG_PCON: usize = SCE_BASE + 0x0800;

    /// Direct `PKERAM` AHB segment addresses (`0x4002_4000`, 32-bit aligned `wr32`/`rd32` ONLY).
    /// Every slot MUST write 10 `u32` words (8 payload words + 2 zero words `+8`/`+9`) because
    /// `BasicLen = 5` 64-bit words when `ModMulEn == 0` (RTL-verified by Helium #28).
    const PKERAM_Q0X: usize = PKERAM_BASE + 0x0000; // Bank 0, 0x000: Mont(u) in; X2 -> final out
    const PKERAM_Q0Z: usize = PKERAM_BASE + 0x0090; // Bank 0, 0x024: Z2 (in-place X25519 -> EDM2I)
    const PKERAM_A: usize = PKERAM_BASE + 0x00D8; // Bank 0, 0x036: Mont(a24) = 0x0046_8BA6
    const PKERAM_P: usize = PKERAM_BASE + 0x0120; // Bank 0, 0x048: p = 2^255 - 19
    const PKERAM_K: usize = PKERAM_BASE + 0x0168; // Bank 0, 0x05A: clamped private scalar k
    const PKERAM_H: usize = PKERAM_BASE + 0x10D8; // Bank 1, 0x436: H = R^2 mod p = 0x0000_05A4
    const PKERAM_PT: usize = PKERAM_BASE + 0x1120; // Bank 1, 0x448: p = 2^255 - 19 (Bank 1 copy)
    const PKERAM_CON1: usize = PKERAM_BASE + 0x11B0; // Bank 1, 0x46C: 1

    /// Boot-once `PIR_ECINIT` (`0x01`) to latch `opt_n0` and `PkeQ`.
    const PKE_FN_ECINIT: u32 = 0x01;
    /// `PIR_PCORE = 0xFF` (`[7:0]`) + `X25519 = 0x3B` (`[15:8]`): ZERO `SCERAM` traffic!
    const PKE_CRFUNC_PCORE_X25519: u32 = 0x3BFF;
    /// `PIR_PCORE = 0xFF` (`[7:0]`) + `EDM2I = 0x27` (`[15:8]`): ZERO `SCERAM` traffic!
    const PKE_CRFUNC_PCORE_EDM2I: u32 = 0x27FF;

    /// Curve25519 prime `p = 2^255 - 19` in 8 little-endian `u32` words.
    const X25519_P: [u32; 8] = [
        0xFFFF_FFED,
        0xFFFF_FFFF,
        0xFFFF_FFFF,
        0xFFFF_FFFF,
        0xFFFF_FFFF,
        0xFFFF_FFFF,
        0xFFFF_FFFF,
        0x7FFF_FFFF,
    ];
    /// `Mont(a24) = (121665 * 2^256) mod (2^255 - 19) = 121665 * 38 = 0x0046_8BA6`.
    const X25519_MONT_A24: u32 = 0x0046_8BA6;
    /// `H = R^2 mod p = (2^256)^2 mod (2^255 - 19) = 38^2 = 1444 = 0x0000_05A4`.
    const X25519_MONT_H: u32 = 0x0000_05A4;

    const FAST_POLL_LIMIT: u32 = 2_000_000;

    #[inline(always)]
    unsafe fn rd32(addr: usize) -> u32 {
        unsafe { read_volatile(addr as *const u32) }
    }

    #[inline(always)]
    unsafe fn wr32(addr: usize, val: u32) {
        unsafe { write_volatile(addr as *mut u32, val) };
    }

    #[inline]
    unsafe fn wr_pkeram_slot8(base: usize, words: &[u32; 8]) {
        unsafe {
            for (i, &w) in words.iter().enumerate() {
                wr32(base + i * 4, w);
            }
            // `BasicLen = 5` 64-bit words when `ModMulEn == 0` -> must zero words `+8` and `+9`.
            wr32(base + 8 * 4, 0);
            wr32(base + 9 * 4, 0);
        }
    }

    #[inline]
    unsafe fn wr_pkeram_slot1(base: usize, word0: u32) {
        unsafe {
            wr32(base, word0);
            for i in 1..10 {
                wr32(base + i * 4, 0);
            }
        }
    }

    unsafe fn wait_ramclr() -> Result<(), CryptoError> {
        for _ in 0..FAST_POLL_LIMIT {
            if (unsafe { rd32(SCE_BUSYSR) } & SCE_BUSY_RAMCLR) == 0 {
                return Ok(());
            }
        }
        Err(CryptoError::HardwareFault)
    }

    unsafe fn wait_pke_busy() -> Result<(), CryptoError> {
        for _ in 0..FAST_POLL_LIMIT {
            if (unsafe { rd32(SCE_BUSYSR) } & SCE_BUSY_PKE) == 0 {
                return Ok(());
            }
        }
        Err(CryptoError::HardwareFault)
    }

    /// Out-of-line cold error handler for `SCE_ERRFR` PKE (`[3:2]`) / SCERAM (`[7:6]`) faults.
    /// Invalidates `combohash` on SCERAM fault and ALWAYS preserves `SCE_ERRFR[3:2]`
    /// (`RA13-MED-1` / `Helium #108 LOW-01`) so `reset_and_wipe()` observes `pke_err == true`
    /// and forces full `pke_sce_prepare()` + `ECINIT` re-init.
    #[cold]
    #[inline(never)]
    unsafe fn handle_pke_err(err: u32, clear_fr: bool) -> CryptoError {
        unsafe {
            if (err & SCE_ERR_SCERAM_MASK) != 0 {
                bao1x_zkne_sym::sce_sha256::invalidate_sce_sha256();
            }
            if clear_fr {
                wr32(PKE_FR, PKE_FR_CLEAR_ALL);
            }
            mmio_fence();
            CryptoError::HardwareFault
        }
    }

    #[inline]
    unsafe fn check_pke_err(clear_fr_on_err: bool) -> Result<(), CryptoError> {
        unsafe {
            let err = rd32(SCE_ERRFR) & SCE_ERR_PKE_MASK;
            if err != 0 {
                return Err(handle_pke_err(err, clear_fr_on_err));
            }
            Ok(())
        }
    }

    /// Verify current PKE phase completed (`PKE_FR_MFSM_DONE == 1`, zero `SCE_ERRFR` faults),
    /// clear `PKE_FR`, wait for `SCE_BUSY_PKE == 0`, confirm `SCE_SCEMODE == 0`, and re-check
    /// `SCE_ERRFR` before direct `PKERAM` AHB access.
    unsafe fn check_phase_done_and_idle() -> Result<(), CryptoError> {
        unsafe {
            let err = rd32(SCE_ERRFR) & SCE_ERR_PKE_MASK;
            let fr = rd32(PKE_FR);
            if err != 0 || (fr & PKE_FR_MFSM_DONE) == 0 {
                return Err(handle_pke_err(err, true));
            }
            wr32(PKE_FR, PKE_FR_CLEAR_ALL);
            mmio_fence();
            // Guarantee `SCE_BUSY_PKE == 0` (`pcore_en == 0`, `clkram == clksce`, `sfrlock == 0`)
            // and `SCE_SCEMODE == 0` (`pkeahbslock == 0`) before direct `PKERAM` AHB access.
            wait_pke_busy()?;
            if rd32(SCE_SCEMODE) != 0 {
                return Err(CryptoError::HardwareFault);
            }
            check_pke_err(true)
        }
    }

    /// Targeted zero-SCERAM PKE-only scrub (Wave 6C):
    /// Kicks `PKE_AR = 0xFF` (`ramclrar`, wipes ALL 8 KiB of `PKERAM` `m0`+`m1` in 512 synchronous
    /// `clksce` cycles while preserving `opt_n0`/`PkeQ` from boot-once `ECINIT` and touching ZERO
    /// `SCERAM` / `HASHRAM` so concurrent SCE SHA-256 `combohash` has 0% contention!).
    unsafe fn scrub_pke_ram() -> Result<(), CryptoError> {
        unsafe {
            mmio_fence();
            wr32(PKE_AR, PKE_AR_RAMCLR);
            mmio_fence();
            // `I-1`: While PKE is idle (`pcore_en == 0`), `PKERAM` is clocked synchronously by
            // `clkram = clksce` (`pke.sv:842,1515`), taking 2 `clksce` cycles from `PKE_AR = 0xFF`
            // (`ramclrar`) to raise `ramclrbusy0/1` (`SCE_BUSYSR[2]`). 3x dummy `PKE_FR` APB reads
            // guarantee `ramclrbusy` has asserted before `wait_pke_busy()` polls for completion.
            let _ = rd32(PKE_FR);
            let _ = rd32(PKE_FR);
            let _ = rd32(PKE_FR);
            wait_pke_busy()?;
            wr32(PKE_FR, PKE_FR_CLEAR_ALL);
            mmio_fence();
            check_pke_err(false)
        }
    }

    unsafe fn pke_sce_prepare() -> Result<(), CryptoError> {
        unsafe {
            // `LOW-7`: Always invalidate SCE combohash before any `SCE_RESETRAM` write
            // so private `HASHRAM` is never used after a global SCE reset.
            bao1x_zkne_sym::sce_sha256::invalidate_sce_sha256();
            let fifo = rd32(SCE_FIFOEN);
            wr32(SCE_SCEMODE, 0);
            wr32(SCE_SUBCLKEN, 0x1F);
            mmio_fence();

            wr32(SCE_RESETRAM, SCE_RESETRAM_CTRL);
            mmio_fence();
            // `M-2`: `SCE_RESETRAM = 0x5A` holds `sceresetn` low for 16 `clksce` cycles
            // (`sce.sv:310`), then `sce_sec` shifts `initregs` for 4 cycles before pulsing
            // `sceramclr` (`sce_sec.sv:85-87`) and asserting `SCE_BUSY_RAMCLR`. Spin for a
            // bounded 64-read window until `SCE_BUSY_RAMCLR` asserts before calling `wait_ramclr()`.
            for _ in 0..64u32 {
                if (rd32(SCE_BUSYSR) & SCE_BUSY_RAMCLR) != 0 {
                    break;
                }
            }
            wait_ramclr()?;

            wr32(SCE_SCEMODE, 0);
            wr32(SCE_SUBCLKEN, 0x1F);
            wr32(SCE_FIFOEN, fifo);
            mmio_fence();

            wr32(SCE_RESETRAM, SCE_RESETRAM_CLEAR);
            mmio_fence();
            // `M-2`: 4 dummy `SCE_BUSYSR` reads guarantee `ar_clrram` -> `ramclren` asserts
            // `SCE_BUSY_RAMCLR` before `wait_ramclr()` polls for completion.
            for _ in 0..4 {
                let _ = rd32(SCE_BUSYSR);
            }
            wait_ramclr()?;
            // `B1-MED-3`: W1C-clear both PKE (`[3:2]`) and SCERAM (`[7:6]`) error bits (`0xCC`)
            // after global `SCE_RESETRAM` recovery succeeds (`invalidate_sce_sha256()` already
            // ran above) so a sticky `0xC0` SCERAM fault cannot permanently wedge PKE.
            // Steady-state `pke_kick()` continues clearing ONLY `0x0C` (`SCE_ERR_PKE_ONLY_MASK`).
            wr32(SCE_ERRFR, SCE_ERR_PKE_MASK);
            mmio_fence();
            Ok(())
        }
    }

    #[inline]
    unsafe fn pke_kick(func: u32) {
        unsafe {
            // Preserve both `[15:8]` (`PCORE` sub-instruction) and `[7:0]` (`PIR`, e.g. `0xFF`).
            wr32(PKE_CRFUNC, func & 0xFFFF);
            wr32(PKE_FR, PKE_FR_CLEAR_ALL);
            // `L-2`: Clear ONLY PKE-owned bits `[3:2]` (`0x0C`) on steady-state kick so unread
            // `[7:6]` SCERAM errors (`0xC0`) are never silently swallowed.
            wr32(SCE_ERRFR, SCE_ERR_PKE_ONLY_MASK);
            mmio_fence();
            wr32(PKE_AR, PKE_AR_START);
            mmio_fence();
        }
    }

    unsafe fn pke_run_fast(func: u32) -> Result<(), CryptoError> {
        unsafe {
            pke_kick(func);
            for _ in 0..FAST_POLL_LIMIT {
                check_pke_err(true)?;
                let fr = rd32(PKE_FR);
                if (fr & PKE_FR_MFSM_DONE) != 0 {
                    wr32(PKE_FR, PKE_FR_CLEAR_ALL);
                    mmio_fence();
                    wait_pke_busy()?;
                    check_pke_err(false)?;
                    return Ok(());
                }
            }
            Err(CryptoError::HardwareFault)
        }
    }

    /// Boot-once `ECINIT` (strictly while `combohash` is idle — at boot or after a hung-PKE reset):
    /// resets SCE once, stages `p = 2^255 - 19` in `PKE_SEG_PCON` (`0x4002_0800`), runs
    /// `ECINIT` (`0x01`) ONCE with `PKE_OPTMASK = 1` (skipping redundant `EccHCal` per `I-2`) to
    /// latch `opt_n0` and `PkeQ` in hardware, unconditionally zeros `PKE_SEG_PCON`, and runs
    /// `scrub_pke_ram()` (`PKE_AR = 0xFF` wipes only `PKERAM` `m0`/`m1` while keeping `opt_n0` and
    /// `PkeQ` latched forever!).
    #[cold]
    #[inline(never)]
    unsafe fn pke_boot_init() -> Result<(), CryptoError> {
        unsafe {
            pke_sce_prepare()?;
            if (rd32(SCE_BUSYSR) & SCE_BUSY_PKE) != 0 || rd32(SCE_SCEMODE) != 0 {
                return Err(CryptoError::HardwareFault);
            }
            for (i, &w) in X25519_P.iter().enumerate() {
                wr32(PKE_SEG_PCON + i * 4, w);
            }
            wr32(PKE_OPTNW, 255);
            wr32(PKE_OPTEW, 255);
            wr32(PKE_OPTRW, 0);
            wr32(PKE_OPTLTX, 0);
            // `I-2`: `opt_inithcal = ~opt_mask[0]` (`pke.sv:347,403-409`) — setting bit 0 skips
            // redundant `EccHCal` (whose `PKERAM_H` output is immediately wiped below) while still
            // executing `MFSM_LD_P` (`opt_n0`) and `MFSM_J0` (`PkeQ`).
            wr32(PKE_OPTMASK, 1);
            wr32(PKE_MIMMCR, 0);
            wr32(PKE_PCON, 0);
            mmio_fence();

            let ecinit_res = pke_run_fast(PKE_FN_ECINIT);
            // `I-2`: Always scrub `PKE_SEG_PCON` even on early `ECINIT` error.
            for i in 0..8 {
                wr32(PKE_SEG_PCON + i * 4, 0);
            }
            mmio_fence();
            ecinit_res?;
            scrub_pke_ram()
        }
    }

    impl PkeHwBackend for MmioPkeBackend {
        fn start_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<(), CryptoError> {
            let mut mont_u = ct_mont_u25519(peer_pk);

            let res = unsafe {
                let step = (|| -> Result<(), CryptoError> {
                    // Wave 6C: run boot-once `pke_sce_prepare()` + `ECINIT` to latch `opt_n0`/`PkeQ`.
                    if !self.initialized {
                        pke_boot_init()?;
                        self.initialized = true;
                    }
                    // Fail closed if PKE is busy or `SCE_SCEMODE != 0` (`pkeahbslock` could be set).
                    if (rd32(SCE_BUSYSR) & SCE_BUSY_PKE) != 0 || rd32(SCE_SCEMODE) != 0 {
                        return Err(CryptoError::HardwareFault);
                    }
                    // `L-2`: Fail closed on any sticky PKE (`[3:2]`) or SCERAM (`[7:6]`) error
                    // BEFORE `pke_kick()` clears `[3:2]`, invalidating `combohash` on SCERAM fault.
                    check_pke_err(false)?;

                    // Clamped X25519 scalar always has bit 254 = 1, bit 255 = 0 -> exact 255 bits.
                    wr32(PKE_MIMMCR, 0);
                    wr32(PKE_OPTMASK, 0);
                    wr32(PKE_OPTLTX, 0);
                    wr32(PKE_OPTNW, 255);
                    wr32(PKE_OPTEW, 255);
                    wr32(PKE_OPTRW, 0);

                    // Stage the 5 Curve25519 constant slots + clamped `k` + `Mont(u)` directly
                    // into `PKERAM` AHB (`0x4002_4000`, 10 words each, ZERO `SCERAM` writes!).
                    wr_pkeram_slot1(PKERAM_A, X25519_MONT_A24);
                    wr_pkeram_slot8(PKERAM_P, &X25519_P);
                    wr_pkeram_slot1(PKERAM_H, X25519_MONT_H);
                    wr_pkeram_slot8(PKERAM_PT, &X25519_P);
                    wr_pkeram_slot1(PKERAM_CON1, 1);

                    // Clamp private scalar `sk` in registers while writing `PKERAM_K`
                    // (RFC 7748 §5: `k[0] &= 248`, `k[31] = (k[31] & 127) | 64`; zero stack copies).
                    for i in 0..8 {
                        let mut w = u32::from_le_bytes([
                            sk[i * 4],
                            sk[i * 4 + 1],
                            sk[i * 4 + 2],
                            sk[i * 4 + 3],
                        ]);
                        if i == 0 {
                            w &= !7u32;
                        } else if i == 7 {
                            w = (w & 0x7FFF_FFFF) | 0x4000_0000;
                        }
                        wr32(PKERAM_K + i * 4, w);
                    }
                    wr32(PKERAM_K + 8 * 4, 0);
                    wr32(PKERAM_K + 9 * 4, 0);
                    wr_pkeram_slot8(PKERAM_Q0X, &mont_u);

                    mmio_fence();
                    pke_kick(PKE_CRFUNC_PCORE_X25519);
                    Ok(())
                })();
                // `CRYPTO-03` / `XAUD-W4A-L02`: always scrub/reset PKE on any early error return!
                if step.is_err() {
                    self.reset_and_wipe();
                }
                step
            };

            mont_u.zeroize();
            core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
            res
        }

        #[inline]
        fn is_done(&mut self) -> bool {
            // `CRIT-1`: Wake strictly on `PKE_FR[0]` (`mfsm_done`) OR actual `SCE_ERRFR` PKE/SCERAM error bits.
            unsafe {
                (rd32(PKE_FR) & PKE_FR_MFSM_DONE) != 0 || (rd32(SCE_ERRFR) & SCE_ERR_PKE_MASK) != 0
            }
        }

        #[inline]
        fn needs_async_m2i(&self) -> bool {
            true
        }

        fn start_finish_m2i(&mut self) -> Result<(), CryptoError> {
            unsafe {
                let step = (|| -> Result<(), CryptoError> {
                    check_phase_done_and_idle()?;

                    // `M-1` / `INFO-1`: Check all 10 `u32` words (`0..10`, `BasicLen = 5` 64-bit
                    // words) of `PKERAM_Q0Z` (`0x4002_4090`) BEFORE kicking `EDM2I`!
                    // Low-order RFC 7748 inputs yield `Z2 == 0` across all 10 words, which
                    // otherwise causes a 32,768-iter 6-10.3 ms `ModInv` DoS spin and bogus
                    // non-zero `MI_Y2` output; reading words `8..10` also catches carry/upper-word
                    // corruption and triggers parity/ECC checks on the full 320-bit slot.
                    let mut z2_acc = 0u32;
                    for i in 0..10 {
                        z2_acc |= rd32(PKERAM_Q0Z + i * 4);
                    }
                    mmio_fence();
                    check_pke_err(true)?;
                    if z2_acc == 0 {
                        scrub_pke_ram()?;
                        return Err(CryptoError::InvalidInput);
                    }

                    // ZERO `pob_to_pib` SDMA: `(X2, Z2)` are already in-place in
                    // `PKERAM_Q0X` / `PKERAM_Q0Z` for `EDM2I`!
                    pke_kick(PKE_CRFUNC_PCORE_EDM2I);
                    Ok(())
                })();
                // `CRYPTO-03`: unconditionally reset and wipe on any MMIO failure
                // (`InvalidInput` already scrubbed `PKERAM` via `scrub_pke_ram()` above).
                match step {
                    Ok(()) => Ok(()),
                    Err(CryptoError::InvalidInput) => Err(CryptoError::InvalidInput),
                    Err(e) => {
                        self.reset_and_wipe();
                        Err(e)
                    }
                }
            }
        }

        fn finish_x25519(&mut self) -> Result<[u8; 32], CryptoError> {
            unsafe {
                let mut res = (|| -> Result<[u8; 32], CryptoError> {
                    check_phase_done_and_idle()?;
                    // `M-1`: Verify `PKE_SRMFSM[8]` (`ModInvRdy`) == 1 (`pke.sv:301`,
                    // `PkeCtrl.sv:2138-2140`), proving `EDM2I` succeeded in inverting `Z2 mod p`;
                    // outer epilogue unconditionally runs `scrub_pke_ram()`.
                    if (rd32(PKE_SRMFSM) & PKE_SRMFSM_MODINVRDY) == 0 {
                        return Err(CryptoError::InvalidInput);
                    }

                    let mut out = [0u8; 32];
                    for i in 0..8 {
                        let w = rd32(PKERAM_Q0X + i * 4);
                        out[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
                    }
                    mmio_fence();

                    // `LOW-R2-2`: re-check `SCE_ERRFR` after reading `PKERAM_Q0X` to catch any
                    // late-latching hardware error before returning output!
                    if let Err(e) = check_pke_err(true) {
                        wipe_32(&mut out);
                        return Err(e);
                    }

                    if is_all_zero_ct(&out) {
                        Err(CryptoError::InvalidInput)
                    } else {
                        Ok(out)
                    }
                })();

                // Wave 6C / `LOW-2` / `RA13-MED-1`: on any `HardwareFault`, busy PKE, or non-zero
                // `SCE_SCEMODE`, force full `reset_and_wipe()` directly instead of `scrub_pke_ram()`.
                // Otherwise unconditionally scrub ALL 8 KiB of `PKERAM` (`m0`+`m1`) via
                // `PKE_AR = 0xFF` (`ramclrar`, preserves `opt_n0`/`PkeQ`, touches ZERO `SCERAM`!).
                if matches!(res, Err(CryptoError::HardwareFault))
                    || (rd32(SCE_BUSYSR) & SCE_BUSY_PKE) != 0
                    || rd32(SCE_SCEMODE) != 0
                {
                    if let Ok(ref mut out) = res {
                        wipe_32(out);
                    }
                    self.reset_and_wipe();
                    return Err(CryptoError::HardwareFault);
                }
                if let Err(scrub_err) = scrub_pke_ram() {
                    if let Ok(ref mut out) = res {
                        wipe_32(out);
                    }
                    self.reset_and_wipe();
                    return Err(scrub_err);
                }
                res
            }
        }

        fn reset_and_wipe(&mut self) {
            unsafe {
                // `LOW-1`: Capture BOTH SCERAM (`[7:6]`) and PKE (`[3:2]`) error bits BEFORE
                // clearing `0x0C` so PKE parity/RAM faults always force full `ECINIT` re-init.
                let err_raw = rd32(SCE_ERRFR);
                let sceram_err = (err_raw & SCE_ERR_SCERAM_MASK) != 0;
                let pke_err = (err_raw & SCE_ERR_PKE_ONLY_MASK) != 0;
                wr32(PKE_FR, PKE_FR_CLEAR_ALL);
                // `L-2`: Clear ONLY PKE-owned bits `[3:2]` (`0x0C`); if `[7:6]` SCERAM error or
                // `[3:2]` PKE error is latched, fall through to full `invalidate_sce_sha256()` +
                // `pke_sce_prepare()`.
                wr32(SCE_ERRFR, SCE_ERR_PKE_ONLY_MASK);
                mmio_fence();
                // `XAUD-W5D-M01` / Wave 6C / `LOW-1`: When PKE is idle (`SCE_BUSY_PKE == 0`) and
                // neither `SCERAM` nor `PKE` error is latched, use targeted zero-SCERAM
                // `scrub_pke_ram()` (`PKE_AR = 0xFF`) so concurrent `combohash` `HASHRAM` stays
                // intact and `opt_n0`/`PkeQ` remain latched! Fall back to global `pke_sce_prepare()`
                // (`SCE_RESETRAM`) on a hung PKE engine or `SCERAM`/`PKE` fault, clearing
                // `self.initialized` so `ECINIT` re-runs.
                if !sceram_err
                    && !pke_err
                    && rd32(SCE_SCEMODE) == 0
                    && (rd32(SCE_BUSYSR) & SCE_BUSY_PKE) == 0
                    && scrub_pke_ram().is_ok()
                {
                    return;
                }
                bao1x_zkne_sym::sce_sha256::invalidate_sce_sha256();
                self.initialized = false;
                if pke_sce_prepare().is_ok() {
                    // `Helium #108 MED-01`: `SCE_RESETRAM = 0xA5` clears `SCERAM` only, NOT 8 KiB
                    // `PKERAM`; best-effort wipe `PKERAM` after fault recovery without gating boot.
                    let _ = scrub_pke_ram();
                }
            }
        }

        #[inline]
        fn force_reinit(&mut self) {
            self.initialized = false;
        }

        #[inline]
        fn has_hw_error(&self) -> bool {
            unsafe { (rd32(SCE_ERRFR) & SCE_ERR_PKE_MASK) != 0 }
        }
    }
}

#[cfg(not(target_arch = "riscv32"))]
impl PkeHwBackend for MmioPkeBackend {
    fn start_x25519(&mut self, _sk: &[u8; 32], _peer_pk: &[u8; 32]) -> Result<(), CryptoError> {
        let _ = self.initialized;
        Err(CryptoError::HardwareFault)
    }
    fn is_done(&mut self) -> bool {
        false
    }
    fn needs_async_m2i(&self) -> bool {
        true
    }
    fn start_finish_m2i(&mut self) -> Result<(), CryptoError> {
        Err(CryptoError::HardwareFault)
    }
    fn finish_x25519(&mut self) -> Result<[u8; 32], CryptoError> {
        Err(CryptoError::HardwareFault)
    }
    fn reset_and_wipe(&mut self) {
        self.initialized = false;
    }
    fn force_reinit(&mut self) {
        self.initialized = false;
    }
}

// ---------------------------------------------------------------------------
// Truly Non-Blocking `PkeEphemeralX25519<B>` State Machine (With 50ms Timeout)
// ---------------------------------------------------------------------------

const _: () = {
    assert!(X25519_QUEUE_CAP < 64);
    assert!(X25519_QUEUE_CAP <= u8::MAX as usize);
    assert!(PKE_POOL_CAP <= u8::MAX as usize);
};

/// Bitmask with bits `0..X25519_QUEUE_CAP` set (`0x0000_00FF_FFFF_FFFF` for 40 slots).
const X25519_EMPTY_MASK_ALL: u64 = (1u64 << X25519_QUEUE_CAP) - 1;

/// `Neon #41 Q2 Rank 5`: Encode `slot_idx` (`0..X25519_QUEUE_CAP < 64`) into the low 6 bits of
/// `JobId` with a non-zero 26-bit sequence counter in bits `[31:6]` for O(1) poll/cancel lookup.
const JOB_SLOT_BITS: u32 = 6;
const JOB_SLOT_MASK: u32 = (1u32 << JOB_SLOT_BITS) - 1;
const JOB_SEQ_MASK: u32 = (1u32 << (32 - JOB_SLOT_BITS)) - 1;

#[derive(Clone, Copy)]
enum PkeSlotState {
    Empty,
    Queued {
        sk: [u8; 32],
        peer_pk: [u8; 32],
    },
    Running,
    Completed(Result<[u8; 32], CryptoError>),
    CancelledRunning,
}

/// Compact `72 B` job slot (down from `104 B`, `-1,280 B` `.bss` on 40 slots):
/// overlaps mutually exclusive `Queued { sk, peer_pk }` inputs and `Completed(ss)` outputs,
/// volatile-zeroizing `sk`/`peer_pk` in place BEFORE overwriting `state`.
#[derive(Clone, Copy)]
struct PkeJobSlot {
    id: JobId,
    state: PkeSlotState,
}

impl PkeJobSlot {
    #[inline]
    const fn is_empty(&self) -> bool {
        matches!(self.state, PkeSlotState::Empty)
    }

    #[inline]
    const fn is_queued(&self) -> bool {
        matches!(self.state, PkeSlotState::Queued { .. })
    }

    #[inline]
    fn wipe_queued_inputs(&mut self) {
        if let PkeSlotState::Queued {
            ref mut sk,
            ref mut peer_pk,
        } = self.state
        {
            wipe_32(sk);
            wipe_32(peer_pk);
        }
    }

    fn clear(&mut self) {
        self.wipe_queued_inputs();
        if let PkeSlotState::Completed(Ok(ref mut ss)) = self.state {
            wipe_32(ss);
        }
        self.id = JobId(0);
        self.state = PkeSlotState::Empty;
    }
}

#[derive(Clone, Copy)]
enum ActivePkeOp {
    Idle,
    Handshake {
        slot_idx: usize,
        job_id: JobId,
        started_ms: u64,
        m2i_phase: bool,
    },
    PoolRefill {
        sk: [u8; 32],
        started_ms: u64,
        m2i_phase: bool,
    },
}

/// Non-blocking SCE PKE X25519 engine with 40-slot FIFO queue, 64-entry volatile
/// ephemeral keypool, and bounded `50 ms` hardware hang recovery (`F-13`).
pub struct PkeEphemeralX25519<B: PkeHwBackend = MmioPkeBackend> {
    hw: B,
    rng: Aes128CtrDrbg,
    active: ActivePkeOp,
    last_now_ms: u64,
    empty_mask: u64,
    timeouts: u32,
    jobs: [PkeJobSlot; X25519_QUEUE_CAP],
    pending_ring: [u8; X25519_QUEUE_CAP],
    pending_head: u8,
    pending_tail: u8,
    pending_len: u8,
    live_count: u8,
    next_id: u32,
    pool_sk: [[u8; 32]; PKE_POOL_CAP],
    pool_pk: [[u8; 32]; PKE_POOL_CAP],
    pool_head: u8,
    pool_len: u8,
    prefer_refill_next: bool,
}

impl<B: PkeHwBackend> Drop for PkeEphemeralX25519<B> {
    fn drop(&mut self) {
        for slot in &mut self.jobs {
            slot.clear();
        }
        self.empty_mask = X25519_EMPTY_MASK_ALL;
        self.live_count = 0;
        for sk in &mut self.pool_sk {
            wipe_32(sk);
        }
        for pk in &mut self.pool_pk {
            wipe_32(pk);
        }
        if let ActivePkeOp::PoolRefill { ref mut sk, .. } = self.active {
            wipe_32(sk);
        }
        self.active = ActivePkeOp::Idle;
        self.hw.reset_and_wipe();
    }
}

impl<B: PkeHwBackend> PkeEphemeralX25519<B> {
    /// Run synchronous RFC 7748 §6.1 Test Vector 1 KAT on `hw` and initialize the async engine
    /// directly in place inside `slot` (keeping boot stack `< 400 B` instead of ~23 KiB!).
    ///
    /// # Safety
    /// `slot` must point to valid, exclusively-owned, properly aligned uninitialized storage
    /// for `Self` (such as a static `.bss` `MaybeUninit<Self>` slot).
    pub unsafe fn try_init_in_place<'a>(
        slot: &'a mut core::mem::MaybeUninit<Self>,
        mut hw: B,
        seed: &[u8; 64],
        now_ms: u64,
    ) -> Result<&'a mut Self, CryptoError> {
        let got = Self::run_blocking_once(&mut hw, &RFC7748_V1_SK, &RFC7748_V1_U)?;
        // `LOW-4`: fail closed on any sticky PKE/SCERAM hardware error even if KAT bytes match.
        if got != RFC7748_V1_EXP || hw.has_hw_error() {
            return Err(CryptoError::HardwareFault);
        }
        let ptr = slot.as_mut_ptr();
        unsafe {
            core::ptr::write_bytes(ptr.cast::<u8>(), 0, core::mem::size_of::<Self>());
            core::ptr::addr_of_mut!((*ptr).hw).write(hw);
            core::ptr::addr_of_mut!((*ptr).rng).write(Aes128CtrDrbg::from_seed_512(seed));
            core::ptr::addr_of_mut!((*ptr).active).write(ActivePkeOp::Idle);
            core::ptr::addr_of_mut!((*ptr).last_now_ms).write(now_ms);
            core::ptr::addr_of_mut!((*ptr).empty_mask).write(X25519_EMPTY_MASK_ALL);
            core::ptr::addr_of_mut!((*ptr).timeouts).write(0);
            let jobs_base = core::ptr::addr_of_mut!((*ptr).jobs) as *mut PkeJobSlot;
            for i in 0..X25519_QUEUE_CAP {
                let job_ptr = jobs_base.add(i);
                core::ptr::addr_of_mut!((*job_ptr).id).write(JobId(0));
                core::ptr::addr_of_mut!((*job_ptr).state).write(PkeSlotState::Empty);
            }
            core::ptr::addr_of_mut!((*ptr).pending_head).write(0);
            core::ptr::addr_of_mut!((*ptr).pending_tail).write(0);
            core::ptr::addr_of_mut!((*ptr).pending_len).write(0);
            core::ptr::addr_of_mut!((*ptr).live_count).write(0);
            core::ptr::addr_of_mut!((*ptr).next_id).write(1);
            core::ptr::addr_of_mut!((*ptr).pool_head).write(0);
            core::ptr::addr_of_mut!((*ptr).pool_len).write(0);
            core::ptr::addr_of_mut!((*ptr).prefer_refill_next).write(false);
            Ok(slot.assume_init_mut())
        }
    }

    /// Run synchronous RFC 7748 §6.1 Test Vector 1 KAT at boot and construct the async engine.
    pub fn try_new_with_kat(hw: B, seed: &[u8; 64], now_ms: u64) -> Result<Self, CryptoError> {
        let mut slot = core::mem::MaybeUninit::uninit();
        unsafe {
            Self::try_init_in_place(&mut slot, hw, seed, now_ms)?;
            Ok(slot.assume_init())
        }
    }

    fn run_blocking_once(
        hw: &mut B,
        sk: &[u8; 32],
        u: &[u8; 32],
    ) -> Result<[u8; 32], CryptoError> {
        hw.start_x25519(sk, u)?;
        let mut phase1_done = false;
        for _ in 0..10_000_000u32 {
            if hw.is_done() {
                phase1_done = true;
                break;
            }
            core::hint::spin_loop();
        }
        if !phase1_done {
            hw.reset_and_wipe();
            return Err(CryptoError::HardwareFault);
        }
        if hw.needs_async_m2i() {
            if let Err(e) = hw.start_finish_m2i() {
                hw.reset_and_wipe();
                return Err(e);
            }
            let mut phase2_done = false;
            for _ in 0..10_000_000u32 {
                if hw.is_done() {
                    phase2_done = true;
                    break;
                }
                core::hint::spin_loop();
            }
            if !phase2_done {
                hw.reset_and_wipe();
                return Err(CryptoError::HardwareFault);
            }
        }
        hw.finish_x25519()
    }

    /// Mutable access to the underlying PKE hardware backend for boot-time clock calibration.
    ///
    /// # Safety
    /// Caller must ensure no PKE operation is currently in flight (`active == Idle`) and must not
    /// call after `init_sce_sha256_hw()` if operations could invoke `reset_and_wipe()`.
    #[inline]
    pub unsafe fn backend_mut(&mut self) -> &mut B {
        &mut self.hw
    }

    /// Run a single synchronous RFC 7748 §6.1 Test Vector 1 KAT on an idle engine (used to
    /// verify and time `clkpke` latency right after boot-time PLL1 frequency sweeping).
    pub fn run_rfc7748_kat(&mut self) -> Result<(), CryptoError> {
        if !matches!(self.active, ActivePkeOp::Idle) {
            return Err(CryptoError::QueueFull);
        }
        let got = Self::run_blocking_once(&mut self.hw, &RFC7748_V1_SK, &RFC7748_V1_U)?;
        if got != RFC7748_V1_EXP || self.hw.has_hw_error() {
            return Err(CryptoError::HardwareFault);
        }
        Ok(())
    }

    /// Pre-warm up to `target` ephemeral `(sk, pk)` pairs at boot (synchronous spin-poll).
    pub fn warm_pool(&mut self, target: usize) -> Result<usize, CryptoError> {
        let goal = target.min(PKE_POOL_CAP);
        let mut made = 0usize;
        while usize::from(self.pool_len) < goal {
            if !matches!(self.active, ActivePkeOp::Idle) {
                return Err(CryptoError::QueueFull);
            }
            let mut sk = [0u8; 32];
            if let Err(e) = self.rng.try_fill_random(&mut sk) {
                wipe_32(&mut sk);
                return Err(e);
            }
            clamp_x25519_scalar(&mut sk);
            let pk_res = Self::run_blocking_once(&mut self.hw, &sk, &X25519_BASEPOINT);
            match pk_res {
                Ok(pk) => {
                    self.push_pool(&sk, &pk);
                    wipe_32(&mut sk);
                    made += 1;
                }
                Err(e) => {
                    wipe_32(&mut sk);
                    return Err(e);
                }
            }
        }
        Ok(made)
    }

    /// Non-blocking tick: reaps completed PKE op, recovers any stalled op exceeding
    /// `PKE_OP_TIMEOUT_MS` (`50 ms`), dispatches queued handshake jobs (Priority A),
    /// or starts a non-blocking background ephemeral keypool refill (Priority B).
    pub fn tick(&mut self, now_ms: u64) {
        self.last_now_ms = now_ms;
        self.reap_or_timeout();
        self.dispatch_next(true);
    }

    #[inline]
    pub const fn pool_len(&self) -> usize {
        self.pool_len as usize
    }

    #[inline]
    pub const fn timeout_count(&self) -> u32 {
        self.timeouts
    }

    /// Drain any in-flight SCE PKE operation so SCE MMIO (`0x4002_8000..0x4002_F000`) is
    /// strictly idle before invoking raw SCE TRNG routines (`XAUD06-R2-H2`).
    pub fn quiesce_for_sce(&mut self) -> Result<(), CryptoError> {
        self.drain_active_blocking()
    }

    /// Reseed the internal ephemeral X25519 DRBG with 512 bits of fresh entropy (`XAUD06-R2-H2`).
    pub fn reseed_rng_512(&mut self, entropy: &[u8; 64]) {
        self.rng.reseed_512(entropy);
    }

    fn push_pool(&mut self, sk: &[u8; 32], pk: &[u8; 32]) {
        if usize::from(self.pool_len) >= PKE_POOL_CAP {
            return;
        }
        let tail = (usize::from(self.pool_head) + usize::from(self.pool_len)) % PKE_POOL_CAP;
        self.pool_sk[tail] = *sk;
        self.pool_pk[tail] = *pk;
        self.pool_len += 1;
    }

    fn pop_pending(&mut self) -> Option<usize> {
        if self.pending_len == 0 {
            return None;
        }
        let head = usize::from(self.pending_head);
        let idx = self.pending_ring[head] as usize;
        self.pending_head = ((head + 1) % X25519_QUEUE_CAP) as u8;
        self.pending_len -= 1;
        Some(idx)
    }

    /// Compact cancelled/non-`Queued` entries out of `pending_ring` strictly in place
    /// (zero 40 B stack `kept` array, `XAUD-04-03` / `Neon #42 Rank 4`).
    fn compact_pending(&mut self) {
        let len = usize::from(self.pending_len);
        let mut read_idx = usize::from(self.pending_head);
        let mut write_idx = read_idx;
        let mut kept = 0u8;
        for _ in 0..len {
            let slot_idx = self.pending_ring[read_idx];
            if self.jobs[slot_idx as usize].is_queued() {
                if write_idx != read_idx {
                    self.pending_ring[write_idx] = slot_idx;
                }
                write_idx += 1;
                if write_idx == X25519_QUEUE_CAP {
                    write_idx = 0;
                }
                kept += 1;
            }
            read_idx += 1;
            if read_idx == X25519_QUEUE_CAP {
                read_idx = 0;
            }
        }
        self.pending_tail = write_idx as u8;
        self.pending_len = kept;
    }

    fn take_active_and_wipe_refill(&mut self) -> ActivePkeOp {
        if let ActivePkeOp::PoolRefill { ref mut sk, .. } = self.active {
            wipe_32(sk);
        }
        core::mem::replace(&mut self.active, ActivePkeOp::Idle)
    }

    fn fail_active_op_with(&mut self, err: CryptoError, count_timeout: bool) {
        if count_timeout {
            self.timeouts = self.timeouts.saturating_add(1);
        }
        self.hw.reset_and_wipe();
        let op = self.take_active_and_wipe_refill();
        if let ActivePkeOp::Handshake {
            slot_idx, job_id, ..
        } = op
        {
            let slot = &mut self.jobs[slot_idx];
            if slot.id == job_id {
                slot.wipe_queued_inputs();
                if matches!(slot.state, PkeSlotState::CancelledRunning) {
                    slot.clear();
                    self.empty_mask |= 1u64 << slot_idx;
                } else {
                    slot.state = PkeSlotState::Completed(Err(err));
                }
            }
        }
    }

    fn advance_active_op(&mut self) {
        let needs_m2i = match self.active {
            ActivePkeOp::Idle => return,
            ActivePkeOp::Handshake { m2i_phase, .. }
            | ActivePkeOp::PoolRefill { m2i_phase, .. } => {
                !m2i_phase && self.hw.needs_async_m2i()
            }
        };

        if needs_m2i {
            match self.hw.start_finish_m2i() {
                Ok(()) => {
                    match &mut self.active {
                        ActivePkeOp::Handshake {
                            started_ms,
                            m2i_phase,
                            ..
                        }
                        | ActivePkeOp::PoolRefill {
                            started_ms,
                            m2i_phase,
                            ..
                        } => {
                            // Give Phase 2 (`EDM2I`) its own fresh `50 ms` timeout window so a
                            // slow caller delay before Phase 1 completion never falsely aborts
                            // a freshly started `EDM2I` 10 us later.
                            *started_ms = self.last_now_ms;
                            *m2i_phase = true;
                        }
                        ActivePkeOp::Idle => {}
                    }
                    // Yield immediately (`0 us` CPU spin during the ~200 us `EDM2I` inversion).
                    return;
                }
                Err(e) => {
                    self.fail_active_op_with(e, false);
                    return;
                }
            }
        }

        self.complete_active_op();
    }

    fn reap_or_timeout(&mut self) {
        let started_ms = match self.active {
            ActivePkeOp::Idle => return,
            ActivePkeOp::Handshake { started_ms, .. }
            | ActivePkeOp::PoolRefill { started_ms, .. } => started_ms,
        };

        if self.hw.is_done() {
            self.advance_active_op();
            return;
        }

        // `F-13`: bounded 50 ms PKE hang recovery covering BOTH `X25519` and `EDM2I` phases ->
        // reset & wipe SCERAM, fail stalled job!
        if self.last_now_ms.saturating_sub(started_ms) >= PKE_OP_TIMEOUT_MS {
            self.fail_active_op_with(CryptoError::HardwareFault, true);
        }
    }

    fn complete_active_op(&mut self) {
        let mut res = self.hw.finish_x25519();
        let mut refill_sk = [0u8; 32];
        let is_refill = if let ActivePkeOp::PoolRefill { ref mut sk, .. } = self.active {
            refill_sk = *sk;
            wipe_32(sk);
            true
        } else {
            false
        };
        let op = core::mem::replace(&mut self.active, ActivePkeOp::Idle);
        match op {
            ActivePkeOp::Idle => {}
            ActivePkeOp::Handshake {
                slot_idx, job_id, ..
            } => {
                let slot = &mut self.jobs[slot_idx];
                if slot.id != job_id {
                    if let Ok(ref mut ss) = res {
                        wipe_32(ss);
                    }
                    return;
                }
                slot.wipe_queued_inputs();
                if matches!(slot.state, PkeSlotState::CancelledRunning) {
                    if let Ok(ref mut ss) = res {
                        wipe_32(ss);
                    }
                    slot.clear();
                    self.empty_mask |= 1u64 << slot_idx;
                } else {
                    slot.state = PkeSlotState::Completed(res);
                }
            }
            ActivePkeOp::PoolRefill { .. } => {
                if is_refill {
                    if let Ok(ref pk) = res {
                        self.push_pool(&refill_sk, pk);
                    }
                }
                wipe_32(&mut refill_sk);
            }
        }
    }

    fn drain_active_blocking(&mut self) -> Result<(), CryptoError> {
        if matches!(self.active, ActivePkeOp::Idle) {
            return Ok(());
        }
        for _ in 0..10_000_000u32 {
            if self.hw.is_done() {
                self.advance_active_op();
                if matches!(self.active, ActivePkeOp::Idle) {
                    return Ok(());
                }
            }
            core::hint::spin_loop();
        }
        self.fail_active_op_with(CryptoError::HardwareFault, true);
        Err(CryptoError::HardwareFault)
    }

    fn start_pool_refill(&mut self) -> bool {
        if usize::from(self.pool_len) >= PKE_POOL_CAP {
            return false;
        }
        let mut sk = [0u8; 32];
        if self.rng.try_fill_random(&mut sk).is_err() {
            wipe_32(&mut sk);
            return false;
        }
        clamp_x25519_scalar(&mut sk);
        let started = self.hw.start_x25519(&sk, &X25519_BASEPOINT).is_ok();
        if started {
            self.active = ActivePkeOp::PoolRefill {
                sk,
                started_ms: self.last_now_ms,
                m2i_phase: false,
            };
        }
        wipe_32(&mut sk);
        started
    }

    fn dispatch_next(&mut self, allow_refill: bool) {
        // `Neon #41 Q2 Rank 5`: refill proactively whenever pool drops below watermark instead of
        // waiting for `pool_len == 0` to stall ClientHello admission.
        let want_refill = usize::from(self.pool_len) < PKE_POOL_CAP
            && (allow_refill || usize::from(self.pool_len) < PKE_LOW_POOL_WATERMARK);
        let low_pool_refill = usize::from(self.pool_len) < PKE_LOW_POOL_WATERMARK && want_refill;

        while matches!(self.active, ActivePkeOp::Idle) {
            // `OPT-1.3b`: Whenever `pool_len == 0` (even if `allow_refill == false`), always
            // start a `PoolRefill` immediately so `pool_len` never stalls at 0 and
            // `ready_for_handshake()` recovers in 1 PKE op. Below `PKE_LOW_POOL_WATERMARK` (4),
            // strictly alternate 1 non-blocking `PoolRefill` with 1 queued `Handshake` DH.
            if self.pool_len == 0 || (low_pool_refill && self.prefer_refill_next) {
                self.prefer_refill_next = false;
                if self.start_pool_refill() {
                    return;
                }
            }

            if let Some(slot_idx) = self.pop_pending() {
                let slot = &mut self.jobs[slot_idx];
                let PkeSlotState::Queued {
                    ref mut sk,
                    ref mut peer_pk,
                } = slot.state
                else {
                    continue;
                };
                // Borrow `sk` and `peer_pk` directly from `slot.state` (0 B stack copy),
                // then wipe both IN PLACE before overwriting `slot.state`!
                let start_res = self.hw.start_x25519(sk, peer_pk);
                wipe_32(sk);
                wipe_32(peer_pk);
                match start_res {
                    Ok(()) => {
                        slot.state = PkeSlotState::Running;
                        self.active = ActivePkeOp::Handshake {
                            slot_idx,
                            job_id: slot.id,
                            started_ms: self.last_now_ms,
                            m2i_phase: false,
                        };
                        self.prefer_refill_next =
                            usize::from(self.pool_len) < PKE_LOW_POOL_WATERMARK;
                        return;
                    }
                    Err(e) => {
                        slot.state = PkeSlotState::Completed(Err(e));
                    }
                }
            } else {
                if want_refill {
                    self.prefer_refill_next = false;
                    let _ = self.start_pool_refill();
                }
                return;
            }
        }
    }
    #[inline]
    fn find_job_slot_idx(&self, id: JobId) -> Option<usize> {
        if id.0 == 0 {
            return None;
        }
        let idx = (id.0 & JOB_SLOT_MASK) as usize;
        if idx < X25519_QUEUE_CAP {
            let slot = &self.jobs[idx];
            if slot.id == id && !slot.is_empty() {
                return Some(idx);
            }
        }
        None
    }
}

impl<B: PkeHwBackend> AsyncX25519 for PkeEphemeralX25519<B> {
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
        self.reap_or_timeout();
        if self.pool_len > 0 {
            let idx = usize::from(self.pool_head);
            let sk = self.pool_sk[idx];
            let pk = self.pool_pk[idx];
            wipe_32(&mut self.pool_sk[idx]);
            wipe_32(&mut self.pool_pk[idx]);
            self.pool_head = ((idx + 1) % PKE_POOL_CAP) as u8;
            self.pool_len -= 1;
            return Ok((sk, pk));
        }
        // `OPT-1.3`: 100% non-blocking during live serving — NEVER call
        // `drain_active_blocking()` or `run_blocking_once()` here! Kick a background
        // `PoolRefill` if idle (or ensure refill runs next after the active DH) and
        // return `QueueFull` so the event loop never freezes for 1.7-3.4 ms.
        if !matches!(self.active, ActivePkeOp::PoolRefill { .. }) {
            self.prefer_refill_next = true;
        }
        if matches!(self.active, ActivePkeOp::Idle) {
            self.dispatch_next(true);
        }
        Err(CryptoError::QueueFull)
    }

    fn submit_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.reap_or_timeout();
        if usize::from(self.pending_len) >= X25519_QUEUE_CAP {
            self.compact_pending();
        }
        if self.empty_mask == 0 || usize::from(self.pending_len) >= X25519_QUEUE_CAP {
            return Err(CryptoError::QueueFull);
        }
        let slot_idx = self.empty_mask.trailing_zeros() as usize;
        debug_assert!(slot_idx < X25519_QUEUE_CAP);

        let seq = self.next_id & JOB_SEQ_MASK;
        let seq = if seq == 0 { 1 } else { seq };
        let next_seq = seq.wrapping_add(1) & JOB_SEQ_MASK;
        self.next_id = if next_seq == 0 { 1 } else { next_seq };
        let id = JobId((seq << JOB_SLOT_BITS) | ((slot_idx as u32) & JOB_SLOT_MASK));

        let slot = &mut self.jobs[slot_idx];
        slot.id = id;
        slot.state = PkeSlotState::Queued {
            sk: *sk,
            peer_pk: *peer_pk,
        };
        self.empty_mask &= !(1u64 << slot_idx);
        self.live_count += 1;

        let tail = usize::from(self.pending_tail);
        self.pending_ring[tail] = slot_idx as u8;
        self.pending_tail = ((tail + 1) % X25519_QUEUE_CAP) as u8;
        self.pending_len += 1;

        self.dispatch_next(false);
        Ok(id)
    }

    fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
        self.reap_or_timeout();
        self.dispatch_next(false);

        let Some(slot_idx) = self.find_job_slot_idx(id) else {
            return CryptoPoll::Ready(Err(CryptoError::UnknownJob));
        };
        let slot = &mut self.jobs[slot_idx];
        match slot.state {
            PkeSlotState::Queued { .. } | PkeSlotState::Running => CryptoPoll::Pending,
            PkeSlotState::Completed(res) => {
                slot.clear();
                self.empty_mask |= 1u64 << slot_idx;
                self.live_count -= 1;
                CryptoPoll::Ready(res)
            }
            PkeSlotState::Empty | PkeSlotState::CancelledRunning => {
                CryptoPoll::Ready(Err(CryptoError::UnknownJob))
            }
        }
    }

    fn cancel_x25519(&mut self, id: JobId) {
        let Some(slot_idx) = self.find_job_slot_idx(id) else {
            return;
        };
        let slot = &mut self.jobs[slot_idx];
        match slot.state {
            PkeSlotState::Running => {
                slot.state = PkeSlotState::CancelledRunning;
                self.live_count -= 1;
            }
            // `HIGH-1`: double-cancel of an in-flight job must NOT clear the slot while
            // `self.active` still owns `slot_idx`; wait for hardware completion/timeout.
            PkeSlotState::CancelledRunning | PkeSlotState::Empty => return,
            PkeSlotState::Queued { .. } => {
                slot.clear();
                self.empty_mask |= 1u64 << slot_idx;
                self.live_count -= 1;
                self.compact_pending();
            }
            PkeSlotState::Completed(_) => {
                slot.clear();
                self.empty_mask |= 1u64 << slot_idx;
                self.live_count -= 1;
            }
        }
    }

    #[inline]
    fn queue_depth(&self) -> usize {
        usize::from(self.live_count)
    }

    fn queue_capacity(&self) -> usize {
        X25519_QUEUE_CAP
    }

    fn ready_for_handshake(&self) -> bool {
        self.pool_len > 0 && self.queue_depth() < self.queue_capacity()
    }
}

// ---------------------------------------------------------------------------
// Fail-Closed Hardware SCE TRNG 1,024-bit -> 512-bit Seeder (`F-01`/`F-02`/`Helium #64 HIGH-2`)
// ---------------------------------------------------------------------------

/// Raw 32-bit TRNG words collected per seed (`32 × 32 = 1,024` raw bits, giving >= 256 bits
/// of full min-entropy even under severe worst-case 0.25 bit/bit analog RO bias — `Helium #64 HIGH-2`).
pub const TRNG_SEED_RAW_WORDS: usize = 32;

/// NIST SP 800-90B word-level Repetition Count Test (RCT) cutoff (`>= 4` consecutive identical words).
const TRNG_RCT_WORD_CUTOFF: u8 = 4;
/// NIST SP 800-90B byte-level Repetition Count Test (RCT) cutoff (`>= 8` consecutive identical bytes).
const TRNG_RCT_BYTE_CUTOFF: u8 = 8;
/// NIST SP 800-90B Adaptive Proportion Test (APT) cutoff per 64-byte (16-word) window.
const TRNG_APT_BYTE_CUTOFF_64: u8 = 10;
/// NIST SP 800-90B Adaptive Proportion Test (APT) cutoff across 128 bytes (32 words).
const TRNG_APT_BYTE_CUTOFF_128: u8 = 14;
/// Per-512-bit burst Hamming weight bounds (`[160, 352]`, ±8.5σ from 256).
const TRNG_BURST_POPCOUNT_MIN: u32 = 160;
const TRNG_BURST_POPCOUNT_MAX: u32 = 352;
/// Alternating 2-word stuck-pattern threshold (`w[i] == w[i - 2]`).
const TRNG_ALT2_MAX_MATCHES: usize = 2;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TrngSeedMode {
    HwRawBuf,
    HwFifo5,
}

/// Return `true` when `TRNG_SR` (`0x4002_E010`) reports a saturated 12-bit hardware health-test
/// error counter (`sr_hlthtest_errcnt[27:16] == 0x0FFF`, `Helium #127 HIGH-3`).
#[cfg_attr(not(any(target_arch = "riscv32", test)), allow(dead_code))]
#[inline]
const fn trng_sr_errcnt_saturated(sr: u32) -> bool {
    ((sr >> 16) & 0x0FFF) == 0x0FFF
}

/// Orchestrate TRNG seed collection trying raw unconditioned `SFR_BUF` (`TrngSeedMode::HwRawBuf`)
/// FIRST (NIST SP 800-90B §4.4 health check on raw analog RO bits prior to `lfsr129`), then
/// falling back to FIFO-5 (`TrngSeedMode::HwFifo5`) with mandatory raw pre-probe (`Helium #127 HIGH-3`).
#[cfg(any(target_arch = "riscv32", test))]
fn collect_trng_seed_512_with<FRaw, FFifo>(
    mut try_raw_buf: FRaw,
    mut try_fifo5: FFifo,
) -> Option<([u8; 64], TrngSeedMode)>
where
    FRaw: FnMut(&mut [u32; TRNG_SEED_RAW_WORDS]) -> bool,
    FFifo: FnMut(&mut [u32; TRNG_SEED_RAW_WORDS]) -> bool,
{
    // `NEON23-TRNG-01`: Collect raw entropy directly into a caller-owned buffer via
    // `&mut [u32; TRNG_SEED_RAW_WORDS]` out-parameter so no unzeroized 128 B `sret` copy
    // can survive on the stack.
    let mut words = [0u32; TRNG_SEED_RAW_WORDS];
    if try_raw_buf(&mut words) {
        let mut out = [0u8; 64];
        condition_trng_words_512(&words, &mut out);
        words.zeroize();
        return Some((out, TrngSeedMode::HwRawBuf));
    }
    if try_fifo5(&mut words) {
        let mut out = [0u8; 64];
        condition_trng_words_512(&words, &mut out);
        words.zeroize();
        return Some((out, TrngSeedMode::HwFifo5));
    }
    words.zeroize();
    None
}

/// Collect `TRNG_SEED_RAW_WORDS` (`32` words = `1,024` raw bits) of hardware entropy from
/// Baochip-1x SCE TRNG with full NIST SP 800-90B §4.4 RCT + APT + popcount health checks, and
/// condition all 1,024 bits via domain-separated SHA-256 into a 64-byte (`512`-bit) CSPRNG seed
/// (`Helium #64 HIGH-2` / `Helium #127 HIGH-3`).
///
/// Tries raw unconditioned `SFR_BUF` (`TrngSeedMode::HwRawBuf`, bypassing `lfsr129`) **FIRST**;
/// falls back to FIFO-5 (`TrngSeedMode::HwFifo5`) ONLY after a mandatory 16-word raw `SFR_BUF`
/// pre-probe and non-saturated `sr_hlthtest_errcnt` check.
///
/// **FAIL-CLOSED (`F-01`/`F-02`)**: Returns `Err(last_trng_sr)` if hardware TRNG fails both
/// raw `SFR_BUF` and pre-probed FIFO-5 health checks. Never falls back to predictable `rdcycle` seeds!
///
/// # Safety
/// Caller must hold exclusive M-mode ownership of SCE/TRNG MMIO (`0x4002_8000..0x4002_F000`).
pub unsafe fn collect_trng_seed_512() -> Result<([u8; 64], TrngSeedMode), u32> {
    #[cfg(target_arch = "riscv32")]
    {
        // `MED-1`: Fail closed BEFORE touching any TRNG/SCE register (including `TRNG_AR`/`TRNG_SR`)
        // when `SCE_SCEMODE != 0` so locked/non-standard SCE modes never trigger bus/mode faults.
        if unsafe { core::ptr::read_volatile(trng_regs::SCE_SCEMODE as *const u32) } != 0 {
            return Err(0);
        }
        if let Some(res) = collect_trng_seed_512_with(try_trng_raw_buf_32w, try_trng_fifo5_32w) {
            return Ok(res);
        }
        if unsafe { core::ptr::read_volatile(trng_regs::SCE_SCEMODE as *const u32) } != 0 {
            return Err(0);
        }
        let last_sr = unsafe { core::ptr::read_volatile(trng_regs::TRNG_SR as *const u32) };
        Err(last_sr)
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        Err(0)
    }
}

/// Full NIST SP 800-90B online health suite (word + byte RCT, per-64-byte & per-128-byte APT,
/// per-512-bit Hamming-weight balance, stuck-at-0/1, and alternating 2-word pattern guard)
/// for multiples of 16 raw 32-bit TRNG words (`Helium #64 HIGH-2` / `NEON23-TRNG-02`).
pub fn check_trng_health(words: &[u32]) -> bool {
    // `NEON23-TRNG-02`: Require an exact positive multiple of 16 words so trailing words can
    // never escape per-512-bit popcount & 64-byte APT checks.
    if words.len() < 16 || (words.len() % 16) != 0 {
        return false;
    }

    let mut all_zero = true;
    let mut all_ones = true;
    let mut word_run = 1u8;
    let mut prev_word = words[0];
    let mut byte_run = 0u8;
    let mut prev_byte = 0u8;
    let mut has_prev_byte = false;
    let mut alt2_run = 0usize;
    let mut ok = true;

    for (i, &w) in words.iter().enumerate() {
        if w != 0 {
            all_zero = false;
        }
        if w != u32::MAX {
            all_ones = false;
        }
        if i > 0 {
            if w == prev_word {
                word_run = word_run.saturating_add(1);
                if word_run >= TRNG_RCT_WORD_CUTOFF {
                    ok = false;
                }
            } else {
                prev_word = w;
                word_run = 1;
            }
        }
        if i >= 2 && w == words[i - 2] {
            alt2_run += 1;
            if alt2_run >= TRNG_ALT2_MAX_MATCHES {
                ok = false;
            }
        } else {
            alt2_run = 0;
        }
        for b in w.to_le_bytes() {
            if has_prev_byte && b == prev_byte {
                byte_run = byte_run.saturating_add(1);
                if byte_run >= TRNG_RCT_BYTE_CUTOFF {
                    ok = false;
                }
            } else {
                prev_byte = b;
                byte_run = 1;
                has_prev_byte = true;
            }
        }
    }

    if all_zero || all_ones || !ok {
        return false;
    }

    // Per-16-word (512-bit / 64-byte) window Hamming-weight + byte-level APT check.
    let mut win_counts = [0u8; 256];
    for chunk in words.chunks_exact(16) {
        let mut popcount = 0u32;
        let mut win_all_zero = true;
        let mut win_all_ones = true;
        let mut win_apt_fail = false;
        win_counts.fill(0);
        for &w in chunk {
            if w != 0 {
                win_all_zero = false;
            }
            if w != u32::MAX {
                win_all_ones = false;
            }
            popcount = popcount.saturating_add(w.count_ones());
            for b in w.to_le_bytes() {
                let slot = &mut win_counts[b as usize];
                *slot = slot.saturating_add(1);
                if *slot >= TRNG_APT_BYTE_CUTOFF_64 {
                    win_apt_fail = true;
                }
            }
        }
        if win_all_zero
            || win_all_ones
            || win_apt_fail
            || !(TRNG_BURST_POPCOUNT_MIN..=TRNG_BURST_POPCOUNT_MAX).contains(&popcount)
        {
            win_counts.zeroize();
            return false;
        }
    }

    // `NEON23-TRNG-02`: Per-32-word (1,024-bit / 128-byte) window byte-level APT check for
    // arbitrarily long multi-window streams (`chunks_exact(32)`).
    for chunk in words.chunks_exact(32) {
        let mut win_apt_fail = false;
        win_counts.fill(0);
        for &w in chunk {
            for b in w.to_le_bytes() {
                let slot = &mut win_counts[b as usize];
                *slot = slot.saturating_add(1);
                if *slot >= TRNG_APT_BYTE_CUTOFF_128 {
                    win_apt_fail = true;
                }
            }
        }
        if win_apt_fail {
            win_counts.zeroize();
            return false;
        }
    }
    win_counts.zeroize();
    true
}

#[cfg(target_arch = "riscv32")]
mod trng_regs {
    pub const SCE_BASE: usize = 0x4002_0000;
    pub const SCE_CTRL: usize = 0x4002_8000;
    pub const SCE_SCEMODE: usize = SCE_CTRL + 0x00;
    pub const SCE_SUBCLKEN: usize = SCE_CTRL + 0x04;
    pub const SCE_FIFOEN: usize = SCE_CTRL + 0x30;
    pub const SCE_FIFOCLR: usize = SCE_CTRL + 0x34;
    pub const SCE_FIFOCNT5: usize = SCE_CTRL + 0x54;

    pub const TRNG_BASE: usize = 0x4002_E000;
    pub const TRNG_CRSRC: usize = TRNG_BASE + 0x00;
    pub const TRNG_CRANA: usize = TRNG_BASE + 0x04;
    pub const TRNG_PP: usize = TRNG_BASE + 0x08;
    pub const TRNG_OPT: usize = TRNG_BASE + 0x0C;
    pub const TRNG_SR: usize = TRNG_BASE + 0x10;
    pub const TRNG_AR: usize = TRNG_BASE + 0x14;
    pub const TRNG_BUF: usize = TRNG_BASE + 0x30;
    pub const TRNG_CHAIN0: usize = TRNG_BASE + 0x40;
    pub const TRNG_CHAIN1: usize = TRNG_BASE + 0x44;
    pub const TRNG_CHAIN2: usize = TRNG_BASE + 0x48;
    pub const TRNG_CHAIN3: usize = TRNG_BASE + 0x4C;
    pub const RNG_BUF_B: usize = SCE_BASE + 0x2300;
}

/// Stop TRNG `rngcore_en` and power down all analog RO sources.
#[cfg(target_arch = "riscv32")]
#[inline(always)]
unsafe fn trng_power_down() {
    use core::ptr::write_volatile;
    use trng_regs::*;
    unsafe {
        write_volatile(TRNG_AR as *mut u32, 0xA5);
        write_volatile(TRNG_CRANA as *mut u32, 0);
        write_volatile(TRNG_CRSRC as *mut u32, 0);
    }
    mmio_fence();
}

#[cfg(target_arch = "riscv32")]
fn sample_trng_raw_buf(out: &mut [u32]) -> bool {
    use core::ptr::{read_volatile, write_volatile};
    use trng_regs::*;

    unsafe fn pop_raw_buf(poll_limit: u32) -> Option<u32> {
        for _ in 0..poll_limit {
            let sr = unsafe { read_volatile(TRNG_SR as *const u32) };
            if trng_sr_errcnt_saturated(sr) {
                return None;
            }
            if (sr & (1 << 28)) != 0 {
                return Some(unsafe { read_volatile(TRNG_BUF as *const u32) });
            }
        }
        None
    }

    out.zeroize();
    if out.is_empty() || (out.len() % 16) != 0 {
        return false;
    }

    unsafe {
        // `MED-1`: Check `SCE_SCEMODE != 0` BEFORE touching `TRNG_AR`, `TRNG_SR`, `SCE_SUBCLKEN`,
        // or `SCE_FIFOEN`.
        if read_volatile(SCE_SCEMODE as *const u32) != 0 {
            return false;
        }
        // `XAUD-R2-03` / `Helium #127 HIGH-3`: Enable SCE sub-clocks (`SCE_SUBCLKEN = 0x1F`) so
        // raw `SFR_BUF` works standalone, keep `TRNG_AR = 0xA5` (`rngcore_en = 0`) and
        // `TRNG_OPT = 0x0001_0000` (Segment B) so `data_buf` fills `SFR_BUF` without `lfsr129`
        // draining `buf_ready`.
        write_volatile(TRNG_AR as *mut u32, 0xA5);
        write_volatile(SCE_SUBCLKEN as *mut u32, 0x1F);
        let f = read_volatile(SCE_FIFOEN as *const u32);
        write_volatile(SCE_FIFOEN as *mut u32, f & !0x20);
        mmio_fence();

        write_volatile(TRNG_CRSRC as *mut u32, 0x001F);
        write_volatile(TRNG_CRANA as *mut u32, 0xFFFF);
        write_volatile(TRNG_PP as *mut u32, 0x0002);
        write_volatile(TRNG_OPT as *mut u32, 0x0001_0000);
        write_volatile(TRNG_CHAIN0 as *mut u32, 0xFFFF_FFFF);
        write_volatile(TRNG_CHAIN1 as *mut u32, 0xFFFF_FFFF);
        write_volatile(TRNG_CHAIN2 as *mut u32, 0xFFFF_FFFF);
        write_volatile(TRNG_CHAIN3 as *mut u32, 0xFFFF_FFFF);
        mmio_fence();

        // Note (`trng.sv:270` / `xous-core` `sce/trng.rs`): `TRNG_PP = 0x0002` runs with
        // `cr_hlthtest_en = 0` (bit 2 = 0) and bypasses `lfsr129` (`TRNG_AR = 0xA5`). Fail-closed
        // NIST SP 800-90B §4.4 health validation is enforced by `check_trng_health` directly over
        // all raw unconditioned analog RO words prior to 2:1 SHA-256 conditioning, while also
        // rejecting any saturated hardware `sr_hlthtest_errcnt == 0x0FFF`.
        let mut ok = true;
        // `LOW-4` / `MED-5` / `Helium #64 HIGH-2`: Discard 2 guardband words from `TRNG_BUF`
        // strictly before each 16-word burst!
        for burst in out.chunks_exact_mut(16) {
            for _ in 0..2 {
                if pop_raw_buf(500_000).is_none() {
                    ok = false;
                    break;
                }
            }
            if !ok {
                break;
            }
            for slot in burst.iter_mut() {
                if let Some(w) = pop_raw_buf(1_000_000) {
                    *slot = w;
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                break;
            }
        }
        if ok && trng_sr_errcnt_saturated(read_volatile(TRNG_SR as *const u32)) {
            ok = false;
        }

        trng_power_down();
        trng_finalize(ok, out)
    }
}

#[cfg(target_arch = "riscv32")]
fn try_trng_raw_buf_32w(out: &mut [u32; TRNG_SEED_RAW_WORDS]) -> bool {
    sample_trng_raw_buf(out)
}

/// Mandatory 16-word raw `SFR_BUF` analog RO liveness & NIST SP 800-90B §4.4 health pre-probe
/// required before `try_trng_fifo5_32w` may enable `lfsr129` (`Helium #127 HIGH-3`).
#[cfg(target_arch = "riscv32")]
fn try_trng_raw_preprobe_16w() -> bool {
    let mut probe = [0u32; 16];
    let ok = sample_trng_raw_buf(&mut probe);
    probe.zeroize();
    mmio_fence();
    ok
}

#[cfg(target_arch = "riscv32")]
fn try_trng_fifo5_32w(out: &mut [u32; TRNG_SEED_RAW_WORDS]) -> bool {
    use core::ptr::{read_volatile, write_volatile};
    use trng_regs::*;

    out.zeroize();

    unsafe {
        // `L-4` / `LOW-3` / `MED-5`: Check `SCE_SCEMODE != 0` BEFORE touching any TRNG/SCE
        // register (and never write `SCE_SCEMODE = 0` unconditionally, which would fire
        // `modequit` full-SCE reset); fail closed instead.
        if read_volatile(SCE_SCEMODE as *const u32) != 0 {
            return false;
        }
        // `Helium #127 HIGH-3`: Mandatory 16-word raw `SFR_BUF` pre-probe verifying analog ROs
        // are alive and pass non-stuck/RCT/APT/popcount + non-saturated `sr_hlthtest_errcnt`
        // BEFORE enabling `lfsr129` (`TRNG_PP = 0xF821`, `TRNG_AR = 0x5A`).
        if !try_trng_raw_preprobe_16w() {
            return false;
        }

        write_volatile(TRNG_AR as *mut u32, 0xA5);
        write_volatile(SCE_SUBCLKEN as *mut u32, 0x1F);
        let f = read_volatile(SCE_FIFOEN as *const u32);
        write_volatile(SCE_FIFOEN as *mut u32, f | 0x20);
        write_volatile(SCE_FIFOCLR as *mut u32, 0x0000_FF05);
        mmio_fence();

        write_volatile(TRNG_CRSRC as *mut u32, 0xFFFF);
        write_volatile(TRNG_CRANA as *mut u32, 0xFFFF);
        write_volatile(TRNG_OPT as *mut u32, 0x0001_0040);
        write_volatile(TRNG_PP as *mut u32, 0xF821);
        write_volatile(TRNG_CHAIN0 as *mut u32, 0xFFFF_FFFE);
        write_volatile(TRNG_CHAIN1 as *mut u32, 0xFFFF_FFFC);
        mmio_fence();

        write_volatile(TRNG_AR as *mut u32, 0x5A);
        mmio_fence();

        let mut ready = false;
        let mut hw_saturated = false;
        for _ in 0..4_000_000u32 {
            if trng_sr_errcnt_saturated(read_volatile(TRNG_SR as *const u32)) {
                hw_saturated = true;
                break;
            }
            let cnt = (read_volatile(SCE_FIFOCNT5 as *const u32) >> 4) & 0x0FFF;
            if cnt >= TRNG_SEED_RAW_WORDS as u32 {
                ready = true;
                break;
            }
        }
        if ready && !hw_saturated {
            hw_saturated = trng_sr_errcnt_saturated(read_volatile(TRNG_SR as *const u32));
        }

        if ready && !hw_saturated {
            for (i, slot) in out.iter_mut().enumerate() {
                *slot = read_volatile((RNG_BUF_B + i * 4) as *const u32);
            }
        }

        // `HIGH-2` / `MED-5`: Stop TRNG, power down analog ROs, disable FIFO5, and explicitly
        // volatile-scrub `SEG_RNGB` (`0x4002_2300..0x4002_2700`, 256 words) because `SCE_RESETRAM=0xA5`
        // stops at `SEGADDR_RNGA - 1` (`cryptoram.sv:61`) and never clears `SEG_RNGB`!
        trng_power_down();
        let f2 = read_volatile(SCE_FIFOEN as *const u32);
        write_volatile(SCE_FIFOEN as *mut u32, f2 & !0x20);
        write_volatile(SCE_FIFOCLR as *mut u32, 0x0000_FF05);
        mmio_fence();
        for i in 0..256usize {
            write_volatile((RNG_BUF_B + i * 4) as *mut u32, 0);
        }
        mmio_fence();

        trng_finalize(ready && !hw_saturated, out)
    }
}

#[cfg(target_arch = "riscv32")]
#[inline(always)]
fn trng_finalize(ok: bool, out: &mut [u32]) -> bool {
    if ok && check_trng_health(out) {
        true
    } else {
        out.zeroize();
        mmio_fence();
        false
    }
}

/// Condition `32` raw 32-bit TRNG words (`1,024` raw bits) directly into caller-owned
/// `out: &mut [u8; 64]` (`512` conditioned bits) via domain-separated SHA-256
/// (`Helium #64 HIGH-2` / `Helium #82 MED-01`), using a single sequential `Sha256` state
/// (`-128 B` stack) and volatile-zeroizing all hashers & intermediates with zero 64-byte stack copy.
pub fn condition_trng_words_512(words: &[u32], out: &mut [u8; 64]) {
    const TAGS: [&[u8; 16]; 2] = [b"BAO-TRNG-COND-0\0", b"BAO-TRNG-COND-1\0"];
    for (half_idx, tag) in TAGS.iter().enumerate() {
        let mut h = bao1x_zkne_sym::Sha256::new();
        h.update(*tag);
        for &w in words {
            let mut le = w.to_le_bytes();
            h.update(&le);
            le.zeroize();
        }
        let dst: &mut [u8; 32] = (&mut out[half_idx * 32..(half_idx + 1) * 32])
            .try_into()
            .expect("32-byte half");
        // `Helium #91 HIGH-01`: finalize in place via `&mut self` so `h` is never
        // copied to a temporary by-value slot (eliminating moved-from state).
        h.finalize_into_in_place(dst);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use x25519_dalek::{PublicKey, StaticSecret};

    fn test_seed_from_words(words: &[u32; 16]) -> [u8; 64] {
        let mut out = [0u8; 64];
        condition_trng_words_512(words, &mut out);
        out
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum MockPhase {
        Idle,
        X25519,
        FinishingM2i,
    }

    struct MockAsyncPke {
        polls_needed: usize,
        m2i_polls_needed: usize,
        two_phase: bool,
        phase: MockPhase,
        polls_left: usize,
        stalled: bool,
        stall_on_m2i: bool,
        fail_start_m2i: bool,
        m2i_starts: usize,
        finishes: usize,
        resets: usize,
        pending_res: Option<Result<[u8; 32], CryptoError>>,
    }

    impl MockAsyncPke {
        fn new(polls_needed: usize) -> Self {
            Self {
                polls_needed,
                m2i_polls_needed: 0,
                two_phase: false,
                phase: MockPhase::Idle,
                polls_left: 0,
                stalled: false,
                stall_on_m2i: false,
                fail_start_m2i: false,
                m2i_starts: 0,
                finishes: 0,
                resets: 0,
                pending_res: None,
            }
        }

        fn new_two_phase(polls_needed: usize, m2i_polls_needed: usize) -> Self {
            Self {
                polls_needed,
                m2i_polls_needed,
                two_phase: true,
                phase: MockPhase::Idle,
                polls_left: 0,
                stalled: false,
                stall_on_m2i: false,
                fail_start_m2i: false,
                m2i_starts: 0,
                finishes: 0,
                resets: 0,
                pending_res: None,
            }
        }
    }

    impl PkeHwBackend for MockAsyncPke {
        fn start_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<(), CryptoError> {
            assert_eq!(self.phase, MockPhase::Idle);
            let secret = StaticSecret::from(*sk);
            let ss = *secret.diffie_hellman(&PublicKey::from(*peer_pk)).as_bytes();
            self.pending_res = Some(if is_all_zero_ct(&ss) {
                Err(CryptoError::InvalidInput)
            } else {
                Ok(ss)
            });
            self.phase = MockPhase::X25519;
            self.polls_left = self.polls_needed;
            Ok(())
        }

        fn is_done(&mut self) -> bool {
            if self.stalled || self.phase == MockPhase::Idle || self.pending_res.is_none() {
                return false;
            }
            if self.polls_left > 0 {
                self.polls_left -= 1;
                return false;
            }
            true
        }

        fn needs_async_m2i(&self) -> bool {
            self.two_phase
        }

        fn start_finish_m2i(&mut self) -> Result<(), CryptoError> {
            assert!(self.two_phase);
            assert_eq!(self.phase, MockPhase::X25519);
            assert_eq!(self.polls_left, 0);
            self.m2i_starts += 1;
            if self.fail_start_m2i {
                self.fail_start_m2i = false;
                return Err(CryptoError::HardwareFault);
            }
            self.phase = MockPhase::FinishingM2i;
            self.polls_left = self.m2i_polls_needed;
            if self.stall_on_m2i {
                self.stalled = true;
            }
            Ok(())
        }

        fn finish_x25519(&mut self) -> Result<[u8; 32], CryptoError> {
            if self.two_phase {
                assert_eq!(self.phase, MockPhase::FinishingM2i);
            } else {
                assert_eq!(self.phase, MockPhase::X25519);
            }
            assert_eq!(self.polls_left, 0);
            self.phase = MockPhase::Idle;
            self.finishes += 1;
            self.pending_res.take().ok_or(CryptoError::HardwareFault)?
        }

        fn reset_and_wipe(&mut self) {
            self.resets += 1;
            self.stalled = false;
            self.stall_on_m2i = false;
            self.phase = MockPhase::Idle;
            self.polls_left = 0;
            self.pending_res = None;
        }
    }

    #[test]
    fn async_pke_is_genuinely_nonblocking_warms_pool_cancels_and_rejects_zero() {
        let seed = test_seed_from_words(&[0x1234_5678u32; 16]);
        let mut pke =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(6), &seed, 100).unwrap();
        assert_eq!(pke.warm_pool(16).unwrap(), 16);
        assert_eq!(pke.pool_len(), 16);

        let (sk_a, pk_a) = pke.generate_ephemeral().unwrap();
        let (sk_b, pk_b) = pke.generate_ephemeral().unwrap();
        assert_eq!(pke.pool_len(), 14);

        let j1 = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        assert_eq!(pke.poll_x25519(j1), CryptoPoll::Pending);

        let j2 = pke.submit_x25519(&sk_b, &pk_a).unwrap();
        let j_cancel = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        let jz = pke.submit_x25519(&sk_a, &[0u8; 32]).unwrap();
        assert_eq!(pke.queue_depth(), 4);
        assert_eq!(pke.poll_x25519(j1), CryptoPoll::Pending);
        assert_eq!(pke.poll_x25519(j2), CryptoPoll::Pending);

        pke.cancel_x25519(j_cancel);
        assert_eq!(pke.queue_depth(), 3);

        let mut ss1 = None;
        let mut ss2 = None;
        let mut z_res = None;
        for _ in 0..40 {
            if ss1.is_none() {
                if let CryptoPoll::Ready(Ok(s)) = pke.poll_x25519(j1) {
                    ss1 = Some(s);
                }
            }
            if ss2.is_none() {
                if let CryptoPoll::Ready(Ok(s)) = pke.poll_x25519(j2) {
                    ss2 = Some(s);
                }
            }
            if z_res.is_none() {
                if let CryptoPoll::Ready(r) = pke.poll_x25519(jz) {
                    z_res = Some(r);
                }
            }
        }
        assert_eq!(ss1.unwrap(), ss2.unwrap());
        assert_eq!(z_res, Some(Err(CryptoError::InvalidInput)));
        assert_eq!(pke.queue_depth(), 0);

        for t in 0..24u64 {
            pke.tick(200 + t);
        }
        assert!(pke.pool_len() >= 16);
        assert_eq!(pke.queue_capacity(), X25519_QUEUE_CAP);
    }

    #[test]
    fn pke_hang_timeout_resets_hardware_and_recovers_queue() {
        let seed = test_seed_from_words(&[0x9abc_def0u32; 16]);
        let mut pke =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(2), &seed, 1000).unwrap();
        assert_eq!(pke.warm_pool(4).unwrap(), 4);
        let (sk_a, pk_a) = pke.generate_ephemeral().unwrap();
        let (sk_b, pk_b) = pke.generate_ephemeral().unwrap();

        // Wedge hardware on job 1, queue healthy job 2 behind it!
        pke.hw.stalled = true;
        let j1 = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        let j2 = pke.submit_x25519(&sk_b, &pk_a).unwrap();

        // Still pending at +49 ms
        pke.tick(1049);
        assert_eq!(pke.poll_x25519(j1), CryptoPoll::Pending);
        assert_eq!(pke.timeout_count(), 0);

        // At +50 ms: timeout fires, resets hardware, fails j1 cleanly, and dispatches j2!
        pke.tick(1050);
        assert_eq!(pke.timeout_count(), 1);
        assert_eq!(pke.hw.resets, 1);
        assert_eq!(
            pke.poll_x25519(j1),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );

        // j2 completes normally after recovery!
        let mut got = None;
        for i in 0..10u64 {
            pke.tick(1051 + i);
            if let CryptoPoll::Ready(Ok(ss)) = pke.poll_x25519(j2) {
                got = Some(ss);
                break;
            }
        }
        let expected = *StaticSecret::from(sk_b)
            .diffie_hellman(&PublicKey::from(pk_a))
            .as_bytes();
        assert_eq!(got, Some(expected));
    }

    #[test]
    fn rfc6979_kat_digest_matches_sha256_test() {
        assert_eq!(bao1x_zkne_sym::sha256(b"test"), RFC6979_P256_KAT_Z);
    }

    #[test]
    fn try_init_in_place_and_compact_slot_layout() {
        assert_eq!(core::mem::size_of::<PkeJobSlot>(), 72);
        let seed = test_seed_from_words(&[0x7777_8888u32; 16]);
        let mut slot = core::mem::MaybeUninit::<PkeEphemeralX25519<MockAsyncPke>>::uninit();
        let pke = unsafe {
            PkeEphemeralX25519::try_init_in_place(&mut slot, MockAsyncPke::new_two_phase(1, 1), &seed, 42)
                .unwrap()
        };
        assert_eq!(pke.pool_len(), 0);
        assert_eq!(pke.queue_depth(), 0);
        assert_eq!(pke.warm_pool(2), Ok(2));
        let (sk_a, pk_a) = pke.generate_ephemeral().unwrap();
        let (sk_b, pk_b) = pke.generate_ephemeral().unwrap();
        let j1 = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        let mut got = None;
        for t in 43..60u64 {
            pke.tick(t);
            if let CryptoPoll::Ready(r) = pke.poll_x25519(j1) {
                got = Some(r);
                break;
            }
        }
        let expected = *StaticSecret::from(sk_a)
            .diffie_hellman(&PublicKey::from(pk_b))
            .as_bytes();
        assert_eq!(got, Some(Ok(expected)));
        let _ = (sk_b, pk_a);
        unsafe { core::ptr::drop_in_place(slot.as_mut_ptr()) };
    }

    #[test]
    fn ct_mont_u25519_matches_big_int_mod_p() {
        const P_LIMBS: [u32; 8] = [
            0xFFFF_FFED,
            0xFFFF_FFFF,
            0xFFFF_FFFF,
            0xFFFF_FFFF,
            0xFFFF_FFFF,
            0xFFFF_FFFF,
            0xFFFF_FFFF,
            0x7FFF_FFFF,
        ];

        /// Exact independent reference: computes `(u_masked * 2^256) mod (2^255 - 19)` via
        /// 512-bit schoolbook binary long division (makes zero assumptions about `2^256 ≡ 38`).
        fn ref_mont_u25519(u_le: &[u8; 32]) -> [u32; 8] {
            let mut u = *u_le;
            u[31] &= 0x7F; // RFC 7748 §5: clear MSB bit 255

            let mut rem = [0u32; 9]; // 288-bit remainder
            // Feed 512 bits of `(u << 256)` from MSB (bit 511) down to LSB (bit 0).
            for bit_idx in (0..512usize).rev() {
                let in_bit = if bit_idx >= 256 {
                    let b = bit_idx - 256;
                    ((u[b / 8] >> (b % 8)) & 1) as u32
                } else {
                    0u32
                };
                // rem = (rem << 1) | in_bit
                let mut c = in_bit;
                for limb in &mut rem {
                    let next_c = *limb >> 31;
                    *limb = (*limb << 1) | c;
                    c = next_c;
                }
                assert_eq!(c, 0);

                // Compare rem >= P_LIMBS
                let ge_p = if rem[8] != 0 {
                    true
                } else {
                    let mut ge = true;
                    for i in (0..8).rev() {
                        if rem[i] != P_LIMBS[i] {
                            ge = rem[i] > P_LIMBS[i];
                            break;
                        }
                    }
                    ge
                };

                if ge_p {
                    let mut borrow: u64 = 0;
                    for i in 0..9 {
                        let p_i = if i < 8 { P_LIMBS[i] as u64 } else { 0u64 };
                        let d = (rem[i] as u64).wrapping_sub(p_i).wrapping_sub(borrow);
                        rem[i] = d as u32;
                        borrow = (d >> 63) & 1;
                    }
                    assert_eq!(borrow, 0);
                }
            }
            assert_eq!(rem[8], 0);
            [
                rem[0], rem[1], rem[2], rem[3], rem[4], rem[5], rem[6], rem[7],
            ]
        }

        /// Exact `(u_masked * 38) mod p` cross-check using `u128` 2-limb chunks + 32-bit limbs.
        fn is_strictly_less_than_p(x: &[u32; 8]) -> bool {
            for i in (0..8).rev() {
                if x[i] != P_LIMBS[i] {
                    return x[i] < P_LIMBS[i];
                }
            }
            false
        }

        fn u32_to_le_bytes(v: u32) -> [u8; 32] {
            let mut out = [0u8; 32];
            out[0..4].copy_from_slice(&v.to_le_bytes());
            out
        }

        // Exact known Montgomery constants checked explicitly:
        // 0 -> 0
        assert_eq!(ct_mont_u25519(&[0u8; 32]), [0u32; 8]);
        // 1 -> 38 (0x26)
        assert_eq!(ct_mont_u25519(&u32_to_le_bytes(1)), [38, 0, 0, 0, 0, 0, 0, 0]);
        // 9 (X25519 basepoint) -> 9 * 38 = 342 = 0x0000_0156
        assert_eq!(
            ct_mont_u25519(&X25519_BASEPOINT),
            [0x0000_0156, 0, 0, 0, 0, 0, 0, 0]
        );
        // 121665 (a24) -> 121665 * 38 = 4623270 = 0x0046_8BA6
        assert_eq!(
            ct_mont_u25519(&u32_to_le_bytes(121_665)),
            [0x0046_8BA6, 0, 0, 0, 0, 0, 0, 0]
        );

        // Boundary inputs: p - 1, p, p + 1, 2^255 - 1, 2^255, 2^255 + 9, 2^256 - 1, 0x7F..FF, 0xFF..FF
        let mut p_minus_1 = [0xFFu8; 32];
        p_minus_1[0] = 0xEC;
        p_minus_1[31] = 0x7F;
        let mut p_exact = [0xFFu8; 32];
        p_exact[0] = 0xED;
        p_exact[31] = 0x7F;
        let mut p_plus_1 = [0xFFu8; 32];
        p_plus_1[0] = 0xEE;
        p_plus_1[31] = 0x7F;
        let mut max_255 = [0xFFu8; 32];
        max_255[31] = 0x7F;
        let mut bit255_only = [0u8; 32];
        bit255_only[31] = 0x80;
        let mut bit255_plus_9 = X25519_BASEPOINT;
        bit255_plus_9[31] = 0x80;

        // Stress inputs where `(u * 38) & (2^255 - 1) + top * 19` overflows bit 255 (>= 2^255),
        // exercising the full 256-bit borrow path in the final conditional subtraction!
        // Compute `u = (k * 2^255 - 2) / 38` for `k = 5` and `k = 24` (both exact integer quotients).
        let make_fold_overflow_u = |k: u32| -> [u8; 32] {
            // Numerator = k * 2^255 - 2 = (k - 1) * 2^255 + (2^255 - 2)
            let mut q = [0u32; 8];
            // Top limb above bit 255 has value `(k - 1) >> 1` if we treat 256-bit limbs:
            // Bit 255..287 = (k - 1) shifted left by 255 => word 8 = (k - 1) >> 1, word 7 bit 31 = (k - 1) & 1.
            let num8 = ((k - 1) >> 1) as u64;
            let num7 = (((k - 1) & 1) << 31) | 0x7FFF_FFFFu32;
            let mut rem = num8 % 38;
            for i in (0..8).rev() {
                let limb = match i {
                    7 => num7,
                    0 => 0xFFFF_FFFE,
                    _ => 0xFFFF_FFFF,
                };
                let cur = (rem << 32) | (limb as u64);
                q[i] = (cur / 38) as u32;
                rem = cur % 38;
            }
            assert_eq!(rem, 0, "expected exact divisibility by 38");
            let mut out = [0u8; 32];
            for i in 0..8 {
                out[i * 4..i * 4 + 4].copy_from_slice(&q[i].to_le_bytes());
            }
            out
        };
        let overflow_k5 = make_fold_overflow_u(5);
        let overflow_k24 = make_fold_overflow_u(24);
        assert_eq!(ct_mont_u25519(&overflow_k5), [93, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(ct_mont_u25519(&overflow_k24), [454, 0, 0, 0, 0, 0, 0, 0]);

        let cases: &[[u8; 32]] = &[
            [0u8; 32],
            u32_to_le_bytes(1),
            X25519_BASEPOINT,
            u32_to_le_bytes(121_665),
            p_minus_1,
            p_exact,
            p_plus_1,
            max_255,
            [0x7Fu8; 32],
            [0xFFu8; 32],
            bit255_only,
            bit255_plus_9,
            overflow_k5,
            overflow_k24,
            RFC7748_V1_U,
            RFC7748_V2_U,
            RFC7748_ALICE_PK,
            RFC7748_BOB_PK,
            RFC7748_V1_EXP,
            RFC7748_V2_EXP,
            RFC7748_DH_EXP,
        ];

        for u in cases {
            let got = ct_mont_u25519(u);
            let exp = ref_mont_u25519(u);
            assert_eq!(got, exp, "mismatch for u={u:02x?}");
            assert!(is_strictly_less_than_p(&got), "result not < p for u={u:02x?}");
        }

        // Exact boundary checks: p -> 0, p + 1 -> 38, 2^255 - 1 -> 18 * 38 = 684, 2^256 - 1 -> 684.
        assert_eq!(ct_mont_u25519(&p_exact), [0u32; 8]);
        assert_eq!(ct_mont_u25519(&p_plus_1), [38, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(ct_mont_u25519(&max_255), [684, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(ct_mont_u25519(&[0xFFu8; 32]), [684, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(ct_mont_u25519(&bit255_only), [0u32; 8]);
        assert_eq!(
            ct_mont_u25519(&bit255_plus_9),
            [0x0000_0156, 0, 0, 0, 0, 0, 0, 0]
        );

        // 256 deterministic pseudo-random vectors covering full 256-bit space (bit 255 clear & set).
        let mut state: u64 = 0x243F_6A88_85A3_08D3;
        for _ in 0..256 {
            let mut u = [0u8; 32];
            for chunk in u.chunks_exact_mut(8) {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                chunk.copy_from_slice(&state.to_le_bytes());
            }
            let got = ct_mont_u25519(&u);
            let exp = ref_mont_u25519(&u);
            assert_eq!(got, exp);
            assert!(is_strictly_less_than_p(&got));
        }
    }

    #[test]
    fn try_new_with_kat_rejects_sticky_hw_error_low4() {
        struct StickyErrPke {
            inner: MockAsyncPke,
        }
        impl PkeHwBackend for StickyErrPke {
            fn start_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<(), CryptoError> {
                self.inner.start_x25519(sk, peer_pk)
            }
            fn is_done(&mut self) -> bool {
                self.inner.is_done()
            }
            fn needs_async_m2i(&self) -> bool {
                self.inner.needs_async_m2i()
            }
            fn start_finish_m2i(&mut self) -> Result<(), CryptoError> {
                self.inner.start_finish_m2i()
            }
            fn finish_x25519(&mut self) -> Result<[u8; 32], CryptoError> {
                self.inner.finish_x25519()
            }
            fn reset_and_wipe(&mut self) {
                self.inner.reset_and_wipe()
            }
            fn has_hw_error(&self) -> bool {
                true
            }
        }

        let seed = test_seed_from_words(&[0x4242_4242u32; 16]);
        let hw = StickyErrPke {
            inner: MockAsyncPke::new_two_phase(1, 1),
        };
        assert!(matches!(
            PkeEphemeralX25519::try_new_with_kat(hw, &seed, 0),
            Err(CryptoError::HardwareFault)
        ));
    }

    #[test]
    fn quiesce_for_sce_drains_inflight_op_to_idle_and_reseed_diverges_keys() {
        let seed = test_seed_from_words(&[0x55AA_1234u32; 16]);
        let mut pke1 =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(4), &seed, 10).unwrap();
        let mut pke2 =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(4), &seed, 10).unwrap();

        // Start a background pool refill via tick(), then verify quiesce_for_sce() drains it
        // cleanly to ActivePkeOp::Idle without dispatching another op.
        pke1.tick(11);
        assert!(matches!(pke1.active, ActivePkeOp::PoolRefill { .. }));
        assert_eq!(pke1.quiesce_for_sce(), Ok(()));
        assert!(matches!(pke1.active, ActivePkeOp::Idle));
        assert_eq!(pke1.pool_len(), 1);

        // Start a handshake op (warm 1 extra key so pool_len == 1 after popping 1 key),
        // quiesce, verify SCE is idle and job result is ready.
        assert_eq!(pke1.warm_pool(2), Ok(1));
        let (sk_a, pk_a) = pke1.generate_ephemeral().unwrap();
        assert_eq!(pke1.pool_len(), 1);
        assert!(pke1.ready_for_handshake());
        let j1 = pke1.submit_x25519(&sk_a, &pk_a).unwrap();
        assert!(matches!(pke1.active, ActivePkeOp::Handshake { .. }));
        assert_eq!(pke1.quiesce_for_sce(), Ok(()));
        assert!(matches!(pke1.active, ActivePkeOp::Idle));
        let expected = *StaticSecret::from(sk_a)
            .diffie_hellman(&PublicKey::from(pk_a))
            .as_bytes();
        assert_eq!(pke1.poll_x25519(j1), CryptoPoll::Ready(Ok(expected)));

        // Reseeding pke_b's DRBG diverges its generated ephemeral key from an un-reseeded pke_a.
        let mut pke_a =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(1), &seed, 10).unwrap();
        let mut pke_b =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(1), &seed, 10).unwrap();
        pke_b.reseed_rng_512(&[0xA5u8; 64]);
        assert_eq!(pke_a.warm_pool(1), Ok(1));
        assert_eq!(pke_b.warm_pool(1), Ok(1));
        let (sk1, _) = pke_a.generate_ephemeral().unwrap();
        let (sk2, _) = pke_b.generate_ephemeral().unwrap();
        assert_ne!(sk1, sk2);

        // Drain on idle is a no-op Ok(()).
        assert_eq!(pke2.quiesce_for_sce(), Ok(()));
    }

    #[test]
    fn generate_ephemeral_is_nonblocking_and_alternates_refill_under_load() {
        let seed = test_seed_from_words(&[0xCAFE_BABEu32; 16]);
        let mut pke =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(1), &seed, 100).unwrap();
        assert_eq!(pke.queue_capacity(), X25519_QUEUE_CAP);
        assert_eq!(pke.pool_len(), 0);
        assert!(!pke.ready_for_handshake());

        // Even with hardware stalled, generate_ephemeral() must NEVER spin-block when pool is empty:
        // it kicks an async PoolRefill and immediately returns Err(CryptoError::QueueFull).
        pke.hw.stalled = true;
        assert_eq!(pke.generate_ephemeral(), Err(CryptoError::QueueFull));
        assert!(matches!(pke.active, ActivePkeOp::PoolRefill { .. }));
        assert_eq!(pke.pool_len(), 0);
        assert!(!pke.ready_for_handshake());

        // Unstall hardware and advance asynchronously via tick() -> pool populates without blocking!
        pke.hw.stalled = false;
        pke.tick(101); // polls_left 1 -> 0
        assert_eq!(pke.pool_len(), 0);
        pke.tick(102); // is_done == true -> pool_len = 1, starts next async PoolRefill
        assert_eq!(pke.pool_len(), 1);
        assert!(pke.ready_for_handshake());

        let (sk_a, pk_a) = pke.generate_ephemeral().unwrap();
        let expected_pk_a = *PublicKey::from(&StaticSecret::from(sk_a)).as_bytes();
        assert_eq!(pk_a, expected_pk_a);
        assert_eq!(pke.pool_len(), 0);
        assert!(!pke.ready_for_handshake());

        // `OPT-1.3b`: Whenever `pool_len == 0`, even `submit_x25519` (`dispatch_next(false)`)
        // MUST start `PoolRefill` immediately so `pool_len` never stalls at 0, and then
        // strictly alternate 1 `Handshake` DH : 1 `PoolRefill` while `pool_len < 4`!
        let mut pke2 =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(4), &seed, 200).unwrap();
        assert_eq!(pke2.warm_pool(2), Ok(2));
        let (sk1, pk1) = pke2.generate_ephemeral().unwrap();
        let (sk2, pk2) = pke2.generate_ephemeral().unwrap();
        assert_eq!(pke2.pool_len(), 0);
        assert!(!pke2.ready_for_handshake());

        // Submit 4 handshakes back-to-back while pool is empty: polls_needed=4 guarantees
        // the immediate `PoolRefill` stays in flight across all 4 submits!
        let mut jobs = [JobId(0); 4];
        for j in &mut jobs {
            *j = pke2.submit_x25519(&sk1, &pk2).unwrap();
        }
        assert!(matches!(pke2.active, ActivePkeOp::PoolRefill { .. }));
        assert_eq!(pke2.pool_len(), 0);

        // Advance until PoolRefill #1 finishes (pool_len -> 1) -> MUST alternate to DH #1!
        let mut t = 201u64;
        while matches!(pke2.active, ActivePkeOp::PoolRefill { .. }) {
            pke2.tick(t);
            t += 1;
        }
        assert!(matches!(pke2.active, ActivePkeOp::Handshake { .. }));
        assert_eq!(pke2.pool_len(), 1);
        assert!(pke2.ready_for_handshake());

        // Advance until DH #1 finishes -> MUST alternate back to PoolRefill #2!
        while matches!(pke2.active, ActivePkeOp::Handshake { .. }) {
            pke2.tick(t);
            t += 1;
        }
        assert!(matches!(pke2.active, ActivePkeOp::PoolRefill { .. }));
        assert_eq!(pke2.pool_len(), 1);

        // Advance until PoolRefill #2 finishes (pool_len -> 2) -> MUST alternate to DH #2!
        while matches!(pke2.active, ActivePkeOp::PoolRefill { .. }) {
            pke2.tick(t);
            t += 1;
        }
        assert!(matches!(pke2.active, ActivePkeOp::Handshake { .. }));
        assert_eq!(pke2.pool_len(), 2);

        // Drain remaining jobs and verify every DH matches RFC 7748 and pool kept refilling.
        for _ in 0..80 {
            pke2.tick(t);
            t += 1;
        }
        let expected_ss = *StaticSecret::from(sk1)
            .diffie_hellman(&PublicKey::from(pk2))
            .as_bytes();
        for j in jobs {
            assert_eq!(pke2.poll_x25519(j), CryptoPoll::Ready(Ok(expected_ss)));
        }
        assert!(pke2.pool_len() >= 4);

        // Verify all async queue slots work and the next submit returns QueueFull.
        let mut pke3 =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new(10), &seed, 300).unwrap();
        let mut ids = [JobId(0); X25519_QUEUE_CAP];
        for id in &mut ids {
            *id = pke3.submit_x25519(&sk2, &pk1).unwrap();
        }
        assert_eq!(pke3.queue_depth(), X25519_QUEUE_CAP);
        assert_eq!(pke3.submit_x25519(&sk2, &pk1), Err(CryptoError::QueueFull));
        for id in ids {
            pke3.cancel_x25519(id);
        }
    }

    #[test]
    fn two_phase_async_m2i_state_machine_and_rfc7748_kats() {
        let seed = test_seed_from_words(&[0x1357_9BDFu32; 16]);
        // Boot KAT (RFC 7748 §6.1 Test Vector 1) must traverse BOTH phases (`X25519 -> FinishingM2i -> Complete`).
        let mut pke =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new_two_phase(3, 2), &seed, 100)
                .unwrap();
        assert_eq!(pke.hw.m2i_starts, 1);
        assert_eq!(pke.hw.finishes, 1);
        assert_eq!(pke.hw.phase, MockPhase::Idle);

        // Warm 2 pool keys via 2-phase `run_blocking_once`.
        assert_eq!(pke.warm_pool(2).unwrap(), 2);
        assert_eq!(pke.hw.m2i_starts, 3);
        assert_eq!(pke.hw.finishes, 3);

        // Submit RFC 7748 §6.1 Test Vector 1, Test Vector 2, and all-zero peer key.
        let j_v1 = pke.submit_x25519(&RFC7748_V1_SK, &RFC7748_V1_U).unwrap();
        let j_v2 = pke.submit_x25519(&RFC7748_V2_SK, &RFC7748_V2_U).unwrap();
        let j_zero = pke.submit_x25519(&RFC7748_V1_SK, &[0u8; 32]).unwrap();

        // Phase 1 (`X25519`): 3 pending polls -> 4th poll triggers `start_finish_m2i` and YIELDS!
        assert!(matches!(
            pke.active,
            ActivePkeOp::Handshake {
                m2i_phase: false,
                ..
            }
        ));
        assert_eq!(pke.hw.phase, MockPhase::X25519);
        // Note: `submit_x25519(j_v2)` and `submit_x25519(j_zero)` each called `reap_or_timeout()`
        // (consuming 2 of the 3 Phase-1 polls). 1 Phase-1 poll remains before `is_done() == true`.
        assert_eq!(pke.poll_x25519(j_v1), CryptoPoll::Pending);
        assert!(matches!(
            pke.active,
            ActivePkeOp::Handshake {
                m2i_phase: false,
                ..
            }
        ));

        // Next poll: Phase 1 finishes -> kicks `EDM2I` (`m2i_phase = true`) and yields immediately!
        assert_eq!(pke.poll_x25519(j_v1), CryptoPoll::Pending);
        assert!(matches!(
            pke.active,
            ActivePkeOp::Handshake {
                m2i_phase: true,
                ..
            }
        ));
        assert_eq!(pke.hw.phase, MockPhase::FinishingM2i);
        assert_eq!(pke.hw.m2i_starts, 4);

        // Phase 2 (`FinishingM2i`): 2 pending polls -> 3rd poll completes `j_v1` with RFC 7748 V1!
        assert_eq!(pke.poll_x25519(j_v1), CryptoPoll::Pending);
        assert_eq!(pke.poll_x25519(j_v1), CryptoPoll::Pending);
        assert_eq!(pke.poll_x25519(j_v1), CryptoPoll::Ready(Ok(RFC7748_V1_EXP)));

        // Advance `j_v2` and `j_zero` asynchronously via `tick()`.
        let mut t = 101u64;
        let mut got_v2 = None;
        let mut got_zero = None;
        for _ in 0..40 {
            pke.tick(t);
            t += 1;
            if got_v2.is_none() {
                if let CryptoPoll::Ready(r) = pke.poll_x25519(j_v2) {
                    got_v2 = Some(r);
                }
            }
            if got_zero.is_none() {
                if let CryptoPoll::Ready(r) = pke.poll_x25519(j_zero) {
                    got_zero = Some(r);
                }
            }
        }
        assert_eq!(got_v2, Some(Ok(RFC7748_V2_EXP)));
        assert_eq!(got_zero, Some(Err(CryptoError::InvalidInput)));
        assert_eq!(pke.queue_depth(), 0);

        // Verify `PoolRefill` also transitions `m2i_phase: false -> true -> Idle` cleanly and
        // `quiesce_for_sce()` drains cleanly from BOTH Phase 1 and Phase 2!
        assert_eq!(pke.quiesce_for_sce(), Ok(()));
        assert!(matches!(pke.active, ActivePkeOp::Idle));
        let pool_before = pke.pool_len();
        pke.tick(t); // Starts `PoolRefill` in Phase 1 (`m2i_phase: false`)
        assert!(matches!(
            pke.active,
            ActivePkeOp::PoolRefill {
                m2i_phase: false,
                ..
            }
        ));
        assert_eq!(pke.quiesce_for_sce(), Ok(()));
        assert!(matches!(pke.active, ActivePkeOp::Idle));
        assert_eq!(pke.pool_len(), pool_before + 1);

        // Start another `PoolRefill`, step it into `m2i_phase: true`, then `quiesce_for_sce()`!
        let pool_before2 = pke.pool_len();
        pke.tick(t + 1);
        for step in 0..10 {
            if matches!(
                pke.active,
                ActivePkeOp::PoolRefill {
                    m2i_phase: true,
                    ..
                }
            ) {
                break;
            }
            pke.tick(t + 2 + step);
        }
        assert!(matches!(
            pke.active,
            ActivePkeOp::PoolRefill {
                m2i_phase: true,
                ..
            }
        ));
        assert_eq!(pke.hw.phase, MockPhase::FinishingM2i);
        assert_eq!(pke.quiesce_for_sce(), Ok(()));
        assert!(matches!(pke.active, ActivePkeOp::Idle));
        assert_eq!(pke.pool_len(), pool_before2 + 1);
    }

    #[test]
    fn two_phase_timeout_during_m2i_phase_resets_and_recovers() {
        let seed = test_seed_from_words(&[0xDEAD_BEEFu32; 16]);
        let mut pke =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new_two_phase(2, 2), &seed, 1000)
                .unwrap();
        assert_eq!(pke.warm_pool(4).unwrap(), 4);
        let (sk_a, pk_a) = pke.generate_ephemeral().unwrap();
        let (sk_b, pk_b) = pke.generate_ephemeral().unwrap();

        // Arm stall specifically for Phase 2 (`EDM2I`), submit `j1` and `j2` at t=1000.
        pke.hw.stall_on_m2i = true;
        let j1 = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        let j2 = pke.submit_x25519(&sk_b, &pk_a).unwrap();

        // Advance Phase 1 (`X25519`) to completion -> enters `m2i_phase: true` and stalls!
        let mut t = 1001u64;
        while !matches!(
            pke.active,
            ActivePkeOp::Handshake {
                m2i_phase: true,
                ..
            }
        ) {
            pke.tick(t);
            t += 1;
            assert!(t < 1010);
        }
        let m2i_started = t - 1;
        assert_eq!(pke.hw.phase, MockPhase::FinishingM2i);
        assert!(pke.hw.stalled);

        // Per-phase 50 ms timeout (`F-13` / Wave 27) is measured from `m2i_started`:
        // still Pending at `m2i_started + 49`!
        pke.tick(m2i_started + PKE_OP_TIMEOUT_MS - 1);
        assert_eq!(pke.poll_x25519(j1), CryptoPoll::Pending);
        assert_eq!(pke.timeout_count(), 0);
        assert_eq!(pke.hw.resets, 0);

        // At `m2i_started + 50`: timeout fires during `m2i_phase`, resets hardware, fails `j1`, dispatches `j2`!
        pke.tick(m2i_started + PKE_OP_TIMEOUT_MS);
        assert_eq!(pke.timeout_count(), 1);
        assert_eq!(pke.hw.resets, 1);
        assert_eq!(
            pke.poll_x25519(j1),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );

        // `j2` completes cleanly across both phases after recovery!
        let mut got = None;
        for i in 0..20u64 {
            pke.tick(m2i_started + PKE_OP_TIMEOUT_MS + 1 + i);
            if let CryptoPoll::Ready(Ok(ss)) = pke.poll_x25519(j2) {
                got = Some(ss);
                break;
            }
        }
        let expected = *StaticSecret::from(sk_b)
            .diffie_hellman(&PublicKey::from(pk_a))
            .as_bytes();
        assert_eq!(got, Some(expected));

        // Also verify `start_finish_m2i()` returning `Err(HardwareFault)` resets hardware,
        // fails the active job cleanly, and lets the next queued job succeed!
        assert_eq!(pke.quiesce_for_sce(), Ok(()));
        let resets_before = pke.hw.resets;
        pke.hw.fail_start_m2i = true;
        let j3 = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        let j4 = pke.submit_x25519(&sk_b, &pk_a).unwrap();
        let mut r3 = None;
        let mut r4 = None;
        for i in 0..30u64 {
            pke.tick(1100 + i);
            if r3.is_none() {
                if let CryptoPoll::Ready(r) = pke.poll_x25519(j3) {
                    r3 = Some(r);
                }
            }
            if r4.is_none() {
                if let CryptoPoll::Ready(r) = pke.poll_x25519(j4) {
                    r4 = Some(r);
                }
            }
        }
        assert_eq!(r3, Some(Err(CryptoError::HardwareFault)));
        assert_eq!(r4, Some(Ok(expected)));
        assert_eq!(pke.hw.resets, resets_before + 1);
    }

    #[test]
    fn two_phase_cancellation_during_m2i_phase_wipes_and_advances_queue() {
        let seed = test_seed_from_words(&[0xCAFE_F00Du32; 16]);
        let mut pke =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new_two_phase(2, 4), &seed, 500)
                .unwrap();
        assert_eq!(pke.warm_pool(4).unwrap(), 4);
        let (sk_a, pk_a) = pke.generate_ephemeral().unwrap();
        let (sk_b, pk_b) = pke.generate_ephemeral().unwrap();

        let j1 = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        let j2 = pke.submit_x25519(&sk_b, &pk_a).unwrap();
        assert_eq!(pke.queue_depth(), 2);

        // Advance `j1` into `m2i_phase == true` (`MockPhase::FinishingM2i`).
        let mut t = 501u64;
        while !matches!(
            pke.active,
            ActivePkeOp::Handshake {
                m2i_phase: true,
                ..
            }
        ) {
            pke.tick(t);
            t += 1;
            assert!(t < 510);
        }
        assert_eq!(pke.hw.phase, MockPhase::FinishingM2i);

        // Cancel `j1` right in the middle of `m2i_phase`!
        let j1_slot = match pke.active {
            ActivePkeOp::Handshake { slot_idx, .. } => slot_idx,
            _ => panic!("expected active Handshake in m2i_phase"),
        };
        pke.cancel_x25519(j1);
        assert!(matches!(pke.jobs[j1_slot].state, PkeSlotState::CancelledRunning));
        assert_eq!(pke.queue_depth(), 1);
        assert_eq!(
            pke.poll_x25519(j1),
            CryptoPoll::Ready(Err(CryptoError::UnknownJob))
        );
        // Hardware must still be finishing `j1`'s `EDM2I`, not prematurely starting `j2`.
        assert_eq!(pke.hw.phase, MockPhase::FinishingM2i);

        // Advance ticks until `j1`'s `EDM2I` drains, clears `j1_slot`, and `j2` completes!
        let mut got_j2 = None;
        for _ in 0..30 {
            pke.tick(t);
            t += 1;
            if let CryptoPoll::Ready(r) = pke.poll_x25519(j2) {
                got_j2 = Some(r);
                break;
            }
        }
        let expected = *StaticSecret::from(sk_b)
            .diffie_hellman(&PublicKey::from(pk_a))
            .as_bytes();
        assert_eq!(got_j2, Some(Ok(expected)));
        assert!(matches!(pke.jobs[j1_slot].state, PkeSlotState::Empty));
        assert_eq!(pke.queue_depth(), 0);

        // Also verify cancelling during Phase 1 (`m2i_phase == false`) cleanly drains
        // through Phase 2 without wedging the subsequent job.
        assert_eq!(pke.quiesce_for_sce(), Ok(()));
        let j3 = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        let j4 = pke.submit_x25519(&sk_b, &pk_a).unwrap();
        assert!(matches!(
            pke.active,
            ActivePkeOp::Handshake {
                m2i_phase: false,
                ..
            }
        ));
        pke.cancel_x25519(j3);
        let mut got_j4 = None;
        for _ in 0..30 {
            pke.tick(t);
            t += 1;
            if let CryptoPoll::Ready(r) = pke.poll_x25519(j4) {
                got_j4 = Some(r);
                break;
            }
        }
        assert_eq!(got_j4, Some(Ok(expected)));
        assert_eq!(pke.queue_depth(), 0);
    }

    #[test]
    fn double_cancel_inflight_during_both_phases_preserves_new_job_slot() {
        let seed = test_seed_from_words(&[0xBADC_0FFEu32; 16]);
        let mut pke =
            PkeEphemeralX25519::try_new_with_kat(MockAsyncPke::new_two_phase(3, 3), &seed, 700)
                .unwrap();
        assert_eq!(pke.warm_pool(4).unwrap(), 4);
        let (sk_a, pk_a) = pke.generate_ephemeral().unwrap();
        let (sk_b, pk_b) = pke.generate_ephemeral().unwrap();
        let expected_v2 = RFC7748_V2_EXP;

        // 1. Double-cancel during Phase 1 (`X25519`), then submit a new job (`j_new1`)
        //    and verify `j_new1` cannot inherit the in-flight slot or receive `j1`'s result!
        let j1 = pke.submit_x25519(&sk_a, &pk_b).unwrap();
        let j1_slot = match pke.active {
            ActivePkeOp::Handshake {
                slot_idx,
                job_id,
                m2i_phase: false,
                ..
            } => {
                assert_eq!(job_id, j1);
                slot_idx
            }
            _ => panic!("expected Phase 1 active Handshake"),
        };
        pke.cancel_x25519(j1);
        pke.cancel_x25519(j1); // Second cancel MUST be a no-op!
        assert!(matches!(pke.jobs[j1_slot].state, PkeSlotState::CancelledRunning));
        assert_eq!(pke.jobs[j1_slot].id, j1);

        let j_new1 = pke.submit_x25519(&RFC7748_V2_SK, &RFC7748_V2_U).unwrap();
        assert_ne!(
            pke.jobs[j1_slot].id, j_new1,
            "new job must NOT reuse in-flight CancelledRunning slot"
        );

        let mut t = 701u64;
        let mut got1 = None;
        for _ in 0..40 {
            pke.tick(t);
            t += 1;
            if let CryptoPoll::Ready(r) = pke.poll_x25519(j_new1) {
                got1 = Some(r);
                break;
            }
        }
        assert_eq!(got1, Some(Ok(expected_v2)));
        assert!(matches!(pke.jobs[j1_slot].state, PkeSlotState::Empty));
        assert_eq!(pke.queue_depth(), 0);

        // 2. Double-cancel during Phase 2 (`FinishingM2i`), then submit a new job (`j_new2`)
        //    and verify `j_new2` completes with its own exact shared secret!
        assert_eq!(pke.quiesce_for_sce(), Ok(()));
        let j2 = pke.submit_x25519(&sk_b, &pk_a).unwrap();
        while !matches!(
            pke.active,
            ActivePkeOp::Handshake {
                m2i_phase: true,
                ..
            }
        ) {
            pke.tick(t);
            t += 1;
            assert!(t < 760);
        }
        let j2_slot = match pke.active {
            ActivePkeOp::Handshake {
                slot_idx,
                job_id,
                m2i_phase: true,
                ..
            } => {
                assert_eq!(job_id, j2);
                slot_idx
            }
            _ => panic!("expected Phase 2 active Handshake"),
        };
        assert_eq!(pke.hw.phase, MockPhase::FinishingM2i);

        pke.cancel_x25519(j2);
        pke.cancel_x25519(j2); // Second cancel during FinishingM2i MUST be a no-op!
        assert!(matches!(pke.jobs[j2_slot].state, PkeSlotState::CancelledRunning));
        assert_eq!(pke.jobs[j2_slot].id, j2);

        let j_new2 = pke.submit_x25519(&RFC7748_V2_SK, &RFC7748_V2_U).unwrap();
        assert_ne!(
            pke.jobs[j2_slot].id, j_new2,
            "new job must NOT reuse Phase 2 CancelledRunning slot"
        );

        let mut got2 = None;
        for _ in 0..40 {
            pke.tick(t);
            t += 1;
            if let CryptoPoll::Ready(r) = pke.poll_x25519(j_new2) {
                got2 = Some(r);
                break;
            }
        }
        assert_eq!(got2, Some(Ok(expected_v2)));
        assert!(matches!(pke.jobs[j2_slot].state, PkeSlotState::Empty));
        assert_eq!(pke.queue_depth(), 0);
    }

    #[test]
    fn rfc7748_vectors_and_host_sweep_stub_match_reference() {
        // Cross-check all RFC 7748 §6.1 constants against x25519-dalek.
        assert_eq!(
            *StaticSecret::from(RFC7748_V1_SK)
                .diffie_hellman(&PublicKey::from(RFC7748_V1_U))
                .as_bytes(),
            RFC7748_V1_EXP
        );
        assert_eq!(
            *StaticSecret::from(RFC7748_V2_SK)
                .diffie_hellman(&PublicKey::from(RFC7748_V2_U))
                .as_bytes(),
            RFC7748_V2_EXP
        );
        assert_eq!(
            *PublicKey::from(&StaticSecret::from(RFC7748_ALICE_SK)).as_bytes(),
            RFC7748_ALICE_PK
        );
        assert_eq!(
            *PublicKey::from(&StaticSecret::from(RFC7748_BOB_SK)).as_bytes(),
            RFC7748_BOB_PK
        );
        assert_eq!(
            *StaticSecret::from(RFC7748_ALICE_SK)
                .diffie_hellman(&PublicKey::from(RFC7748_BOB_PK))
                .as_bytes(),
            RFC7748_DH_EXP
        );
        assert_eq!(
            *StaticSecret::from(RFC7748_BOB_SK)
                .diffie_hellman(&PublicKey::from(RFC7748_ALICE_PK))
                .as_bytes(),
            RFC7748_DH_EXP
        );

        // Host stub returns safe 175 MHz baseline without touching MMIO.
        let mut mmio = unsafe { MmioPkeBackend::new() };
        assert_eq!(unsafe { pke_clock_sweep_max_stable(&mut mmio) }, Ok((175, 3, 4)));
    }

    #[test]
    fn pke_clock_sweep_advances_to_300mhz_and_reverts_cleanly_on_fault() {
        struct SweepMockPke {
            inner: MockAsyncPke,
            corrupt_after_finishes: Option<usize>,
            hw_err_after_finishes: Option<usize>,
            hw_err: bool,
            /// Simulates a glitched `PkeQ`/`opt_n0` flip-flop that persists across fast
            /// `reset_and_wipe()` and only recovers when `force_reinit()` triggers `ECINIT` (`L-3`).
            pkeq_glitched: bool,
            glitch_pkeq_at_finish: Option<usize>,
            force_reinits: usize,
        }

        impl SweepMockPke {
            fn new() -> Self {
                Self {
                    inner: MockAsyncPke::new_two_phase(1, 1),
                    corrupt_after_finishes: None,
                    hw_err_after_finishes: None,
                    hw_err: false,
                    pkeq_glitched: false,
                    glitch_pkeq_at_finish: None,
                    force_reinits: 0,
                }
            }
        }

        impl PkeHwBackend for SweepMockPke {
            fn start_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<(), CryptoError> {
                self.inner.start_x25519(sk, peer_pk)
            }
            fn is_done(&mut self) -> bool {
                self.inner.is_done()
            }
            fn needs_async_m2i(&self) -> bool {
                self.inner.needs_async_m2i()
            }
            fn start_finish_m2i(&mut self) -> Result<(), CryptoError> {
                self.inner.start_finish_m2i()
            }
            fn finish_x25519(&mut self) -> Result<[u8; 32], CryptoError> {
                let mut out = self.inner.finish_x25519()?;
                if self.hw_err_after_finishes == Some(self.inner.finishes) {
                    self.hw_err = true;
                }
                if self.glitch_pkeq_at_finish == Some(self.inner.finishes) {
                    self.pkeq_glitched = true;
                }
                if self.pkeq_glitched || self.corrupt_after_finishes == Some(self.inner.finishes) {
                    out[0] ^= 0x01;
                }
                Ok(out)
            }
            fn reset_and_wipe(&mut self) {
                self.hw_err = false;
                self.inner.reset_and_wipe();
            }
            fn force_reinit(&mut self) {
                self.force_reinits += 1;
                self.pkeq_glitched = false;
            }
            fn has_hw_error(&self) -> bool {
                self.hw_err
            }
        }

        let mhz_of = |q1: u8, q2: u8| -> u32 { 2_100u32 / ((q1 as u32) * (q2 as u32)) };

        // 1. All 4 ladder steps pass -> settles at 300 MHz `(1, 7)` with 4 WDT feeds and 0 resets.
        let mut mock1 = SweepMockPke::new();
        let cur_div = core::cell::Cell::new(PKE_BASELINE_DIVIDERS);
        let mut wdt_feeds = 0u32;
        let settled = sweep_pke_clock_with(
            &mut mock1,
            |q1, q2| {
                cur_div.set((q1, q2));
                Ok(())
            },
            || {
                let (q1, q2) = cur_div.get();
                mhz_of(q1, q2)
            },
            || wdt_feeds += 1,
        );
        assert_eq!(settled, Ok((300, 1, 7)));
        assert_eq!(wdt_feeds, 4);
        assert_eq!(mock1.inner.resets, 0);
        assert_eq!(mock1.force_reinits, 0);
        // 4 ladder steps * (32 + 32*2 = 96 ops/step) = 384 ops.
        assert_eq!(mock1.inner.finishes, 4 * 96);

        // 2. Bit-flip on step 3 `(2, 4)` (262 MHz) -> immediately reverts to `(3, 3)` (233 MHz),
        //    calls `reset_and_wipe()` + `force_reinit()` (`L-3`), runs 16-iter KAT (24 ops), and breaks!
        let mut mock2 = SweepMockPke::new();
        mock2.corrupt_after_finishes = Some(2 * 96 + 10);
        let cur_div2 = core::cell::Cell::new(PKE_BASELINE_DIVIDERS);
        let settled2 = sweep_pke_clock_with(
            &mut mock2,
            |q1, q2| {
                cur_div2.set((q1, q2));
                Ok(())
            },
            || {
                let (q1, q2) = cur_div2.get();
                mhz_of(q1, q2)
            },
            || {},
        );
        assert_eq!(settled2, Ok((233, 3, 3)));
        assert_eq!(cur_div2.get(), (3, 3));
        assert_eq!(mock2.inner.resets, 1);
        assert_eq!(mock2.force_reinits, 1);
        assert_eq!(mock2.inner.finishes, 2 * 96 + 10 + 24);

        // 3. Sticky `SCE_ERRFR & 0xCC` error on step 1 `(2, 5)` -> reverts to baseline `(3, 4)` (175 MHz).
        let mut mock3 = SweepMockPke::new();
        mock3.hw_err_after_finishes = Some(5);
        let cur_div3 = core::cell::Cell::new(PKE_BASELINE_DIVIDERS);
        let settled3 = sweep_pke_clock_with(
            &mut mock3,
            |q1, q2| {
                cur_div3.set((q1, q2));
                Ok(())
            },
            || {
                let (q1, q2) = cur_div3.get();
                mhz_of(q1, q2)
            },
            || {},
        );
        assert_eq!(settled3, Ok((175, 3, 4)));
        assert_eq!(cur_div3.get(), (3, 4));
        assert_eq!(mock3.inner.resets, 1);
        assert_eq!(mock3.force_reinits, 1);

        // 4. `set_dividers` returning `Err` at step 2 `(3, 3)` -> reverts cleanly to `(2, 5)` (210 MHz).
        let mut mock4 = SweepMockPke::new();
        let cur_div4 = core::cell::Cell::new(PKE_BASELINE_DIVIDERS);
        let settled4 = sweep_pke_clock_with(
            &mut mock4,
            |q1, q2| {
                if (q1, q2) == (3, 3) {
                    return Err(CryptoError::HardwareFault);
                }
                cur_div4.set((q1, q2));
                Ok(())
            },
            || {
                let (q1, q2) = cur_div4.get();
                mhz_of(q1, q2)
            },
            || {},
        );
        assert_eq!(settled4, Ok((210, 2, 5)));
        assert_eq!(cur_div4.get(), (2, 5));
        assert_eq!(mock4.inner.resets, 1);
        assert_eq!(mock4.force_reinits, 1);
        assert_eq!(mock4.inner.finishes, 96 + 24);

        // 5. `L-3`: Glitched `PkeQ` flip-flop on step 4 `(1, 7)` (300 MHz) persists across fast
        //    `reset_and_wipe()` and ONLY recovers via `force_reinit()` (`ECINIT`) before the
        //    16-iter revert KAT at `(2, 4)` (262 MHz).
        let mut mock5 = SweepMockPke::new();
        mock5.glitch_pkeq_at_finish = Some(3 * 96 + 1);
        let cur_div5 = core::cell::Cell::new(PKE_BASELINE_DIVIDERS);
        let settled5 = sweep_pke_clock_with(
            &mut mock5,
            |q1, q2| {
                cur_div5.set((q1, q2));
                Ok(())
            },
            || {
                let (q1, q2) = cur_div5.get();
                mhz_of(q1, q2)
            },
            || {},
        );
        assert_eq!(settled5, Ok((262, 2, 4)));
        assert_eq!(cur_div5.get(), (2, 4));
        assert_eq!(mock5.inner.resets, 1);
        assert_eq!(mock5.force_reinits, 1);
        assert!(!mock5.pkeq_glitched);
    }

    #[test]
    fn m1_z2_zero_rejects_in_start_m2i_and_modinv_not_ready_rejects_in_finish() {
        /// Two-phase mock modeling `M-1` hardware invariants:
        /// - Phase 1 (`X25519`) detects `Z2 == 0` in `start_finish_m2i()` and returns
        ///   `Err(CryptoError::InvalidInput)` WITHOUT kicking Phase 2 (`EDM2I`).
        /// - Phase 2 (`finish_x25519()`) checks `PKE_SRMFSM[8]` (`ModInvRdy`) and rejects with
        ///   `Err(CryptoError::InvalidInput)` even if `PKERAM_Q0X` holds bogus non-zero `MI_Y2` bytes.
        struct M1MockPke {
            inner: MockAsyncPke,
            z2_is_zero: bool,
            modinv_rdy: bool,
            force_modinv_not_ready_next: bool,
            m2i_kicked: usize,
            m2i_rejected_z2_zero: usize,
            finish_rejected_modinv_not_rdy: usize,
        }

        impl M1MockPke {
            fn new() -> Self {
                Self {
                    inner: MockAsyncPke::new_two_phase(1, 1),
                    z2_is_zero: false,
                    modinv_rdy: true,
                    force_modinv_not_ready_next: false,
                    m2i_kicked: 0,
                    m2i_rejected_z2_zero: 0,
                    finish_rejected_modinv_not_rdy: 0,
                }
            }
        }

        impl PkeHwBackend for M1MockPke {
            fn start_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<(), CryptoError> {
                self.inner.start_x25519(sk, peer_pk)?;
                // Low-order RFC 7748 inputs produce `Z2 == 0` in Montgomery ladder output.
                self.z2_is_zero = matches!(self.inner.pending_res, Some(Err(CryptoError::InvalidInput)));
                if self.force_modinv_not_ready_next {
                    self.force_modinv_not_ready_next = false;
                    self.modinv_rdy = false;
                    // Simulate bogus non-zero `MI_Y2` left in `PKERAM_Q0X` when `ModInvRdy == 0`!
                    self.z2_is_zero = false;
                    self.inner.pending_res = Some(Ok([0xA5u8; 32]));
                } else {
                    self.modinv_rdy = true;
                }
                Ok(())
            }
            fn is_done(&mut self) -> bool {
                self.inner.is_done()
            }
            fn needs_async_m2i(&self) -> bool {
                true
            }
            fn start_finish_m2i(&mut self) -> Result<(), CryptoError> {
                if self.z2_is_zero {
                    // Reject BEFORE kicking `EDM2I` (mirrors `PKERAM_Q0Z` all-zero check).
                    self.m2i_rejected_z2_zero += 1;
                    self.inner.reset_and_wipe();
                    return Err(CryptoError::InvalidInput);
                }
                self.m2i_kicked += 1;
                self.inner.start_finish_m2i()
            }
            fn finish_x25519(&mut self) -> Result<[u8; 32], CryptoError> {
                let res = self.inner.finish_x25519();
                if !self.modinv_rdy {
                    self.finish_rejected_modinv_not_rdy += 1;
                    self.modinv_rdy = true;
                    return Err(CryptoError::InvalidInput);
                }
                res
            }
            fn reset_and_wipe(&mut self) {
                self.z2_is_zero = false;
                self.modinv_rdy = true;
                self.inner.reset_and_wipe();
            }
        }

        let seed = test_seed_from_words(&[0x0102_0304u32; 16]);
        let mut pke = PkeEphemeralX25519::try_new_with_kat(M1MockPke::new(), &seed, 100).unwrap();
        assert_eq!(pke.warm_pool(4).unwrap(), 4);

        // RFC 7748 low-order points: u = 0, u = 1, u = p - 1 (all yield Z2 == 0).
        let mut u_one = [0u8; 32];
        u_one[0] = 1;
        let mut u_pm1 = [0xFFu8; 32];
        u_pm1[0] = 0xEC;
        u_pm1[31] = 0x7F;

        let kicked_before = pke.hw.m2i_kicked;
        let j_z0 = pke.submit_x25519(&RFC7748_V1_SK, &[0u8; 32]).unwrap();
        let j_u1 = pke.submit_x25519(&RFC7748_V1_SK, &u_one).unwrap();
        let j_pm1 = pke.submit_x25519(&RFC7748_V1_SK, &u_pm1).unwrap();
        let j_ok = pke.submit_x25519(&RFC7748_V2_SK, &RFC7748_V2_U).unwrap();

        let mut results = [None, None, None, None];
        let ids = [j_z0, j_u1, j_pm1, j_ok];
        for _ in 0..60 {
            for (slot, &id) in results.iter_mut().zip(ids.iter()) {
                if slot.is_none() {
                    if let CryptoPoll::Ready(r) = pke.poll_x25519(id) {
                        *slot = Some(r);
                    }
                }
            }
            if results.iter().all(|r| r.is_some()) {
                break;
            }
        }
        assert_eq!(results[0], Some(Err(CryptoError::InvalidInput)));
        assert_eq!(results[1], Some(Err(CryptoError::InvalidInput)));
        assert_eq!(results[2], Some(Err(CryptoError::InvalidInput)));
        assert_eq!(results[3], Some(Ok(RFC7748_V2_EXP)));
        // All 3 low-order inputs were rejected in `start_finish_m2i()` BEFORE kicking `EDM2I`;
        // only the 1 valid `j_ok` job kicked `EDM2I`!
        assert_eq!(pke.hw.m2i_rejected_z2_zero, 3);
        assert_eq!(pke.hw.m2i_kicked, kicked_before + 1);

        // Now verify defense-in-depth `ModInvRdy == 0` guard in `finish_x25519()` rejects
        // bogus non-zero `MI_Y2` (`[0xA5; 32]`) as `Err(CryptoError::InvalidInput)`!
        assert_eq!(pke.quiesce_for_sce(), Ok(()));
        pke.hw.force_modinv_not_ready_next = true;
        let j_bad_mi = pke.submit_x25519(&RFC7748_V1_SK, &RFC7748_V1_U).unwrap();
        let mut r_bad_mi = None;
        for t in 101..120u64 {
            pke.tick(t);
            if let CryptoPoll::Ready(r) = pke.poll_x25519(j_bad_mi) {
                r_bad_mi = Some(r);
                break;
            }
        }
        assert_eq!(r_bad_mi, Some(Err(CryptoError::InvalidInput)));
        assert_eq!(pke.hw.finish_rejected_modinv_not_rdy, 1);
    }

    #[test]
    fn trng_1024bit_health_checks_rct_apt_popcount_and_conditioning_helium64_high2() {
        assert_eq!(TRNG_SEED_RAW_WORDS, 32);
        // 1. Healthy 32-word (1,024-bit) stream passes full NIST SP 800-90B RCT + APT + popcount.
        let mut s: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut healthy = [0u32; TRNG_SEED_RAW_WORDS];
        for slot in &mut healthy {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *slot = (s >> 32) as u32;
        }
        assert!(check_trng_health(&healthy));
        let mut seed_a = [0u8; 64];
        condition_trng_words_512(&healthy, &mut seed_a);
        let mut healthy_b = healthy;
        healthy_b[31] ^= 1;
        let mut seed_b = [0u8; 64];
        condition_trng_words_512(&healthy_b, &mut seed_b);
        // All 32 words (including word 31) avalanche into BOTH 32-byte halves!
        assert_ne!(seed_a[..32], seed_b[..32]);
        assert_ne!(seed_a[32..], seed_b[32..]);

        // 2. Rejects < 16 words, stuck-at-0, stuck-at-1.
        assert!(!check_trng_health(&healthy[..15]));
        assert!(!check_trng_health(&[0u32; TRNG_SEED_RAW_WORDS]));
        assert!(!check_trng_health(&[u32::MAX; TRNG_SEED_RAW_WORDS]));

        // 3. Rejects word-level RCT (4 consecutive identical words).
        let mut rct_word = healthy;
        rct_word[10..14].fill(0x5A3C_96A5);
        assert!(!check_trng_health(&rct_word));

        // 4. Rejects byte-level RCT (8 consecutive identical bytes across 2 words).
        let mut rct_byte = healthy;
        rct_byte[4] = 0xA5A5_A5A5;
        rct_byte[5] = 0xA5A5_A5A5;
        assert!(!check_trng_health(&rct_byte));

        // 5. Rejects byte-level APT (>= 10 repeats of a single byte within a 64-byte burst).
        let mut apt = healthy;
        for w in &mut apt[0..10] {
            *w = (*w & 0xFFFF_FF00) | 0x42;
        }
        assert!(!check_trng_health(&apt));

        // 6. Rejects low/high popcount bias in either 512-bit burst.
        let mut low_pop = healthy;
        for (i, w) in low_pop[16..32].iter_mut().enumerate() {
            *w = (1u32 << (i % 16)) | (1u32 << (16 + (i % 16)));
        }
        assert!(!check_trng_health(&low_pop));

        // 7. Rejects alternating 2-word pattern `[A, B, A, B]`.
        let mut alt2 = healthy;
        alt2[20] = 0x1357_9BDF;
        alt2[21] = 0x2468_ACE0;
        alt2[22] = 0x1357_9BDF;
        alt2[23] = 0x2468_ACE0;
        assert!(!check_trng_health(&alt2));

        // 8. `NEON23-TRNG-02`: Rejects non-multiple-of-16 word lengths and enforces 128-byte APT
        //    per 32-word window on multi-window (> 32 word) streams!
        assert!(!check_trng_health(&healthy[..17]));
        assert!(!check_trng_health(&healthy[..24]));
        assert!(!check_trng_health(&healthy[..31]));
        assert!(check_trng_health(&healthy[..16]));

        let mut healthy_64 = [0u32; 64];
        for slot in &mut healthy_64 {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *slot = (s >> 32) as u32;
        }
        assert!(check_trng_health(&healthy_64));
        // Inject 7 occurrences of 0x7E in words[32..48] and 7 in words[48..64]:
        // each 64-byte window stays < 10, while the second 128-byte window hits >= 14 -> rejected!
        let mut apt128_win2 = healthy_64;
        for w in &mut apt128_win2[32..39] {
            *w = (*w & 0xFFFF_FF00) | 0x7E;
        }
        for w in &mut apt128_win2[48..55] {
            *w = (*w & 0xFFFF_FF00) | 0x7E;
        }
        assert!(!check_trng_health(&apt128_win2));
    }

    #[test]
    fn helium127_high3_trng_prefers_raw_buf_first_and_rejects_saturated_errcnt() {
        let mut s: u64 = 0xD1B5_4A32_D192_ED03;
        let mut healthy = [0u32; TRNG_SEED_RAW_WORDS];
        for slot in &mut healthy {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *slot = (s >> 32) as u32;
        }
        assert!(check_trng_health(&healthy[..16]));

        // 1. Raw `SFR_BUF` is tried FIRST (`TrngSeedMode::HwRawBuf`); FIFO-5 is NOT called.
        let mut raw_calls = 0usize;
        let mut fifo_calls = 0usize;
        let (seed_raw, mode_raw) = collect_trng_seed_512_with(
            |out| {
                raw_calls += 1;
                *out = healthy;
                true
            },
            |_out| {
                fifo_calls += 1;
                true
            },
        )
        .expect("raw buf succeeds");
        assert_eq!(mode_raw, TrngSeedMode::HwRawBuf);
        assert_eq!(raw_calls, 1);
        assert_eq!(fifo_calls, 0);
        let mut expected = [0u8; 64];
        condition_trng_words_512(&healthy, &mut expected);
        assert_eq!(seed_raw, expected);

        // 2. Falls back to `TrngSeedMode::HwFifo5` ONLY when raw `SFR_BUF` fails.
        let mut raw_calls = 0usize;
        let mut fifo_calls = 0usize;
        let (seed_fifo, mode_fifo) = collect_trng_seed_512_with(
            |_out| {
                raw_calls += 1;
                false
            },
            |out| {
                fifo_calls += 1;
                *out = healthy;
                true
            },
        )
        .expect("fifo5 fallback succeeds");
        assert_eq!(mode_fifo, TrngSeedMode::HwFifo5);
        assert_eq!(raw_calls, 1);
        assert_eq!(fifo_calls, 1);
        assert_eq!(seed_fifo, expected);

        // 3. Fails closed (`None`) when both raw `SFR_BUF` and pre-probed FIFO-5 fail.
        assert!(collect_trng_seed_512_with(|_| false, |_| false).is_none());

        // 4. `sr_hlthtest_errcnt` saturation check (`TRNG_SR[27:16] == 0x0FFF`).
        assert!(!trng_sr_errcnt_saturated(0x0000_0000));
        assert!(!trng_sr_errcnt_saturated((1 << 28) | (0x0FFE << 16) | 0xFFFF));
        assert!(trng_sr_errcnt_saturated(0x0FFF << 16));
        assert!(trng_sr_errcnt_saturated((1 << 28) | (0x0FFF << 16) | 0x0042));
    }

    #[test]
    fn wave23d_job_id_o1_slot_encoding_and_26bit_seq_wraparound() {
        let mut pke = PkeEphemeralX25519::try_new_with_kat(
            MockAsyncPke::new(4),
            &[0x33u8; 64],
            100,
        )
        .unwrap();

        // Fill all `X25519_QUEUE_CAP` (40) slots and verify low 6 bits encode `slot_idx`
        // while bits `[31:6]` carry a strictly non-zero 26-bit sequence number.
        let mut ids = [JobId(0); X25519_QUEUE_CAP];
        for (slot_idx, slot_id) in ids.iter_mut().enumerate() {
            let id = pke.submit_x25519(&RFC7748_V1_SK, &RFC7748_V1_U).unwrap();
            assert_ne!(id.0, 0);
            assert_eq!((id.0 & JOB_SLOT_MASK) as usize, slot_idx);
            assert_ne!(id.0 >> JOB_SLOT_BITS, 0);
            *slot_id = id;
        }
        assert_eq!(
            pke.submit_x25519(&RFC7748_V1_SK, &RFC7748_V1_U),
            Err(CryptoError::QueueFull)
        );

        // O(1) lookup hits on queued/running slots, and cancel/unknown/JobId(0) are safe.
        assert_eq!(pke.poll_x25519(JobId(0)), CryptoPoll::Ready(Err(CryptoError::UnknownJob)));
        assert_eq!(
            pke.poll_x25519(JobId(0xFFFF_FF3F)),
            CryptoPoll::Ready(Err(CryptoError::UnknownJob))
        );
        assert_eq!(pke.poll_x25519(ids[39]), CryptoPoll::Pending);
        pke.cancel_x25519(ids[39]);
        assert_eq!(pke.poll_x25519(ids[39]), CryptoPoll::Ready(Err(CryptoError::UnknownJob)));

        // Force 26-bit sequence wraparound (`JOB_SEQ_MASK -> 1`, never 0!).
        pke.next_id = JOB_SEQ_MASK;
        let wrap1 = pke.submit_x25519(&RFC7748_V2_SK, &RFC7748_V2_U).unwrap();
        assert_eq!(wrap1.0 >> JOB_SLOT_BITS, JOB_SEQ_MASK);
        assert_eq!((wrap1.0 & JOB_SLOT_MASK) as usize, 39);

        pke.cancel_x25519(ids[20]);
        let wrap2 = pke.submit_x25519(&RFC7748_V2_SK, &RFC7748_V2_U).unwrap();
        assert_eq!(wrap2.0 >> JOB_SLOT_BITS, 1, "26-bit seq must wrap to 1, never 0");
        assert_eq!((wrap2.0 & JOB_SLOT_MASK) as usize, 20);
        assert_ne!(wrap2.0, 0);
    }

    #[test]
    fn neon42_o1_empty_mask_live_count_and_in_place_ring_compaction() {
        fn assert_invariants<B: PkeHwBackend>(pke: &PkeEphemeralX25519<B>) {
            let mut expected_mask = 0u64;
            let mut expected_live = 0usize;
            for (i, slot) in pke.jobs.iter().enumerate() {
                if slot.is_empty() {
                    expected_mask |= 1u64 << i;
                }
                if matches!(
                    slot.state,
                    PkeSlotState::Queued { .. }
                        | PkeSlotState::Running
                        | PkeSlotState::Completed(_)
                ) {
                    expected_live += 1;
                }
            }
            assert_eq!(pke.empty_mask, expected_mask, "empty_mask drift");
            assert_eq!(pke.empty_mask & !X25519_EMPTY_MASK_ALL, 0);
            assert_eq!(pke.queue_depth(), expected_live, "live_count drift");
            assert_eq!(usize::from(pke.live_count), expected_live);
        }

        let mut pke = PkeEphemeralX25519::try_new_with_kat(
            MockAsyncPke::new_two_phase(2, 2),
            &[0x55u8; 64],
            100,
        )
        .unwrap();
        assert_eq!(pke.warm_pool(8).unwrap(), 8);
        assert_invariants(&pke);

        // Advance `pending_head` near end of ring (`35`) so subsequent fills wrap across `0`!
        let mut t = 101u64;
        for _ in 0..35 {
            let j = pke.submit_x25519(&RFC7748_V1_SK, &RFC7748_V1_U).unwrap();
            assert_invariants(&pke);
            while !matches!(pke.poll_x25519(j), CryptoPoll::Ready(Ok(_))) {
                pke.tick(t);
                t += 1;
            }
            assert_invariants(&pke);
        }
        assert_eq!(pke.pending_head, 35);
        assert_eq!(pke.pending_len, 0);

        // Fill 10 jobs wrapping indices 35..40 + 0..5 (slot 0 starts Running immediately,
        // slots 1..10 sit Queued in wrapped `pending_ring`).
        let mut jobs = [JobId(0); 10];
        for (i, j) in jobs.iter_mut().enumerate() {
            let (sk, u) = if (i & 1) == 0 {
                (&RFC7748_V1_SK, &RFC7748_V1_U)
            } else {
                (&RFC7748_V2_SK, &RFC7748_V2_U)
            };
            *j = pke.submit_x25519(sk, u).unwrap();
            assert_invariants(&pke);
        }

        // Cancel a mix of Queued jobs before and after ring wraparound (indices 2, 5, 8)
        // + cancel Running job 0 (twice!) -> exercises in-place wraparound compaction and
        // `Running -> CancelledRunning` (excluding CancelledRunning from `live_count`).
        pke.cancel_x25519(jobs[2]);
        assert_invariants(&pke);
        pke.cancel_x25519(jobs[5]);
        assert_invariants(&pke);
        pke.cancel_x25519(jobs[8]);
        assert_invariants(&pke);
        pke.cancel_x25519(jobs[0]);
        assert_invariants(&pke);
        pke.cancel_x25519(jobs[0]); // double-cancel must be idempotent!
        assert_invariants(&pke);
        assert_eq!(pke.queue_depth(), 6);

        // Drain until job 1 finishes (Completed), then cancel job 1 while Completed (O(1) path).
        while !matches!(
            pke.jobs[(jobs[1].0 & JOB_SLOT_MASK) as usize].state,
            PkeSlotState::Completed(_)
        ) {
            pke.tick(t);
            t += 1;
            assert_invariants(&pke);
        }
        pke.cancel_x25519(jobs[1]);
        assert_invariants(&pke);
        assert_eq!(pke.queue_depth(), 5);

        // Drain and verify all remaining live jobs (3, 4, 6, 7, 9) complete with exact RFC 7748 outputs.
        let remaining = [3usize, 4, 6, 7, 9];
        let mut done = [false; 5];
        for _ in 0..120 {
            pke.tick(t);
            t += 1;
            assert_invariants(&pke);
            for (k, &idx) in remaining.iter().enumerate() {
                if !done[k] {
                    if let CryptoPoll::Ready(res) = pke.poll_x25519(jobs[idx]) {
                        let exp = if (idx & 1) == 0 {
                            RFC7748_V1_EXP
                        } else {
                            RFC7748_V2_EXP
                        };
                        assert_eq!(res, Ok(exp));
                        done[k] = true;
                        assert_invariants(&pke);
                    }
                }
            }
            if done.iter().all(|&d| d) {
                break;
            }
        }
        assert!(done.iter().all(|&d| d));
        assert_eq!(pke.queue_depth(), 0);
        assert_eq!(pke.empty_mask, X25519_EMPTY_MASK_ALL);

        // Verify CancelledRunning + timeout recovery also restores empty_mask and live_count!
        assert_eq!(pke.quiesce_for_sce(), Ok(()));
        pke.hw.stalled = true;
        let j_stall = pke.submit_x25519(&RFC7748_V1_SK, &RFC7748_V1_U).unwrap();
        assert!(matches!(pke.active, ActivePkeOp::Handshake { .. }));
        pke.cancel_x25519(j_stall);
        assert_invariants(&pke);
        assert_eq!(pke.queue_depth(), 0);
        assert_ne!(pke.empty_mask, X25519_EMPTY_MASK_ALL);
        pke.tick(t + PKE_OP_TIMEOUT_MS + 1);
        assert_invariants(&pke);
        assert_eq!(pke.queue_depth(), 0);
        assert_eq!(pke.empty_mask, X25519_EMPTY_MASK_ALL);
    }
}
