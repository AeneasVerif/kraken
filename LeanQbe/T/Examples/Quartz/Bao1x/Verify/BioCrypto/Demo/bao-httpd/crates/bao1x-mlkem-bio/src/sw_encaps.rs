//! Zero-allocation, constant-time pure-software FIPS 203 ML-KEM-768 `Encaps` (Algorithm 17)
//! with mandatory §7.2 encapsulation key modulus validation (`all 768 coefficients < 3329`).
//!
//! All secret temporaries (`r_seed`, `r_hat`, `e1`, `e2`, `mu`, `prf_buf`, `k_and_r`) are
//! volatile-zeroized on return and error via [`Zeroize`].

use core::hint::black_box;

use zeroize::Zeroize;

use crate::keccak::{Shake128, sha3_256, sha3_512_pair_into, shake256_prf};
use crate::{MLKEM768_CT_LEN, MLKEM768_EK_LEN, MLKEM768_K, MLKEM768_N, MLKEM768_Q, MLKEM768_SS_LEN, MlkemError};

/// `128^-1 mod 3329 = 3303` (FIPS 203 Algorithm 10 scaling factor).
const INV_128_MOD_Q: u32 = 3303;

/// Barrett multiplier `floor(2^32 / 3329) = 1_290_167` for constant-time division-free `x mod 3329`.
const BARRETT_M: u64 = 1_290_167;

/// Verified constant-time compression multiplier `floor(2^32 / 3329) + 1 = 1_290_168` for `d in {4, 10}`.
const COMP_M: u64 = 1_290_168;

/// Compute 7-bit bit-reversal of `x` (`0..128`).
const fn bitrev7(mut x: u8) -> u8 {
    let mut r = 0u8;
    let mut i = 0;
    while i < 7 {
        r = (r << 1) | (x & 1);
        x >>= 1;
        i += 1;
    }
    r
}

/// Compile-time modular exponentiation `base^exp mod Q`.
const fn pow_mod_q(mut base: u32, mut exp: u32) -> u16 {
    let mut acc = 1u32;
    base %= MLKEM768_Q as u32;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = (acc * base) % (MLKEM768_Q as u32);
        }
        base = (base * base) % (MLKEM768_Q as u32);
        exp >>= 1;
    }
    acc as u16
}

/// FIPS 203 forward/inverse NTT twiddle factors `zeta^{BitRev7(i)} mod 3329` (`zeta = 17`).
const ZETAS_NTT: [u16; 128] = {
    let mut t = [0u16; 128];
    let mut i = 0usize;
    while i < 128 {
        t[i] = pow_mod_q(17, bitrev7(i as u8) as u32);
        i += 1;
    }
    t
};

/// FIPS 203 BaseCaseMultiply twiddle factors `zeta^{2*BitRev7(i) + 1} mod 3329`.
const ZETAS_BASEMUL: [u16; 128] = {
    let mut t = [0u16; 128];
    let mut i = 0usize;
    while i < 128 {
        t[i] = pow_mod_q(17, 2 * (bitrev7(i as u8) as u32) + 1);
        i += 1;
    }
    t
};

/// Constant-time conditional subtraction of `Q` for `x in [0, 2*Q - 1]` -> `[0, Q - 1]`.
#[inline(always)]
fn cond_sub_q(x: u32) -> u16 {
    let d = x.wrapping_sub(MLKEM768_Q as u32);
    // If x < Q, d is negative (bit 31 = 1) -> mask = 0xFFFF_FFFF, select x; else select d.
    // Wrap mask and !mask in black_box (`MLKEM-17-H04`) so LLVM under opt-level="s" on RV32IMAC
    // cannot lower this constant-time select into a secret-dependent branch.
    let mask = black_box(((d as i32) >> 31) as u32);
    let not_mask = black_box(!mask);
    ((d & not_mask) | (x & mask)) as u16
}

/// Constant-time division-free `x mod 3329` exact for ALL `x: u32`.
#[inline(always)]
fn mod_q(x: u32) -> u16 {
    let q = ((x as u64 * BARRETT_M) >> 32) as u32;
    let r = x.wrapping_sub(q.wrapping_mul(MLKEM768_Q as u32));
    cond_sub_q(r)
}

/// Constant-time `(a + b) mod Q` for `a, b in [0, Q - 1]`.
#[inline(always)]
fn add_mod_q(a: u16, b: u16) -> u16 {
    cond_sub_q((a as u32) + (b as u32))
}

/// Constant-time `(a - b) mod Q` for `a, b in [0, Q - 1]`.
#[inline(always)]
fn sub_mod_q(a: u16, b: u16) -> u16 {
    cond_sub_q((a as u32) + (MLKEM768_Q as u32) - (b as u32))
}

/// Constant-time `(a * b) mod Q` for `a, b in [0, Q - 1]`.
#[inline(always)]
fn mul_mod_q(a: u16, b: u16) -> u16 {
    mod_q((a as u32) * (b as u32))
}

/// Constant-time FIPS 203 `Compress_10(x)` (`d = 10`, exact for all `x in 0..3329`).
#[inline(always)]
pub(crate) fn compress_10(x: u16) -> u16 {
    (((((x as u64) << 10) + 1664) * COMP_M) >> 32) as u16 & 0x03FF
}

/// Constant-time FIPS 203 `Compress_4(x)` (`d = 4`, exact for all `x in 0..3329`).
#[inline(always)]
pub(crate) fn compress_4(x: u16) -> u16 {
    (((((x as u64) << 4) + 1664) * COMP_M) >> 32) as u16 & 0x000F
}

pub use crate::validate_ek;

/// Decode a validated 384-byte `ByteEncode_12` polynomial into `out` (coefficients `< 3329`).
fn byte_decode_12_checked(src: &[u8], out: &mut [u16; MLKEM768_N]) -> Result<(), MlkemError> {
    debug_assert_eq!(src.len(), 384);
    let mut all_lt = u32::MAX;
    let mut i = 0usize;
    while i < 128 {
        let off = i * 3;
        let b0 = src[off] as u32;
        let b1 = src[off + 1] as u32;
        let b2 = src[off + 2] as u32;
        let c0 = b0 | ((b1 & 0x0F) << 8);
        let c1 = (b1 >> 4) | (b2 << 4);
        all_lt &= c0.wrapping_sub(MLKEM768_Q as u32);
        all_lt &= c1.wrapping_sub(MLKEM768_Q as u32);
        out[2 * i] = c0 as u16;
        out[2 * i + 1] = c1 as u16;
        i += 1;
    }
    if (all_lt >> 31) != 1 {
        return Err(MlkemError::InvalidEncapKey);
    }
    Ok(())
}

/// FIPS 203 Algorithm 7: `SampleNTT(rho || b0 || b1)` via streaming `SHAKE128` rejection sampling.
fn sample_ntt(rho: &[u8; 32], b0: u8, b1: u8, out: &mut [u16; MLKEM768_N]) {
    let mut xof = Shake128::empty();
    xof.init_mlkem(rho, b0, b1);
    let mut buf = [0u8; 168];
    let mut j = 0usize;
    while j < MLKEM768_N {
        xof.squeeze_bytes(&mut buf);
        let mut off = 0usize;
        while off < 168 && j < MLKEM768_N {
            let d1 = (buf[off] as u16) | (((buf[off + 1] & 0x0F) as u16) << 8);
            let d2 = ((buf[off + 1] >> 4) as u16) | ((buf[off + 2] as u16) << 4);
            off += 3;
            if d1 < MLKEM768_Q {
                out[j] = d1;
                j += 1;
            }
            if d2 < MLKEM768_Q && j < MLKEM768_N {
                out[j] = d2;
                j += 1;
            }
        }
    }
    buf.zeroize();
}

/// FIPS 203 Algorithm 8: `SamplePolyCBD_2(B)` for `eta = 2` (128 input bytes -> 256 coeffs mod Q).
fn sample_poly_cbd2(bytes: &[u8; 128], out: &mut [u16; MLKEM768_N]) {
    let mut i = 0usize;
    while i < 32 {
        let w = u32::from_le_bytes([
            bytes[4 * i],
            bytes[4 * i + 1],
            bytes[4 * i + 2],
            bytes[4 * i + 3],
        ]);
        let d = (w & 0x5555_5555) + ((w >> 1) & 0x5555_5555);
        let mut j = 0usize;
        while j < 8 {
            let a = (d >> (4 * j)) & 0x3;
            let b = (d >> (4 * j + 2)) & 0x3;
            // (a - b) mod Q = cond_sub_q(Q + a - b)
            out[8 * i + j] = cond_sub_q((MLKEM768_Q as u32) + a - b);
            j += 1;
        }
        i += 1;
    }
}

/// FIPS 203 Algorithm 9: Forward NTT (Cooley-Tukey, in-place, constant-time).
fn ntt(f: &mut [u16; MLKEM768_N]) {
    let mut k = 1usize;
    let mut len = 128usize;
    while len >= 2 {
        let mut start = 0usize;
        while start < MLKEM768_N {
            let zeta = ZETAS_NTT[k];
            k += 1;
            let mut j = start;
            while j < start + len {
                let t = mul_mod_q(zeta, f[j + len]);
                let fj = f[j];
                f[j + len] = sub_mod_q(fj, t);
                f[j] = add_mod_q(fj, t);
                j += 1;
            }
            start += 2 * len;
        }
        len >>= 1;
    }
}

/// FIPS 203 Algorithm 10: Inverse NTT (Gentleman-Sande, scaled by `128^-1 = 3303 mod 3329`).
fn invntt(f: &mut [u16; MLKEM768_N]) {
    let mut k = 127usize;
    let mut len = 2usize;
    while len <= 128 {
        let mut start = 0usize;
        while start < MLKEM768_N {
            let zeta = ZETAS_NTT[k];
            k = k.wrapping_sub(1);
            let mut j = start;
            while j < start + len {
                let t = f[j];
                let fjl = f[j + len];
                f[j] = add_mod_q(t, fjl);
                f[j + len] = mul_mod_q(zeta, sub_mod_q(fjl, t));
                j += 1;
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    let mut j = 0usize;
    while j < MLKEM768_N {
        f[j] = mod_q((f[j] as u32) * INV_128_MOD_Q);
        j += 1;
    }
}

/// FIPS 203 Algorithms 11 & 12: MultiplyNTTs accumulate `acc += a_hat * b_hat` mod `Q`.
fn basemul_acc(
    acc: &mut [u16; MLKEM768_N],
    a: &[u16; MLKEM768_N],
    b: &[u16; MLKEM768_N],
) {
    let mut i = 0usize;
    while i < 128 {
        let a0 = a[2 * i] as u32;
        let a1 = a[2 * i + 1] as u32;
        let b0 = b[2 * i] as u32;
        let b1 = b[2 * i + 1] as u32;
        let gamma = ZETAS_BASEMUL[i] as u32;
        let a1b1 = mod_q(a1 * b1) as u32;
        let c0 = mod_q(a0 * b0 + a1b1 * gamma);
        let c1 = mod_q(a0 * b1 + a1 * b0);
        acc[2 * i] = add_mod_q(acc[2 * i], c0);
        acc[2 * i + 1] = add_mod_q(acc[2 * i + 1], c1);
        i += 1;
    }
}

/// Encode `Compress_10` of a 256-coeff polynomial into `320` bytes (`4` coeffs -> `5` bytes).
fn compress_and_encode_u(poly: &[u16; MLKEM768_N], out: &mut [u8]) {
    debug_assert_eq!(out.len(), 320);
    let mut i = 0usize;
    while i < 64 {
        let c0 = compress_10(poly[4 * i]);
        let c1 = compress_10(poly[4 * i + 1]);
        let c2 = compress_10(poly[4 * i + 2]);
        let c3 = compress_10(poly[4 * i + 3]);
        let off = 5 * i;
        out[off] = (c0 & 0xFF) as u8;
        out[off + 1] = ((c0 >> 8) | ((c1 & 0x3F) << 2)) as u8;
        out[off + 2] = ((c1 >> 6) | ((c2 & 0x0F) << 4)) as u8;
        out[off + 3] = ((c2 >> 4) | ((c3 & 0x03) << 6)) as u8;
        out[off + 4] = (c3 >> 2) as u8;
        i += 1;
    }
}

/// Encode `Compress_4` of a 256-coeff polynomial into `128` bytes (`2` coeffs -> `1` byte).
fn compress_and_encode_v(poly: &[u16; MLKEM768_N], out: &mut [u8]) {
    debug_assert_eq!(out.len(), 128);
    let mut i = 0usize;
    while i < 128 {
        let c0 = compress_4(poly[2 * i]) as u8;
        let c1 = compress_4(poly[2 * i + 1]) as u8;
        out[i] = c0 | (c1 << 4);
        i += 1;
    }
}

/// RAII container holding all secret Encaps temporaries so they are ALWAYS volatile-zeroized on
/// scope exit (including early error returns).
struct EncapsScratch {
    k_and_r: [u8; 64],
    r_seed: [u8; 32],
    prf_buf: [u8; 128],
    r_hat: [[u16; MLKEM768_N]; MLKEM768_K],
    t_hat: [[u16; MLKEM768_N]; MLKEM768_K],
    acc: [u16; MLKEM768_N],
    tmp: [u16; MLKEM768_N],
}

impl EncapsScratch {
    #[inline]
    fn new() -> Self {
        Self {
            k_and_r: [0u8; 64],
            r_seed: [0u8; 32],
            prf_buf: [0u8; 128],
            r_hat: [[0u16; MLKEM768_N]; MLKEM768_K],
            t_hat: [[0u16; MLKEM768_N]; MLKEM768_K],
            acc: [0u16; MLKEM768_N],
            tmp: [0u16; MLKEM768_N],
        }
    }
}

impl Drop for EncapsScratch {
    fn drop(&mut self) {
        self.k_and_r.zeroize();
        self.r_seed.zeroize();
        self.prf_buf.zeroize();
        for p in self.r_hat.iter_mut() {
            p.zeroize();
        }
        for p in self.t_hat.iter_mut() {
            p.zeroize();
        }
        self.acc.zeroize();
        self.tmp.zeroize();
    }
}

/// FIPS 203 Algorithm 17: Pure-software zero-allocation constant-time `ML-KEM-768.Encaps_internal(ek, m)`.
///
/// - Enforces mandatory §7.2 `ek` length (`1,184 B`) and modulus (`all 768 coeffs < 3329`) check.
/// - Writes the `1,088`-byte ciphertext to `ct_out` and `32`-byte shared secret to `ss_out`.
/// - Volatile-zeroizes all secret stack temporaries before returning (even on error).
pub fn mlkem768_encaps_sw(
    ek: &[u8],
    m: &[u8; 32],
    ct_out: &mut [u8; MLKEM768_CT_LEN],
    ss_out: &mut [u8; MLKEM768_SS_LEN],
) -> Result<(), MlkemError> {
    if ek.len() != MLKEM768_EK_LEN {
        return Err(MlkemError::InvalidEncapKey);
    }

    let mut sc = EncapsScratch::new();

    // 1. Decode t_hat[0..3] with mandatory constant-time FIPS 203 §7.2 modulus check (< 3329).
    // Check all 3 chunks unconditionally to avoid early-exit timing leaks on malformed ek.
    let mut ok = true;
    for i in 0..MLKEM768_K {
        if byte_decode_12_checked(&ek[384 * i..384 * (i + 1)], &mut sc.t_hat[i]).is_err() {
            ok = false;
        }
    }
    if !ok {
        return Err(MlkemError::InvalidEncapKey);
    }

    let mut rho = [0u8; 32];
    rho.copy_from_slice(&ek[384 * MLKEM768_K..MLKEM768_EK_LEN]);

    // 2. (K, r_seed) = G(m || H(ek)) directly into Drop-zeroized EncapsScratch (`MLKEM-17-M01`).
    let h_ek = sha3_256(ek);
    sha3_512_pair_into(m, &h_ek, &mut sc.k_and_r);
    ss_out.copy_from_slice(&sc.k_and_r[..32]);
    sc.r_seed.copy_from_slice(&sc.k_and_r[32..64]);

    // 3. Sample r_hat[0..3] = NTT(SamplePolyCBD_2(PRF_2(r_seed, 0..3)))
    for i in 0..MLKEM768_K {
        shake256_prf(&sc.r_seed, i as u8, &mut sc.prf_buf);
        sample_poly_cbd2(&sc.prf_buf, &mut sc.r_hat[i]);
        ntt(&mut sc.r_hat[i]);
    }

    // 4. For each row i in 0..3: u[i] = INTT(sum_j A_hat^T[i][j] * r_hat[j]) + e1[i]
    //    Note: (A_hat^T)[i][j] = A_hat[j][i] = SampleNTT(rho || i || j).
    for i in 0..MLKEM768_K {
        sc.acc.fill(0);
        for j in 0..MLKEM768_K {
            sample_ntt(&rho, i as u8, j as u8, &mut sc.tmp);
            basemul_acc(&mut sc.acc, &sc.tmp, &sc.r_hat[j]);
        }
        invntt(&mut sc.acc);

        // Add e1[i] = SamplePolyCBD_2(PRF_2(r_seed, 3 + i))
        shake256_prf(&sc.r_seed, (MLKEM768_K + i) as u8, &mut sc.prf_buf);
        sample_poly_cbd2(&sc.prf_buf, &mut sc.tmp);
        for c in 0..MLKEM768_N {
            sc.acc[c] = add_mod_q(sc.acc[c], sc.tmp[c]);
        }
        compress_and_encode_u(&sc.acc, &mut ct_out[320 * i..320 * (i + 1)]);
    }

    // 5. v = INTT(t_hat^T * r_hat) + e2 + Decompress_1(m)
    sc.acc.fill(0);
    for j in 0..MLKEM768_K {
        basemul_acc(&mut sc.acc, &sc.t_hat[j], &sc.r_hat[j]);
    }
    invntt(&mut sc.acc);

    shake256_prf(&sc.r_seed, (2 * MLKEM768_K) as u8, &mut sc.prf_buf);
    sample_poly_cbd2(&sc.prf_buf, &mut sc.tmp);

    // Add e2 + Decompress_1(m) (constant-time mask with black_box barrier: `MLKEM-17-H04`)
    for byte_idx in 0..32 {
        let mb = m[byte_idx];
        for bit in 0..8 {
            let idx = (byte_idx << 3) + bit;
            let mask = black_box(0u32.wrapping_sub(((mb >> bit) & 1) as u32));
            let mu = (1665u32 & mask) as u16;
            let s = add_mod_q(sc.acc[idx], sc.tmp[idx]);
            sc.acc[idx] = add_mod_q(s, mu);
        }
    }
    compress_and_encode_v(&sc.acc, &mut ct_out[960..MLKEM768_CT_LEN]);

    Ok(())
}

/// Test-only convenience wrapper returning `(ct, ss)` arrays by value (`MLKEM-20-L02`: gated to
/// `#[cfg(test)]` so production builds cannot accidentally incur by-value stack copies of `ct`/`ss`
/// and must use the zero-copy [`mlkem768_encaps_sw`] out-parameter API).
#[cfg(test)]
pub fn encaps_sw(
    ek: &[u8],
    m: &[u8; 32],
) -> Result<([u8; MLKEM768_CT_LEN], [u8; MLKEM768_SS_LEN]), MlkemError> {
    let mut ct = [0u8; MLKEM768_CT_LEN];
    let mut ss = [0u8; MLKEM768_SS_LEN];
    if let Err(e) = mlkem768_encaps_sw(ek, m, &mut ct, &mut ss) {
        ct.zeroize();
        ss.zeroize();
        return Err(e);
    }
    Ok((ct, ss))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn barrett_mod_q_and_compress_exhaustive() {
        // Exhaustive Compress_10 and Compress_4 verification over ALL 3,329 field elements
        for x in 0..MLKEM768_Q {
            let xu = x as u32;
            let ref_c10 = (((xu << 11) + 3329) / (2 * 3329)) & 0x3FF;
            let ref_c4 = (((xu << 5) + 3329) / (2 * 3329)) & 0xF;
            assert_eq!(compress_10(x) as u32, ref_c10, "compress_10 mismatch at x={x}");
            assert_eq!(compress_4(x) as u32, ref_c4, "compress_4 mismatch at x={x}");
        }
        // Exhaustive mod_q over small + boundary + large u32 values
        for x in [
            0u32,
            1,
            3328,
            3329,
            3330,
            6657,
            6658,
            3328 * 3328,
            3329 * 3329,
            3 * 3329 * 3329,
            u32::MAX - 1,
            u32::MAX,
        ] {
            assert_eq!(mod_q(x) as u32, x % 3329, "mod_q mismatch at x={x}");
        }
    }

    #[test]
    fn ntt_invntt_roundtrip() {
        let mut orig = [0u16; MLKEM768_N];
        for i in 0..MLKEM768_N {
            orig[i] = ((i * 37 + 13) % (MLKEM768_Q as usize)) as u16;
        }
        let mut p = orig;
        ntt(&mut p);
        invntt(&mut p);
        assert_eq!(p, orig);
    }

    #[test]
    fn validate_ek_rejects_bad_length_and_out_of_range_coeffs() {
        // Valid all-zero ek passes
        let valid_ek = [0u8; MLKEM768_EK_LEN];
        assert_eq!(validate_ek(&valid_ek), Ok(()));

        // Wrong lengths rejected
        assert_eq!(validate_ek(&valid_ek[..MLKEM768_EK_LEN - 1]), Err(MlkemError::InvalidEncapKey));
        assert_eq!(validate_ek(&[0u8; MLKEM768_EK_LEN + 1]), Err(MlkemError::InvalidEncapKey));

        // Coeff == 3328 (max valid) at position 0 (even) and position 767 (odd, last coeff)
        let mut max_valid = [0u8; MLKEM768_EK_LEN];
        // c0 = 3328 = 0xD00 -> b0 = 0x00, b1_lo = 0xD
        max_valid[0] = 0x00;
        max_valid[1] = 0x0D;
        // last triple at 1149..1152: c1 = 3328 = 0xD00 -> b1_hi = 0x0, b2 = 0xD0
        max_valid[1150] = 0x00;
        max_valid[1151] = 0xD0;
        assert_eq!(validate_ek(&max_valid), Ok(()));

        // Coeff == 3329 (0xD01) at even position 0 -> REJECT
        let mut bad_3329_even = [0u8; MLKEM768_EK_LEN];
        bad_3329_even[0] = 0x01;
        bad_3329_even[1] = 0x0D;
        assert_eq!(validate_ek(&bad_3329_even), Err(MlkemError::InvalidEncapKey));
        let mut ct = [0u8; MLKEM768_CT_LEN];
        let mut ss = [0u8; MLKEM768_SS_LEN];
        assert_eq!(
            mlkem768_encaps_sw(&bad_3329_even, &[0x42u8; 32], &mut ct, &mut ss),
            Err(MlkemError::InvalidEncapKey)
        );

        // Coeff == 3329 (0xD01) at last odd position 767 -> REJECT
        let mut bad_3329_odd = [0u8; MLKEM768_EK_LEN];
        bad_3329_odd[1150] = 0x10;
        bad_3329_odd[1151] = 0xD0;
        assert_eq!(validate_ek(&bad_3329_odd), Err(MlkemError::InvalidEncapKey));

        // Coeff == 4095 (0xFFF) in middle -> REJECT
        let mut bad_4095 = [0u8; MLKEM768_EK_LEN];
        bad_4095[600] = 0xFF;
        bad_4095[601] = 0x0F;
        assert_eq!(validate_ek(&bad_4095), Err(MlkemError::InvalidEncapKey));
    }
}
