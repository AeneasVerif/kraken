//! Compact `#![no_std]`, `#![forbid(unsafe_code)]`, zero-allocation, row-streaming
//! FIPS 204 ML-DSA-44 verifier and OpenSSH 10.6 `ssh-mldsa44-ed25519` composite helper.
//!
//! Designed for embedded RV32IMAC targets (`opt-level = "z"`):
//! - Streams matrix `A_hat` one `(row, col)` polynomial at a time (never allocates the
//!   `4×4` NTT matrix, keeping peak stack ~8–9 KiB).
//! - Validates the packed hint vector `h` in place per FIPS 204 Algorithm 21 without
//!   expanding a 1 KiB hint matrix.
//! - Uses a compact rolled Keccak-f\[1600\] XOF (`Shake128` / `Shake256`).

#![no_std]
#![forbid(unsafe_code)]

mod ntt;
mod shake;

use ntt::{Q, intt_from_mont_and_freeze, montgomery_mul, ntt, reduce32, use_hint};
use shake::Shake;
use subtle::ConstantTimeEq;

/// FIPS 204 ML-DSA-44 public key length in bytes (`rho[32] || t1[1280]`).
pub const MLDSA44_PK_LEN: usize = 1_312;

/// FIPS 204 ML-DSA-44 signature length in bytes (`c_tilde[32] || z[2304] || h[84]`).
pub const MLDSA44_SIG_LEN: usize = 2_420;

/// OpenSSH 10.6 / IETF LAMPS composite signature domain prefix (`32` bytes).
pub const COMPOSITE_PREFIX: &[u8; 32] = b"CompositeAlgorithmSignatures2025";

/// OpenSSH 10.6 `ssh-mldsa44-ed25519` composite label / ML-DSA-44 context string (`30` bytes).
pub const COMPOSITE_LABEL: &[u8; 30] = b"COMPSIG-MLDSA44-Ed25519-SHA512";

/// Length of the OpenSSH composite pre-hashed message `M'` (`32 + 30 + 1 + 64 = 127` bytes).
pub const COMPOSITE_M_PRIME_LEN: usize = 127;

// ML-DSA-44 parameter set (FIPS 204 Table 1)
const K: usize = 4;
const L: usize = 4;
const D: u32 = 13;
const TAU: usize = 39;
const BETA: i32 = 78;
const GAMMA1: i32 = 1 << 17; // 131_072
const Z_BOUND: i32 = GAMMA1 - BETA; // 130_994 (strict `<`)
const OMEGA: usize = 80;
const T1_POLY_BYTES: usize = 320;
const Z_POLY_BYTES: usize = 576;
const W1_POLY_BYTES: usize = 192;
const SIG_Z_OFFSET: usize = 32;
const SIG_H_OFFSET: usize = SIG_Z_OFFSET + L * Z_POLY_BYTES; // 2_336

/// Validates the packed hint vector `h` (`84` bytes) in place per FIPS 204 Algorithm 21
/// (`HintBitUnpack`):
/// - Cumulative counts `h[omega + i]` must be monotonic and `<= omega`.
/// - Within each row `i`, hint indices must be strictly increasing.
/// - All trailing unused hint slots `h[total..omega]` must be `0`.
fn validate_hint(h: &[u8]) -> Result<(), ()> {
    if h.len() != OMEGA + K {
        return Err(());
    }
    let mut index = 0usize;
    for i in 0..K {
        let limit = h[OMEGA + i] as usize;
        if limit < index || limit > OMEGA {
            return Err(());
        }
        let first = index;
        while index < limit {
            if index > first && h[index - 1] >= h[index] {
                return Err(());
            }
            index += 1;
        }
    }
    for &pad in &h[index..OMEGA] {
        if pad != 0 {
            return Err(());
        }
    }
    Ok(())
}

/// Unpacks one 18-bit little-endian `z` polynomial (`576` bytes -> `256` coeffs) and
/// rejects if any coefficient violates `|z_i| < gamma1 - beta = 130_994`.
#[inline(never)]
fn unpack_z_poly_and_check(bytes: &[u8; Z_POLY_BYTES], out: &mut [i32; 256]) -> Result<(), ()> {
    for blk in 0..64 {
        let b = &bytes[blk * 9..(blk + 1) * 9];
        let r0 = (b[0] as u32) | ((b[1] as u32) << 8) | (((b[2] & 0x03) as u32) << 16);
        let r1 = ((b[2] >> 2) as u32) | ((b[3] as u32) << 6) | (((b[4] & 0x0F) as u32) << 14);
        let r2 = ((b[4] >> 4) as u32) | ((b[5] as u32) << 4) | (((b[6] & 0x3F) as u32) << 12);
        let r3 = ((b[6] >> 6) as u32) | ((b[7] as u32) << 2) | ((b[8] as u32) << 10);

        let coeffs = [
            GAMMA1 - (r0 as i32),
            GAMMA1 - (r1 as i32),
            GAMMA1 - (r2 as i32),
            GAMMA1 - (r3 as i32),
        ];
        let base = blk * 4;
        for (o, &v) in coeffs.iter().enumerate() {
            if v <= -Z_BOUND || v >= Z_BOUND {
                return Err(());
            }
            out[base + o] = v;
        }
    }
    Ok(())
}

/// Unpacks one 10-bit little-endian `t1` polynomial (`320` bytes -> `256` coeffs)
/// and shifts left by `d = 13`.
#[inline(never)]
fn unpack_t1_shifted(bytes: &[u8; T1_POLY_BYTES], out: &mut [i32; 256]) {
    for blk in 0..64 {
        let b = &bytes[blk * 5..(blk + 1) * 5];
        let c0 = ((b[0] as u32) | ((b[1] as u32) << 8)) & 0x3FF;
        let c1 = (((b[1] >> 2) as u32) | ((b[2] as u32) << 6)) & 0x3FF;
        let c2 = (((b[2] >> 4) as u32) | ((b[3] as u32) << 4)) & 0x3FF;
        let c3 = (((b[3] >> 6) as u32) | ((b[4] as u32) << 2)) & 0x3FF;

        let base = blk * 4;
        out[base] = (c0 as i32) << D;
        out[base + 1] = (c1 as i32) << D;
        out[base + 2] = (c2 as i32) << D;
        out[base + 3] = (c3 as i32) << D;
    }
}

/// FIPS 204 Algorithm 29 `SampleInBall(rho)` for ML-DSA-44 (`tau = 39`).
#[inline(never)]
fn sample_in_ball(c_tilde: &[u8], c: &mut [i32; 256]) {
    *c = [0i32; 256];
    let mut xof = Shake::shake256();
    xof.absorb(c_tilde);
    let mut reader = xof.finalize();

    let mut sign_bytes = [0u8; 8];
    reader.squeeze(&mut sign_bytes);
    let mut signs = u64::from_le_bytes(sign_bytes);

    let mut byte = [0u8; 1];
    for i in (256 - TAU)..256 {
        let j = loop {
            reader.squeeze(&mut byte);
            if (byte[0] as usize) <= i {
                break byte[0] as usize;
            }
        };
        c[i] = c[j];
        c[j] = 1 - 2 * ((signs & 1) as i32);
        signs >>= 1;
    }
}

/// FIPS 204 Algorithms 30 & 32: `RejNTTPoly(SHAKE128(rho || col || row))`.
#[inline(never)]
fn expand_a_entry(rho: &[u8], row: u8, col: u8, out: &mut [i32; 256]) {
    let mut xof = Shake::shake128();
    xof.absorb(rho);
    xof.absorb(&[col, row]);
    let mut reader = xof.finalize();

    let mut buf = [0u8; 3];
    let mut idx = 0usize;
    while idx < 256 {
        reader.squeeze(&mut buf);
        let val = (buf[0] as u32) | ((buf[1] as u32) << 8) | (((buf[2] & 0x7F) as u32) << 16);
        if val < Q as u32 {
            out[idx] = val as i32;
            idx += 1;
        }
    }
}

/// Applies `UseHint` for row `i` using the validated packed hint slice `row_hints`
/// and 6-bit packs the resulting `256` `w1` coefficients (`0..=43`) into `192` bytes.
#[inline(never)]
fn use_hint_and_pack_w1(acc: &[i32; 256], row_hints: &[u8], out: &mut [u8; W1_POLY_BYTES]) {
    let mut hi = 0usize;
    let mut w = [0u8; 4];
    for blk in 0..64 {
        let base = blk * 4;
        for o in 0..4 {
            let idx = base + o;
            let hint_bit = if hi < row_hints.len() && (row_hints[hi] as usize) == idx {
                hi += 1;
                true
            } else {
                false
            };
            w[o] = use_hint(hint_bit, acc[idx]);
        }
        let p = blk * 3;
        out[p] = w[0] | (w[1] << 6);
        out[p + 1] = (w[1] >> 2) | (w[2] << 4);
        out[p + 2] = (w[2] >> 4) | (w[3] << 2);
    }
}

/// Verifies a pure FIPS 204 ML-DSA-44 signature (`Algorithm 3`, `ML-DSA.Verify`).
///
/// - Rejects `ctx.len() > 255`.
/// - Streams matrix `A_hat` row-by-row so peak stack stays ~8–9 KiB.
/// - Returns `Ok(())` iff the signature is cryptographically valid; otherwise `Err(())`.
#[inline(never)]
pub fn verify_mldsa44(
    pk: &[u8; MLDSA44_PK_LEN],
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8; MLDSA44_SIG_LEN],
) -> Result<(), ()> {
    if ctx.len() > 255 {
        return Err(());
    }

    let rho = &pk[0..32];
    let t1_bytes = &pk[32..MLDSA44_PK_LEN];
    let c_tilde = &sig[0..32];
    let z_bytes = &sig[SIG_Z_OFFSET..SIG_H_OFFSET];
    let h_bytes = &sig[SIG_H_OFFSET..MLDSA44_SIG_LEN];

    // 1. Strict in-place FIPS 204 Algorithm 21 hint validation.
    validate_hint(h_bytes)?;

    // 2. Unpack z[0..4], check ||z||_∞ < gamma1 - beta, and transform to NTT domain.
    let (z_polys, _) = z_bytes.as_chunks::<Z_POLY_BYTES>();
    let mut z_hat = [[0i32; 256]; L];
    for j in 0..L {
        let poly_bytes = z_polys.get(j).ok_or(())?;
        unpack_z_poly_and_check(poly_bytes, &mut z_hat[j])?;
        ntt(&mut z_hat[j]);
    }

    // 3. tr = SHAKE256(pk, 64)
    let mut tr = [0u8; 64];
    {
        let mut h = Shake::shake256();
        h.absorb(pk);
        let mut reader = h.finalize();
        reader.squeeze(&mut tr);
    }

    // 4. mu = SHAKE256(tr || 0x00 || ctx.len() as u8 || ctx || msg, 64)
    let mut mu = [0u8; 64];
    {
        let mut h = Shake::shake256();
        h.absorb(&tr);
        h.absorb(&[0x00, ctx.len() as u8]);
        h.absorb(ctx);
        h.absorb(msg);
        let mut reader = h.finalize();
        reader.squeeze(&mut mu);
    }

    // 5. c_hat = NTT(SampleInBall(c_tilde))
    let mut c_hat = [0i32; 256];
    sample_in_ball(c_tilde, &mut c_hat);
    ntt(&mut c_hat);

    // 6. Stream rows i = 0..4 into w1_hash = SHAKE256(mu || w1Encode(w1'))
    let mut w1_hash = Shake::shake256();
    w1_hash.absorb(&mu);

    let (t1_polys, _) = t1_bytes.as_chunks::<T1_POLY_BYTES>();
    let mut a_poly = [0i32; 256];
    let mut w1_row = [0u8; W1_POLY_BYTES];

    for i in 0..K {
        let mut acc = [0i32; 256];
        for j in 0..L {
            expand_a_entry(rho, i as u8, j as u8, &mut a_poly);
            for k in 0..256 {
                acc[k] += montgomery_mul(a_poly[k], z_hat[j][k]);
            }
        }

        // Reuse a_poly for NTT(t1[i] << 13)
        let t1_poly = t1_polys.get(i).ok_or(())?;
        unpack_t1_shifted(t1_poly, &mut a_poly);
        ntt(&mut a_poly);
        for k in 0..256 {
            acc[k] = reduce32(acc[k] - montgomery_mul(c_hat[k], a_poly[k]));
        }

        intt_from_mont_and_freeze(&mut acc);

        let h_start = if i == 0 {
            0
        } else {
            h_bytes[OMEGA + i - 1] as usize
        };
        let h_end = h_bytes[OMEGA + i] as usize;
        let row_hints = h_bytes.get(h_start..h_end).ok_or(())?;
        use_hint_and_pack_w1(&acc, row_hints, &mut w1_row);
        w1_hash.absorb(&w1_row);
    }

    // 7. Squeeze c_tilde' and constant-time compare against c_tilde
    let mut c_tilde_prime = [0u8; 32];
    let mut reader = w1_hash.finalize();
    reader.squeeze(&mut c_tilde_prime);

    if bool::from(c_tilde_prime.ct_eq(c_tilde)) {
        Ok(())
    } else {
        Err(())
    }
}

/// Builds the 127-byte OpenSSH 10.6 `ssh-mldsa44-ed25519` composite pre-hashed message:
/// `M' = COMPOSITE_PREFIX (32) || COMPOSITE_LABEL (30) || 0x00 (1) || sha512_sig_data (64)`.
pub fn build_composite_m_prime(sha512_sig_data: &[u8; 64]) -> [u8; COMPOSITE_M_PRIME_LEN] {
    let mut m_prime = [0u8; COMPOSITE_M_PRIME_LEN];
    m_prime[0..32].copy_from_slice(COMPOSITE_PREFIX);
    m_prime[32..62].copy_from_slice(COMPOSITE_LABEL);
    m_prime[62] = 0x00;
    m_prime[63..127].copy_from_slice(sha512_sig_data);
    m_prime
}

/// Verifies the ML-DSA-44 half of an OpenSSH 10.6 `ssh-mldsa44-ed25519` composite
/// signature over `m_prime` (from [`build_composite_m_prime`]) using
/// `ctx = COMPOSITE_LABEL`.
pub fn verify_openssh_mldsa44_half(
    mldsa44_pk: &[u8; MLDSA44_PK_LEN],
    m_prime: &[u8; COMPOSITE_M_PRIME_LEN],
    mldsa44_sig: &[u8; MLDSA44_SIG_LEN],
) -> Result<(), ()> {
    verify_mldsa44(mldsa44_pk, COMPOSITE_LABEL, m_prime, mldsa44_sig)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeroize::Zeroize;

    #[test]
    fn shake256_empty_nist_vector() {
        // FIPS 202 SHAKE256("", 32)
        let expected: [u8; 32] = [
            0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13, 0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e,
            0xeb, 0x24, 0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82, 0xb5, 0x0c, 0x27, 0x64,
            0x6e, 0xd5, 0x76, 0x2f,
        ];
        let h = Shake::shake256();
        let mut reader = h.finalize();
        let mut out = [0u8; 32];
        reader.squeeze(&mut out);
        assert_eq!(out, expected);
        reader.zeroize();
        // Verify MED-1: zeroized sponge preserves rate and remains invariant-safe if reused.
        let mut h2 = Shake::shake256();
        h2.absorb(b"abc");
        h2.zeroize();
        let mut r2 = h2.finalize();
        let mut out2 = [0u8; 32];
        r2.squeeze(&mut out2);
        assert_eq!(out2, expected);
    }

    #[test]
    fn shake128_empty_nist_vector() {
        // FIPS 202 SHAKE128("", 32)
        let expected: [u8; 32] = [
            0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d, 0x61, 0x60, 0x45, 0x50, 0x76, 0x05,
            0x85, 0x3e, 0xd7, 0x3b, 0x80, 0x93, 0xf6, 0xef, 0xbc, 0x88, 0xeb, 0x1a, 0x6e, 0xac,
            0xfa, 0x66, 0xef, 0x26,
        ];
        let h = Shake::shake128();
        let mut reader = h.finalize();
        let mut out = [0u8; 32];
        reader.squeeze(&mut out);
        assert_eq!(out, expected);
        reader.zeroize();
    }

    #[test]
    fn ntt_intt_roundtrip_negacyclic_mul() {
        let mut a = [0i32; 256];
        let mut b = [0i32; 256];
        for i in 0..256 {
            a[i] = ((i as i32 * 997) % 262_000) - 131_000;
            b[i] = (i as i32 * 31_337) % Q;
        }
        // Schoolbook negacyclic product
        let mut expected = [0i32; 256];
        for i in 0..256 {
            for j in 0..256 {
                let prod = ((a[i] as i64) * (b[j] as i64)).rem_euclid(Q as i64) as i32;
                if i + j < 256 {
                    expected[i + j] = (expected[i + j] + prod) % Q;
                } else {
                    expected[i + j - 256] = (expected[i + j - 256] - prod).rem_euclid(Q);
                }
            }
        }
        ntt(&mut a);
        ntt(&mut b);
        let mut c = [0i32; 256];
        for i in 0..256 {
            c[i] = reduce32(montgomery_mul(a[i], b[i]));
        }
        intt_from_mont_and_freeze(&mut c);
        assert_eq!(c, expected);
    }

    #[test]
    fn decompose_boundary_values() {
        // r = 0 -> (0, 0)
        assert_eq!(ntt::decompose(0), (0, 0));
        // r = gamma2 -> (0, gamma2)
        assert_eq!(ntt::decompose(ntt::GAMMA2), (0, ntt::GAMMA2));
        // r = gamma2 + 1 -> (1, -gamma2 + 1)
        assert_eq!(ntt::decompose(ntt::GAMMA2 + 1), (1, -ntt::GAMMA2 + 1));
        // r = Q - 1 -> wraparound (0, -1)
        assert_eq!(ntt::decompose(Q - 1), (0, -1));
        // r = Q - gamma2 -> wraparound (0, -gamma2)
        assert_eq!(ntt::decompose(Q - ntt::GAMMA2), (0, -ntt::GAMMA2));
        // r = Q - gamma2 - 1 -> (43, gamma2)
        assert_eq!(ntt::decompose(Q - ntt::GAMMA2 - 1), (43, ntt::GAMMA2));
        // UseHint wraparound: r = Q - 1 has r1 = 0, r0 = -1 <= 0 -> hint=true => 43
        assert_eq!(use_hint(true, Q - 1), 43);
        assert_eq!(use_hint(false, Q - 1), 0);
        // UseHint wraparound: r = Q - gamma2 - 1 has r1 = 43, r0 = +gamma2 > 0 -> hint=true => 0
        assert_eq!(use_hint(true, Q - ntt::GAMMA2 - 1), 0);
    }

    #[test]
    fn composite_m_prime_layout() {
        let digest = [0xA5u8; 64];
        let mp = build_composite_m_prime(&digest);
        assert_eq!(&mp[0..32], COMPOSITE_PREFIX);
        assert_eq!(&mp[32..62], COMPOSITE_LABEL);
        assert_eq!(mp[62], 0x00);
        assert_eq!(&mp[63..127], &digest);
    }

    #[test]
    fn validate_hint_strict_fips204_rules() {
        // Valid empty hint
        let mut h = [0u8; OMEGA + K];
        assert!(validate_hint(&h).is_ok());

        // Valid strictly increasing per-row hints across all 4 rows
        h[0] = 3;
        h[1] = 200;
        h[2] = 0; // row 1 starts fresh at 0
        h[3] = 255;
        h[OMEGA] = 2;
        h[OMEGA + 1] = 4;
        h[OMEGA + 2] = 4;
        h[OMEGA + 3] = 4;
        assert!(validate_hint(&h).is_ok());

        // Non-zero trailing pad byte -> Err
        let mut bad = h;
        bad[4] = 1;
        assert!(validate_hint(&bad).is_err());

        // Duplicate index within row 0 -> Err
        let mut bad = h;
        bad[1] = 3;
        assert!(validate_hint(&bad).is_err());

        // Decreasing index within row 0 -> Err
        let mut bad = h;
        bad[0] = 200;
        bad[1] = 3;
        assert!(validate_hint(&bad).is_err());

        // Non-monotonic cumulative count -> Err
        let mut bad = h;
        bad[OMEGA + 2] = 3;
        assert!(validate_hint(&bad).is_err());

        // Cumulative count > omega -> Err
        let mut bad = h;
        bad[OMEGA + 3] = (OMEGA + 1) as u8;
        assert!(validate_hint(&bad).is_err());
    }

    #[test]
    fn unpack_z_exact_norm_boundaries() {
        fn pack_uniform_z(val: i32) -> [u8; Z_POLY_BYTES] {
            let raw = (GAMMA1 - val) as u32;
            let mut out = [0u8; Z_POLY_BYTES];
            let bits = (raw as u128)
                | ((raw as u128) << 18)
                | ((raw as u128) << 36)
                | ((raw as u128) << 54);
            for blk in 0..64 {
                for i in 0..9 {
                    out[blk * 9 + i] = ((bits >> (8 * i)) & 0xFF) as u8;
                }
            }
            out
        }

        let mut poly = [0i32; 256];
        // Max valid values: +(gamma1 - beta - 1) and -(gamma1 - beta - 1)
        assert!(unpack_z_poly_and_check(&pack_uniform_z(Z_BOUND - 1), &mut poly).is_ok());
        assert_eq!(poly[0], Z_BOUND - 1);
        assert!(unpack_z_poly_and_check(&pack_uniform_z(-(Z_BOUND - 1)), &mut poly).is_ok());
        assert_eq!(poly[255], -(Z_BOUND - 1));

        // Exact boundary +(gamma1 - beta) and -(gamma1 - beta) MUST be rejected
        assert!(unpack_z_poly_and_check(&pack_uniform_z(Z_BOUND), &mut poly).is_err());
        assert!(unpack_z_poly_and_check(&pack_uniform_z(-Z_BOUND), &mut poly).is_err());
    }
}
