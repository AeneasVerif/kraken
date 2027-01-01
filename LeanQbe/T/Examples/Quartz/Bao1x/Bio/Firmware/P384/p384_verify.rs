#![forbid(unsafe_code)]
//! Compact rolled 12×`u32` NIST P-384 (`secp384r1`) ECDSA signature verifier (`Helium #111 #2`).
//!
//! Designed strictly for public-key X.509 / TLS 1.3 `CertificateVerify` signature verification
//! on Let's Encrypt `ISRG Root X2 -> Root YE -> YE1` chains in `#![no_std]` RV32IMAC builds:
//! - **Zero `unsafe`**, **zero heap allocations**, **zero panics**.
//! - **Single shared 12-limb CIOS Montgomery multiplier** (`mont_mul`) and **single shared
//!   modular exponentiation loop** (`mont_pow`) for both field `mod p` and scalar `mod n`,
//!   keeping total RV32 `.text` to ~2.5–4 KiB instead of `p384`'s ~70 KiB unrolled code.
//! - **Strict SEC1 v2.0 public-key parsing** (uncompressed `0x04` and compressed `0x02`/`0x03`,
//!   range checks `< p`, full curve equation check `y^2 ≡ x^3 - 3x + b (mod p)`).
//! - **Strict canonical ASN.1 DER `(r, s)` parsing** (X.690 / RFC 5480: minimal length, no
//!   trailing bytes, no negative integers, no non-minimal leading zeroes, `1 <= r, s < n`,
//!   accepts both low-S and high-S as required by RFC 5280 / TLS 1.3).

/// 384-bit unsigned integer stored as 12 little-endian `u32` limbs.
type Fe = [u32; 12];

const ZERO: Fe = [0u32; 12];
const ONE: Fe = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

// ---------------------------------------------------------------------------
// NIST P-384 (FIPS 186-4 / SEC 2) Constants
// ---------------------------------------------------------------------------

/// `-p^-1 mod 2^32 = 1` (since `p[0] = 0xffff_ffff`).
const P0INV: u32 = 0x0000_0001;
/// `-n^-1 mod 2^32`.
const N0INV: u32 = 0xe88f_dc45;

/// Prime field modulus `p = 2^384 - 2^128 - 2^96 + 2^32 - 1`.
const P: Fe = [
    0xffff_ffff, 0x0000_0000, 0x0000_0000, 0xffff_ffff,
    0xffff_fffe, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff,
    0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff,
];

/// Group order `n`.
const N: Fe = [
    0xccc5_2973, 0xecec_196a, 0x48b0_a77a, 0x581a_0db2,
    0xf437_2ddf, 0xc763_4d81, 0xffff_ffff, 0xffff_ffff,
    0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff,
];

/// `R mod p` where `R = 2^384` (Montgomery representation of `1 mod p`).
const R_MOD_P: Fe = [
    0x0000_0001, 0xffff_ffff, 0xffff_ffff, 0x0000_0000,
    0x0000_0001, 0x0000_0000, 0x0000_0000, 0x0000_0000,
    0x0000_0000, 0x0000_0000, 0x0000_0000, 0x0000_0000,
];

/// `R^2 mod p` (converts normal form to Montgomery form mod `p`).
const R2_MOD_P: Fe = [
    0x0000_0001, 0xffff_fffe, 0x0000_0000, 0x0000_0002,
    0x0000_0000, 0xffff_fffe, 0x0000_0000, 0x0000_0002,
    0x0000_0001, 0x0000_0000, 0x0000_0000, 0x0000_0000,
];

/// `R mod n` (Montgomery representation of `1 mod n`).
const R_MOD_N: Fe = [
    0x333a_d68d, 0x1313_e695, 0xb74f_5885, 0xa7e5_f24d,
    0x0bc8_d220, 0x389c_b27e, 0x0000_0000, 0x0000_0000,
    0x0000_0000, 0x0000_0000, 0x0000_0000, 0x0000_0000,
];

/// `R^2 mod n` (converts normal form to Montgomery form mod `n`).
const R2_MOD_N: Fe = [
    0x19b4_09a9, 0x2d31_9b24, 0xdf1a_a419, 0xff3d_81e5,
    0xfcb8_2947, 0xbc3e_483a, 0x4aab_1cc5, 0xd40d_4917,
    0x2826_6895, 0x3fb0_5b7a, 0x2b39_bf21, 0x0c84_ee01,
];

/// Curve parameter `b * R mod p`.
const B_MONT: Fe = [
    0x9d41_2dcc, 0x0811_8871, 0x7a4c_32ec, 0xf729_add8,
    0x1920_022e, 0x77f2_209b, 0x9493_8ae2, 0xe337_4bee,
    0x1f02_2094, 0xb62b_21f4, 0x604f_bff9, 0xcd08_114b,
];

/// Generator `Gx * R mod p`.
const GX_MONT: Fe = [
    0x49c0_b528, 0x3dd0_7566, 0xa0d6_ce38, 0x20e3_78e2,
    0x541b_4d6e, 0x879c_3afc, 0x59a3_0eff, 0x6454_8684,
    0x614e_de2b, 0x812f_f723, 0x299e_1513, 0x4d3a_adc2,
];

/// Generator `Gy * R mod p`.
const GY_MONT: Fe = [
    0x4b03_a4fe, 0x2304_3dad, 0x7bb4_a9ac, 0xa1bf_a8bf,
    0x2e83_b050, 0x8bad_e756, 0x68f4_ffd9, 0xc6c3_5219,
    0x3969_a840, 0xdd80_0226, 0x5a15_c5e9, 0x2b78_abc2,
];

/// Exponent `p - 2` for Fermat inversion `a^(p-2) mod p`.
const P_MINUS_2: Fe = [
    0xffff_fffd, 0x0000_0000, 0x0000_0000, 0xffff_ffff,
    0xffff_fffe, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff,
    0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff,
];

/// Exponent `(p + 1) / 4` for square root `a^((p+1)/4) mod p` (valid since `p ≡ 3 (mod 4)`).
const P_PLUS_1_DIV_4: Fe = [
    0x4000_0000, 0x0000_0000, 0xc000_0000, 0xbfff_ffff,
    0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff,
    0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0x3fff_ffff,
];

/// Exponent `n - 2` for Fermat scalar inversion `s^(n-2) mod n`.
const N_MINUS_2: Fe = [
    0xccc5_2971, 0xecec_196a, 0x48b0_a77a, 0x581a_0db2,
    0xf437_2ddf, 0xc763_4d81, 0xffff_ffff, 0xffff_ffff,
    0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff,
];

// ---------------------------------------------------------------------------
// 384-bit Limb Primitives & Shared CIOS Montgomery Arithmetic
// ---------------------------------------------------------------------------

#[inline(never)]
fn is_zero(a: &Fe) -> bool {
    let mut acc = 0u32;
    for &w in a {
        acc |= w;
    }
    acc == 0
}

#[inline(never)]
fn ge(a: &Fe, b: &Fe) -> bool {
    for i in (0..12).rev() {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

#[inline(never)]
fn add_raw(a: &Fe, b: &Fe) -> (Fe, u32) {
    let mut out = ZERO;
    let mut carry = 0u64;
    for i in 0..12 {
        let sum = u64::from(a[i]) + u64::from(b[i]) + carry;
        out[i] = sum as u32;
        carry = sum >> 32;
    }
    (out, carry as u32)
}

#[inline(never)]
fn sub_raw(a: &Fe, b: &Fe) -> (Fe, u32) {
    let mut out = ZERO;
    let mut borrow = 0u64;
    for i in 0..12 {
        let ai = u64::from(a[i]);
        let bi = u64::from(b[i]) + borrow;
        if ai >= bi {
            out[i] = (ai - bi) as u32;
            borrow = 0;
        } else {
            out[i] = ((1u64 << 32) + ai - bi) as u32;
            borrow = 1;
        }
    }
    (out, borrow as u32)
}

/// Shared 12×`u32` CIOS Montgomery multiplication: returns `a * b * R^-1 mod m` in `[0, m)`.
///
/// Preconditions: `a < m`, `b < m`, odd 384-bit `m < 2^384`, `m0inv = -m^-1 mod 2^32`.
#[inline(never)]
fn mont_mul(a: &Fe, b: &Fe, m: &Fe, m0inv: u32) -> Fe {
    let mut t = [0u32; 13];
    for &ai_u32 in a {
        let ai = u64::from(ai_u32);
        let mut carry = 0u64;
        for j in 0..12 {
            let prod = u64::from(t[j]) + ai * u64::from(b[j]) + carry;
            t[j] = prod as u32;
            carry = prod >> 32;
        }
        let sum1 = u64::from(t[12]) + carry;
        t[12] = sum1 as u32;
        let t13 = (sum1 >> 32) as u32;

        let u = u64::from(t[0].wrapping_mul(m0inv));
        let mut carry = (u64::from(t[0]) + u * u64::from(m[0])) >> 32;
        for j in 1..12 {
            let prod = u64::from(t[j]) + u * u64::from(m[j]) + carry;
            t[j - 1] = prod as u32;
            carry = prod >> 32;
        }
        let sum2 = u64::from(t[12]) + carry;
        t[11] = sum2 as u32;
        t[12] = t13 + (sum2 >> 32) as u32;
    }

    let mut res = ZERO;
    res.copy_from_slice(&t[..12]);
    if t[12] != 0 || ge(&res, m) {
        sub_raw(&res, m).0
    } else {
        res
    }
}

/// Shared binary square-and-multiply in Montgomery domain: returns `base^exp mod m`.
#[inline(never)]
fn mont_pow(base: &Fe, exp: &Fe, m: &Fe, m0inv: u32, one_mont: &Fe) -> Fe {
    let mut acc = *one_mont;
    for i in (0..12).rev() {
        let w = exp[i];
        for bit in (0..32).rev() {
            acc = mont_mul(&acc, &acc, m, m0inv);
            if (w >> bit) & 1 != 0 {
                acc = mont_mul(&acc, base, m, m0inv);
            }
        }
    }
    acc
}

// ---------------------------------------------------------------------------
// Field (mod p) & Scalar (mod n) Helpers
// ---------------------------------------------------------------------------

#[inline(never)]
fn fe_add(a: &Fe, b: &Fe) -> Fe {
    let (s, carry) = add_raw(a, b);
    if carry != 0 || ge(&s, &P) {
        sub_raw(&s, &P).0
    } else {
        s
    }
}

#[inline(never)]
fn fe_sub(a: &Fe, b: &Fe) -> Fe {
    let (d, borrow) = sub_raw(a, b);
    if borrow != 0 {
        add_raw(&d, &P).0
    } else {
        d
    }
}

#[inline(never)]
fn fe_dbl(a: &Fe) -> Fe {
    fe_add(a, a)
}

#[inline(never)]
fn fe_mul(a: &Fe, b: &Fe) -> Fe {
    mont_mul(a, b, &P, P0INV)
}

#[inline(never)]
fn fe_sqr(a: &Fe) -> Fe {
    fe_mul(a, a)
}

#[inline(never)]
fn fe_inv(a: &Fe) -> Fe {
    mont_pow(a, &P_MINUS_2, &P, P0INV, &R_MOD_P)
}

#[inline(never)]
fn sc_mul(a: &Fe, b: &Fe) -> Fe {
    mont_mul(a, b, &N, N0INV)
}

#[inline(never)]
fn sc_inv(a: &Fe) -> Fe {
    mont_pow(a, &N_MINUS_2, &N, N0INV, &R_MOD_N)
}

#[inline(never)]
fn fe_from_be_bytes(bytes: &[u8; 48]) -> Fe {
    let mut out = ZERO;
    for i in 0..12 {
        let off = (11 - i) * 4;
        out[i] = u32::from_be_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
        ]);
    }
    out
}

#[inline]
fn reduce_mod_n(x: &Fe) -> Fe {
    // Both 2^384 and p satisfy < 2*n, so at most one subtraction is ever needed.
    if ge(x, &N) {
        sub_raw(x, &N).0
    } else {
        *x
    }
}

// ---------------------------------------------------------------------------
// Jacobian Elliptic Curve Arithmetic (a = -3, Montgomery coordinates)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct AffinePoint {
    x: Fe,
    y: Fe,
}

#[derive(Clone, Copy)]
struct JacPoint {
    x: Fe,
    y: Fe,
    z: Fe,
}

impl JacPoint {
    const INF: Self = Self {
        x: ZERO,
        y: ZERO,
        z: ZERO,
    };
}

/// Jacobian point doubling for `y^2 = x^3 - 3x + b` (EFD `dbl-2001-b`).
#[inline(never)]
fn pt_double(p: &JacPoint) -> JacPoint {
    if is_zero(&p.z) || is_zero(&p.y) {
        return JacPoint::INF;
    }
    let delta = fe_sqr(&p.z);
    let gamma = fe_sqr(&p.y);
    let beta = fe_mul(&p.x, &gamma);
    let t1 = fe_sub(&p.x, &delta);
    let t2 = fe_add(&p.x, &delta);
    let t3 = fe_mul(&t1, &t2);
    let alpha = fe_add(&fe_dbl(&t3), &t3);

    let beta2 = fe_dbl(&beta);
    let beta4 = fe_dbl(&beta2);
    let beta8 = fe_dbl(&beta4);
    let x3 = fe_sub(&fe_sqr(&alpha), &beta8);

    let g2 = fe_sqr(&gamma);
    let g2_2 = fe_dbl(&g2);
    let g2_4 = fe_dbl(&g2_2);
    let g2_8 = fe_dbl(&g2_4);
    let y3 = fe_sub(&fe_mul(&alpha, &fe_sub(&beta4, &x3)), &g2_8);
    let z3 = fe_dbl(&fe_mul(&p.y, &p.z));

    JacPoint {
        x: x3,
        y: y3,
        z: z3,
    }
}

/// Complete mixed Jacobian + Affine point addition (`P + Q`, handling `∞`, `P == Q`, `P == -Q`).
#[inline(never)]
fn pt_add(p: &JacPoint, q: &AffinePoint) -> JacPoint {
    if is_zero(&p.z) {
        return JacPoint {
            x: q.x,
            y: q.y,
            z: R_MOD_P,
        };
    }
    let z1z1 = fe_sqr(&p.z);
    let u2 = fe_mul(&q.x, &z1z1);
    let s2 = fe_mul(&q.y, &fe_mul(&p.z, &z1z1));
    let h = fe_sub(&u2, &p.x);
    let r = fe_sub(&s2, &p.y);
    if is_zero(&h) {
        if is_zero(&r) {
            return pt_double(p);
        }
        return JacPoint::INF;
    }
    let hh = fe_sqr(&h);
    let hhh = fe_mul(&h, &hh);
    let v = fe_mul(&p.x, &hh);
    let x3 = fe_sub(&fe_sub(&fe_sqr(&r), &hhh), &fe_dbl(&v));
    let y3 = fe_sub(&fe_mul(&r, &fe_sub(&v, &x3)), &fe_mul(&p.y, &hhh));
    let z3 = fe_mul(&p.z, &h);
    JacPoint {
        x: x3,
        y: y3,
        z: z3,
    }
}

#[inline(never)]
fn jac_to_affine(p: &JacPoint) -> Option<AffinePoint> {
    if is_zero(&p.z) {
        return None;
    }
    let z_inv = fe_inv(&p.z);
    let z_inv2 = fe_sqr(&z_inv);
    let z_inv3 = fe_mul(&z_inv2, &z_inv);
    Some(AffinePoint {
        x: fe_mul(&p.x, &z_inv2),
        y: fe_mul(&p.y, &z_inv3),
    })
}

// ---------------------------------------------------------------------------
// Strict SEC1 Public Key Parsing & Curve Verification
// ---------------------------------------------------------------------------

#[inline(never)]
fn parse_sec1_pubkey(sec1: &[u8]) -> Result<AffinePoint, ()> {
    let &tag = sec1.first().ok_or(())?;
    match tag {
        0x04 => {
            if sec1.len() != 97 {
                return Err(());
            }
            let x_bytes: &[u8; 48] = sec1[1..49].try_into().map_err(|_| ())?;
            let y_bytes: &[u8; 48] = sec1[49..97].try_into().map_err(|_| ())?;
            let x = fe_from_be_bytes(x_bytes);
            let y = fe_from_be_bytes(y_bytes);
            if ge(&x, &P) || ge(&y, &P) {
                return Err(());
            }
            let xm = fe_mul(&x, &R2_MOD_P);
            let ym = fe_mul(&y, &R2_MOD_P);
            let lhs = fe_sqr(&ym);
            let rhs = curve_rhs(&xm);
            if lhs != rhs {
                return Err(());
            }
            Ok(AffinePoint { x: xm, y: ym })
        }
        0x02 | 0x03 => {
            if sec1.len() != 49 {
                return Err(());
            }
            let x_bytes: &[u8; 48] = sec1[1..49].try_into().map_err(|_| ())?;
            let x = fe_from_be_bytes(x_bytes);
            if ge(&x, &P) {
                return Err(());
            }
            let xm = fe_mul(&x, &R2_MOD_P);
            let rhs = curve_rhs(&xm);
            let mut ym = mont_pow(&rhs, &P_PLUS_1_DIV_4, &P, P0INV, &R_MOD_P);
            if fe_sqr(&ym) != rhs {
                return Err(());
            }
            let y_norm = fe_mul(&ym, &ONE);
            let want_odd = u32::from(tag & 1);
            if (y_norm[0] & 1) != want_odd {
                if is_zero(&y_norm) {
                    return Err(());
                }
                ym = fe_sub(&ZERO, &ym);
            }
            Ok(AffinePoint { x: xm, y: ym })
        }
        _ => Err(()),
    }
}

#[inline(never)]
fn curve_rhs(xm: &Fe) -> Fe {
    let x3 = fe_mul(&fe_sqr(xm), xm);
    let three_x = fe_add(&fe_dbl(xm), xm);
    fe_add(&fe_sub(&x3, &three_x), &B_MONT)
}

// ---------------------------------------------------------------------------
// Strict Canonical ASN.1 DER (r, s) Signature Parsing (X.690 / RFC 5480)
// ---------------------------------------------------------------------------

#[inline(never)]
fn parse_der_int(input: &[u8]) -> Result<(Fe, &[u8]), ()> {
    if input.len() < 2 || input[0] != 0x02 {
        return Err(());
    }
    let len = usize::from(input[1]);
    // Max canonical P-384 INTEGER length is 49 bytes (0x00 sign byte + 48 value bytes < 0x80).
    if len == 0 || len > 49 || input.len() < 2 + len {
        return Err(());
    }
    let mut val = &input[2..2 + len];
    let rest = &input[2 + len..];

    // Reject negative integers (MSB set without leading 0x00 sign byte).
    if val[0] & 0x80 != 0 {
        return Err(());
    }
    // Reject non-minimal leading 0x00: allowed ONLY when next byte has MSB set.
    if val[0] == 0x00 {
        if val.len() == 1 || (val[1] & 0x80 == 0) {
            return Err(());
        }
        val = &val[1..];
    }
    if val.len() > 48 {
        return Err(());
    }
    let mut buf = [0u8; 48];
    buf[48 - val.len()..].copy_from_slice(val);
    let v = fe_from_be_bytes(&buf);
    if is_zero(&v) || ge(&v, &N) {
        return Err(());
    }
    Ok((v, rest))
}

#[inline(never)]
fn parse_der_sig(der: &[u8]) -> Result<(Fe, Fe), ()> {
    // Helium #117 INFO-01: Max canonical P-384 DER `(r, s)` SEQUENCE body is
    // `2 * (1 + 1 + 49) = 102 = 0x66 < 0x80`, so any long-form or indefinite
    // length (`der[1] >= 0x80`) is non-canonical or oversized.
    if der.len() < 2 || der[0] != 0x30 || der[1] >= 0x80 {
        return Err(());
    }
    let seq_len = usize::from(der[1]);
    let body = &der[2..];
    if body.len() != seq_len {
        return Err(());
    }
    let (r, rest) = parse_der_int(body)?;
    let (s, tail) = parse_der_int(rest)?;
    if !tail.is_empty() {
        return Err(());
    }
    Ok((r, s))
}

// ---------------------------------------------------------------------------
// Public Entry Point: Pre-Hashed P-384 ECDSA Verification
// ---------------------------------------------------------------------------

/// Verify a strict ASN.1 DER-encoded NIST P-384 ECDSA signature against a SEC1-encoded
/// public key (uncompressed `0x04` or compressed `0x02`/`0x03`) and 48-byte SHA-384 digest.
#[inline(never)]
pub(crate) fn verify_p384_prehash_der(
    sec1_pubkey: &[u8],
    prehash: &[u8; 48],
    der_sig: &[u8],
) -> Result<(), ()> {
    let q = parse_sec1_pubkey(sec1_pubkey)?;
    let (r, s) = parse_der_sig(der_sig)?;

    let e = reduce_mod_n(&fe_from_be_bytes(prehash));
    let s_mont = sc_mul(&s, &R2_MOD_N);
    let w_mont = sc_inv(&s_mont); // s^-1 * R mod n
    // Multiplying normal-form `e`, `r` by Montgomery-form `w_mont` yields normal-form `u1`, `u2`!
    let u1 = sc_mul(&e, &w_mont);
    let u2 = sc_mul(&r, &w_mont);

    let g = AffinePoint {
        x: GX_MONT,
        y: GY_MONT,
    };
    let g_jac = JacPoint {
        x: GX_MONT,
        y: GY_MONT,
        z: R_MOD_P,
    };
    let gq = jac_to_affine(&pt_add(&g_jac, &q));

    // Shamir's trick: compute u1*G + u2*Q in a single 384-bit double-and-add loop.
    let mut acc = JacPoint::INF;
    for i in (0..12).rev() {
        let w1 = u1[i];
        let w2 = u2[i];
        for bit in (0..32).rev() {
            acc = pt_double(&acc);
            let b1 = (w1 >> bit) & 1;
            let b2 = (w2 >> bit) & 1;
            match (b1, b2) {
                (1, 0) => acc = pt_add(&acc, &g),
                (0, 1) => acc = pt_add(&acc, &q),
                (1, 1) => {
                    if let Some(ref gq_aff) = gq {
                        acc = pt_add(&acc, gq_aff);
                    }
                }
                _ => {}
            }
        }
    }

    let r_aff = jac_to_affine(&acc).ok_or(())?;
    let x_norm = fe_mul(&r_aff.x, &ONE);
    let v = reduce_mod_n(&x_norm);
    if v == r { Ok(()) } else { Err(()) }
}

// ---------------------------------------------------------------------------
// Exhaustive Unit Tests & Cross-Checks against RustCrypto `p384`
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;
    use p384::ecdsa::signature::hazmat::PrehashSigner as _;
    use p384::ecdsa::{DerSignature, Signature, SigningKey};
    use p384::elliptic_curve::sec1::ToEncodedPoint as _;
    use p384::{ProjectivePoint, Scalar, U384};
    use sha2::Digest as _;

    fn encode_der_int(val: &[u8]) -> Vec<u8> {
        let mut s = val;
        while s.len() > 1 && s[0] == 0 {
            s = &s[1..];
        }
        let mut out = Vec::new();
        out.push(0x02);
        if s[0] & 0x80 != 0 {
            out.push((s.len() + 1) as u8);
            out.push(0x00);
        } else {
            out.push(s.len() as u8);
        }
        out.extend_from_slice(s);
        out
    }

    fn encode_der_sig(r: &[u8; 48], s: &[u8; 48]) -> Vec<u8> {
        let ri = encode_der_int(r);
        let si = encode_der_int(s);
        let mut out = Vec::new();
        out.push(0x30);
        out.push((ri.len() + si.len()) as u8);
        out.extend_from_slice(&ri);
        out.extend_from_slice(&si);
        out
    }

    fn fe_to_be_bytes(a: &Fe) -> [u8; 48] {
        let mut out = [0u8; 48];
        for i in 0..12 {
            let off = (11 - i) * 4;
            out[off..off + 4].copy_from_slice(&a[i].to_be_bytes());
        }
        out
    }

    #[test]
    fn constants_and_montgomery_identities() {
        // Verify -p^-1 mod 2^32 and -n^-1 mod 2^32
        assert_eq!(P[0].wrapping_mul(P0INV), 0xffff_ffff);
        assert_eq!(N[0].wrapping_mul(N0INV), 0xffff_ffff);

        // Verify R * R^-1 = 1 in Montgomery domain for both P and N
        assert_eq!(fe_mul(&R_MOD_P, &ONE), ONE);
        assert_eq!(fe_mul(&ONE, &R2_MOD_P), R_MOD_P);
        assert_eq!(fe_mul(&R_MOD_P, &R_MOD_P), R_MOD_P);

        assert_eq!(sc_mul(&R_MOD_N, &ONE), ONE);
        assert_eq!(sc_mul(&ONE, &R2_MOD_N), R_MOD_N);
        assert_eq!(sc_mul(&R_MOD_N, &R_MOD_N), R_MOD_N);

        // Verify G is on curve
        assert_eq!(fe_sqr(&GY_MONT), curve_rhs(&GX_MONT));

        // Verify inverse roundtrips for P and N
        let a = [
            0x1234_5678, 0x9abc_def0, 0xfedc_ba98, 0x7654_3210,
            0xdead_beef, 0xcafe_babe, 0x0123_4567, 0x89ab_cdef,
            0x5555_aaaa, 0x3333_cccc, 0x1111_eeee, 0x0f0f_f0f0,
        ];
        let a_mp = fe_mul(&a, &R2_MOD_P);
        assert_eq!(fe_mul(&a_mp, &fe_inv(&a_mp)), R_MOD_P);

        let a_mn = sc_mul(&a, &R2_MOD_N);
        assert_eq!(sc_mul(&a_mn, &sc_inv(&a_mn)), R_MOD_N);
    }

    #[test]
    fn crosscheck_60_signatures_low_and_high_s_compressed_and_uncompressed() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next_u8 = || -> u8 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 56) as u8
        };

        let lengths = [0usize, 1, 47, 48, 49, 111, 112, 113, 127, 128, 129, 256, 1024];

        for i in 0..60usize {
            let mut sk_bytes = [0u8; 48];
            for b in &mut sk_bytes {
                *b = next_u8();
            }
            sk_bytes[0] &= 0x7f; // guarantee < n
            sk_bytes[47] |= 1; // guarantee > 0
            let sk = SigningKey::from_slice(&sk_bytes).expect("valid P-384 scalar");

            let msg_len = lengths[i % lengths.len()];
            let msg: Vec<u8> = (0..msg_len).map(|_| next_u8()).collect();
            let digest: [u8; 48] = sha2::Sha384::digest(&msg).into();

            let sig: Signature = sk.sign_prehash(&digest).expect("sign_prehash");
            let der_orig: DerSignature = sig.to_der();

            let pk_uncomp = sk.verifying_key().to_encoded_point(false);
            let pk_comp = sk.verifying_key().to_encoded_point(true);

            // 1. Original signature (uncompressed + compressed)
            verify_p384_prehash_der(pk_uncomp.as_bytes(), &digest, der_orig.as_bytes())
                .expect("uncompressed pubkey + original sig MUST verify");
            verify_p384_prehash_der(pk_comp.as_bytes(), &digest, der_orig.as_bytes())
                .expect("compressed pubkey + original sig MUST verify");

            // 2. Flip S -> N - S to test BOTH low-S and high-S!
            let raw = sig.to_bytes();
            let r_bytes: [u8; 48] = raw[..48].try_into().unwrap();
            let s_bytes: [u8; 48] = raw[48..96].try_into().unwrap();
            let s_fe = fe_from_be_bytes(&s_bytes);
            let s_neg_bytes = fe_to_be_bytes(&sub_raw(&N, &s_fe).0);
            let der_flipped_s = encode_der_sig(&r_bytes, &s_neg_bytes);

            verify_p384_prehash_der(pk_uncomp.as_bytes(), &digest, &der_flipped_s)
                .expect("flipped S (low-S <-> high-S) MUST verify");
            verify_p384_prehash_der(pk_comp.as_bytes(), &digest, &der_flipped_s)
                .expect("compressed pubkey + flipped S MUST verify");

            // 3. Bit-flipped digest MUST reject
            let mut bad_digest = digest;
            bad_digest[i % 48] ^= 1 << (i % 8);
            assert!(
                verify_p384_prehash_der(pk_uncomp.as_bytes(), &bad_digest, der_orig.as_bytes())
                    .is_err()
            );

            // 4. Bit-flipped pubkey MUST reject
            let mut bad_pk = pk_uncomp.as_bytes().to_vec();
            bad_pk[1 + (i % 96)] ^= 0x01;
            assert!(
                verify_p384_prehash_der(&bad_pk, &digest, der_orig.as_bytes()).is_err()
            );

            // 5. Bit-flipped signature body MUST reject
            let mut bad_sig = der_orig.as_bytes().to_vec();
            let idx = bad_sig.len() - 1;
            bad_sig[idx] ^= 0x01;
            assert!(
                verify_p384_prehash_der(pk_uncomp.as_bytes(), &digest, &bad_sig).is_err()
            );
        }
    }

    #[test]
    fn edge_cases_q_equals_g_minus_g_and_zero_u1() {
        // Test Q = G (d = 1): triggers G + Q == 2*G (doubling branch in precompute)
        let mut d1 = [0u8; 48];
        d1[47] = 1;
        let sk1 = SigningKey::from_slice(&d1).unwrap();
        let pk1_u = sk1.verifying_key().to_encoded_point(false);
        let pk1_c = sk1.verifying_key().to_encoded_point(true);

        // Zero digest => u1 == 0!
        let zero_digest = [0u8; 48];
        let sig1: Signature = sk1.sign_prehash(&zero_digest).unwrap();
        verify_p384_prehash_der(pk1_u.as_bytes(), &zero_digest, sig1.to_der().as_bytes())
            .expect("Q=G, e=0 (u1=0) MUST verify");
        verify_p384_prehash_der(pk1_c.as_bytes(), &zero_digest, sig1.to_der().as_bytes())
            .expect("Q=G compressed, e=0 MUST verify");

        // Test Q = -G (d = n - 1): triggers G + Q == INF in Shamir precompute!
        let d_neg1 = fe_to_be_bytes(&sub_raw(&N, &ONE).0);
        let sk_neg1 = SigningKey::from_slice(&d_neg1).unwrap();
        let pk_neg1_u = sk_neg1.verifying_key().to_encoded_point(false);
        let pk_neg1_c = sk_neg1.verifying_key().to_encoded_point(true);

        let digest: [u8; 48] = sha2::Sha384::digest(b"Q = -G edge case").into();
        let sig_neg1: Signature = sk_neg1.sign_prehash(&digest).unwrap();
        verify_p384_prehash_der(
            pk_neg1_u.as_bytes(),
            &digest,
            sig_neg1.to_der().as_bytes(),
        )
        .expect("Q=-G (G+Q=INF) MUST verify");
        verify_p384_prehash_der(
            pk_neg1_c.as_bytes(),
            &digest,
            sig_neg1.to_der().as_bytes(),
        )
        .expect("Q=-G compressed MUST verify");

        // Test e >= n (all 0xff digest -> reduced mod n)
        let ff_digest = [0xffu8; 48];
        let sig_ff: Signature = sk_neg1.sign_prehash(&ff_digest).unwrap();
        verify_p384_prehash_der(pk_neg1_u.as_bytes(), &ff_digest, sig_ff.to_der().as_bytes())
            .expect("digest = 0xff..ff (> n) MUST verify");

        // Construct a synthetic valid signature where u1*G + u2*Q = 2*G (forces P==Q during Shamir)
        // Pick d = 1 (Q = G), k = 2 -> R = 2*G, r = x(2*G) mod n, pick e = r -> s = (e + d*r)/k = r.
        // Then u1 = e/s = 1, u2 = r/s = 1 => u1*G + u2*Q = G + G = 2*G!
        let two_g = (ProjectivePoint::GENERATOR + ProjectivePoint::GENERATOR).to_affine();
        let two_g_ep = two_g.to_encoded_point(false);
        let r_bytes: [u8; 48] = (*two_g_ep.x().unwrap()).into();
        let r_scalar = <Scalar as p384::elliptic_curve::ops::Reduce<U384>>::reduce_bytes(
            (&r_bytes).into(),
        );
        let r_mod_n: [u8; 48] = r_scalar.to_bytes().into();
        let syn_der = encode_der_sig(&r_mod_n, &r_mod_n);
        verify_p384_prehash_der(pk1_u.as_bytes(), &r_mod_n, &syn_der)
            .expect("synthetic u1=1, u2=1, Q=G MUST verify");

        // Construct a signature whose u1*G + u2*Q = INF (Q = -G, u1 = u2 = 1 => G + (-G) = INF) -> MUST REJECT!
        assert!(
            verify_p384_prehash_der(pk_neg1_u.as_bytes(), &r_mod_n, &syn_der).is_err(),
            "u1*G + u2*Q == INF MUST be rejected"
        );
    }

    #[test]
    fn rejects_invalid_sec1_public_keys() {
        let sk = SigningKey::from_slice(&[0x33u8; 48]).unwrap();
        let digest = [0x11u8; 48];
        let sig: Signature = sk.sign_prehash(&digest).unwrap();
        let der = sig.to_der();
        let pk_u = sk.verifying_key().to_encoded_point(false);
        let pk_c = sk.verifying_key().to_encoded_point(true);

        // Empty & infinity
        assert!(verify_p384_prehash_der(&[], &digest, der.as_bytes()).is_err());
        assert!(verify_p384_prehash_der(&[0x00], &digest, der.as_bytes()).is_err());

        // Wrong lengths
        assert!(verify_p384_prehash_der(&pk_u.as_bytes()[..96], &digest, der.as_bytes()).is_err());
        assert!(verify_p384_prehash_der(&pk_c.as_bytes()[..48], &digest, der.as_bytes()).is_err());
        let mut too_long = pk_u.as_bytes().to_vec();
        too_long.push(0x00);
        assert!(verify_p384_prehash_der(&too_long, &digest, der.as_bytes()).is_err());

        // Unknown / hybrid tags
        let mut hybrid = pk_u.as_bytes().to_vec();
        hybrid[0] = 0x06;
        assert!(verify_p384_prehash_der(&hybrid, &digest, der.as_bytes()).is_err());
        hybrid[0] = 0x07;
        assert!(verify_p384_prehash_der(&hybrid, &digest, der.as_bytes()).is_err());

        // x >= p and y >= p (uncompressed)
        let p_bytes = fe_to_be_bytes(&P);
        let mut x_eq_p = pk_u.as_bytes().to_vec();
        x_eq_p[1..49].copy_from_slice(&p_bytes);
        assert!(verify_p384_prehash_der(&x_eq_p, &digest, der.as_bytes()).is_err());

        let mut y_eq_p = pk_u.as_bytes().to_vec();
        y_eq_p[49..97].copy_from_slice(&p_bytes);
        assert!(verify_p384_prehash_der(&y_eq_p, &digest, der.as_bytes()).is_err());

        // x >= p (compressed)
        let mut comp_x_eq_p = vec![0x02u8; 49];
        comp_x_eq_p[1..49].copy_from_slice(&p_bytes);
        assert!(verify_p384_prehash_der(&comp_x_eq_p, &digest, der.as_bytes()).is_err());

        // Off-curve uncompressed (x, y+1)
        let mut off_curve = pk_u.as_bytes().to_vec();
        off_curve[96] ^= 0x01;
        assert!(verify_p384_prehash_der(&off_curve, &digest, der.as_bytes()).is_err());

        // Off-curve compressed (find an x where x^3 - 3x + b is a quadratic non-residue)
        let mut found_non_residue = false;
        for cand in 1u8..64 {
            let mut comp_bad = [0u8; 49];
            comp_bad[0] = 0x02;
            comp_bad[48] = cand;
            if parse_sec1_pubkey(&comp_bad).is_err() {
                found_non_residue = true;
                assert!(verify_p384_prehash_der(&comp_bad, &digest, der.as_bytes()).is_err());
                break;
            }
        }
        assert!(found_non_residue, "expected to find an off-curve compressed x");
    }

    #[test]
    fn rejects_non_canonical_der_and_out_of_range_scalars() {
        let sk = SigningKey::from_slice(&[0x55u8; 48]).unwrap();
        let digest: [u8; 48] = sha2::Sha384::digest(b"der strictness").into();
        let sig: Signature = sk.sign_prehash(&digest).unwrap();
        let pk_u = sk.verifying_key().to_encoded_point(false);
        let raw = sig.to_bytes();
        let r_bytes: [u8; 48] = raw[..48].try_into().unwrap();
        let s_bytes: [u8; 48] = raw[48..96].try_into().unwrap();
        let valid_der = encode_der_sig(&r_bytes, &s_bytes);
        verify_p384_prehash_der(pk_u.as_bytes(), &digest, &valid_der).unwrap();

        // 1. Trailing byte after SEQUENCE
        let mut trailing = valid_der.clone();
        trailing.push(0x00);
        assert!(verify_p384_prehash_der(pk_u.as_bytes(), &digest, &trailing).is_err());

        // 2. Trailing byte INSIDE SEQUENCE
        let mut inner_trailing = valid_der.clone();
        inner_trailing[1] += 1;
        inner_trailing.push(0x00);
        assert!(verify_p384_prehash_der(pk_u.as_bytes(), &digest, &inner_trailing).is_err());

        // 3. Long-form SEQUENCE length 0x81 <len> when len < 0x80 (non-minimal!)
        let mut long_form = Vec::new();
        long_form.push(0x30);
        long_form.push(0x81);
        long_form.push(valid_der[1]);
        long_form.extend_from_slice(&valid_der[2..]);
        assert!(verify_p384_prehash_der(pk_u.as_bytes(), &digest, &long_form).is_err());

        // 4. Indefinite length 0x80
        let mut indef = valid_der.clone();
        indef[1] = 0x80;
        assert!(verify_p384_prehash_der(pk_u.as_bytes(), &digest, &indef).is_err());

        // 5. Non-minimal leading 0x00 on INTEGER (next byte < 0x80)
        let bad_leading_zero = [0x30, 0x07, 0x02, 0x02, 0x00, 0x01, 0x02, 0x01, 0x01];
        assert!(parse_der_sig(&bad_leading_zero).is_err());

        // 6. Negative INTEGER (MSB set without leading 0x00)
        let negative_r = [0x30, 0x06, 0x02, 0x01, 0x80, 0x02, 0x01, 0x01];
        assert!(parse_der_sig(&negative_r).is_err());

        // 7. Empty INTEGER
        let empty_r = [0x30, 0x05, 0x02, 0x00, 0x02, 0x01, 0x01];
        assert!(parse_der_sig(&empty_r).is_err());

        // 8. r == 0 and s == 0
        let r_zero = [0x30, 0x06, 0x02, 0x01, 0x00, 0x02, 0x01, 0x01];
        let s_zero = [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x00];
        assert!(parse_der_sig(&r_zero).is_err());
        assert!(parse_der_sig(&s_zero).is_err());

        // 9. r == n and s == n
        let n_bytes = fe_to_be_bytes(&N);
        let one_bytes = fe_to_be_bytes(&ONE);
        assert!(parse_der_sig(&encode_der_sig(&n_bytes, &one_bytes)).is_err());
        assert!(parse_der_sig(&encode_der_sig(&one_bytes, &n_bytes)).is_err());

        // 10. 49-byte integer with non-zero leading byte (overflows 384 bits)
        let mut over49 = vec![0x30, 0x36, 0x02, 49];
        over49.push(0x01);
        over49.extend_from_slice(&[0x00; 48]);
        over49.extend_from_slice(&[0x02, 0x01, 0x01]);
        assert!(parse_der_sig(&over49).is_err());

        // 11. Valid short r=1, s=1 parses cleanly (and fails crypto verify against real digest)
        let short_ok = [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01];
        assert_eq!(parse_der_sig(&short_ok), Ok((ONE, ONE)));
        assert!(verify_p384_prehash_der(pk_u.as_bytes(), &digest, &short_ok).is_err());
    }

    #[test]
    fn verifies_real_isrg_root_x2_self_signature() {
        use rustls::pki_types::SignatureVerificationAlgorithm as _;

        // Real production Let's Encrypt ISRG Root X2 self-signed P-384/SHA-384 certificate
        let cert = crate::tls_client::ISRG_ROOT_X2_DER;
        assert_eq!(cert.len(), 543);
        let tbs = &cert[4..425];
        let sig_der = &cert[440..543];
        // SubjectPublicKeyInfo BIT STRING (0x03 0x62 0x00 || 0x04 || X(48) || Y(48))
        let oid = [0x06, 0x05, 0x2b, 0x81, 0x04, 0x00, 0x22];
        let oid_pos = cert
            .windows(oid.len())
            .position(|w| w == oid)
            .expect("secp384r1 OID");
        let bit_str = oid_pos + oid.len();
        assert_eq!(&cert[bit_str..bit_str + 3], &[0x03, 0x62, 0x00]);
        let pk_sec1 = &cert[bit_str + 3..bit_str + 3 + 97];
        assert_eq!(pk_sec1[0], 0x04);

        crate::tls_provider::ECDSA_P384_SHA384
            .verify_signature(pk_sec1, tbs, sig_der)
            .expect("real ISRG Root X2 P-384/SHA-384 self-signature MUST verify");

        // Flip 1 bit in TBS -> MUST reject
        let mut bad_tbs = tbs.to_vec();
        bad_tbs[42] ^= 0x80;
        assert!(
            crate::tls_provider::ECDSA_P384_SHA384
                .verify_signature(pk_sec1, &bad_tbs, sig_der)
                .is_err()
        );
    }

    #[test]
    fn ecdsa_p384_sha384_boundary_message_lengths() {
        use p384::ecdsa::signature::Signer as _;
        use rustls::pki_types::SignatureVerificationAlgorithm as _;

        let sk = SigningKey::from_slice(&[0x77u8; 48]).unwrap();
        let pk_u = sk.verifying_key().to_encoded_point(false);
        let pk_c = sk.verifying_key().to_encoded_point(true);

        for len in [0usize, 111, 112, 128, 1024] {
            let msg: Vec<u8> = (0..len)
                .map(|i| (i as u8).wrapping_mul(29).wrapping_add(3))
                .collect();
            let sig: DerSignature = sk.sign(&msg);
            crate::tls_provider::ECDSA_P384_SHA384
                .verify_signature(pk_u.as_bytes(), &msg, sig.as_bytes())
                .expect("uncompressed boundary msg MUST verify");
            crate::tls_provider::ECDSA_P384_SHA384
                .verify_signature(pk_c.as_bytes(), &msg, sig.as_bytes())
                .expect("compressed boundary msg MUST verify");
        }
    }

    fn from_hex(hex_str: &str) -> Vec<u8> {
        let bytes: Vec<u8> = hex_str
            .bytes()
            .filter(|b| !b.is_ascii_whitespace())
            .collect();
        assert_eq!(bytes.len() % 2, 0, "hex length must be even");
        let nibble = |c: u8| -> u8 {
            match c {
                b'0'..=b'9' => c - b'0',
                b'a'..=b'f' => c - b'a' + 10,
                b'A'..=b'F' => c - b'A' + 10,
                _ => panic!("invalid hex byte: {c:#x}"),
            }
        };
        bytes
            .chunks_exact(2)
            .map(|pair| (nibble(pair[0]) << 4) | nibble(pair[1]))
            .collect()
    }

    fn from_hex_48(hex_str: &str) -> [u8; 48] {
        from_hex(hex_str).try_into().expect("expected 48-byte hex")
    }

    fn compress_sec1_uncompressed(uncomp: &[u8]) -> [u8; 49] {
        assert_eq!(uncomp.len(), 97);
        assert_eq!(uncomp[0], 0x04);
        let mut comp = [0u8; 49];
        comp[0] = if uncomp[96] & 1 == 0 { 0x02 } else { 0x03 };
        comp[1..49].copy_from_slice(&uncomp[1..49]);
        comp
    }

    #[test]
    fn rfc6979_appendix_a26_p384_sha384_kats() {
        use p384::ecdsa::signature::Signer as _;
        use rustls::pki_types::SignatureVerificationAlgorithm as _;

        // Official RFC 6979 Appendix A.2.6 NIST P-384 / SHA-384 test vectors
        // <https://www.rfc-editor.org/rfc/rfc6979#appendix-A.2.6>
        let x = from_hex_48(
            "6B9D3DAD2E1B8C1C05B19875B6659F4DE23C3B667BF297BA9AA47740787137D896D5724E4C70A825F872C9EA60D2EDF5",
        );
        let ux = from_hex_48(
            "EC3A4E415B4E19A4568618029F427FA5DA9A8BC4AE92E02E06AAE5286B300C64DEF8F0EA9055866064A254515480BC13",
        );
        let uy = from_hex_48(
            "8015D9B72D7D57244EA8EF9AC0C621896708A59367F9DFB9F54CA84B3F1C9DB1288B231C3AE0D4FE7344FD2533264720",
        );

        let mut pk_uncomp = [0u8; 97];
        pk_uncomp[0] = 0x04;
        pk_uncomp[1..49].copy_from_slice(&ux);
        pk_uncomp[49..97].copy_from_slice(&uy);
        // Uy ends in 0x20 (even) -> compressed tag 0x02
        let pk_comp = compress_sec1_uncompressed(&pk_uncomp);
        assert_eq!(pk_comp[0], 0x02);

        // Cross-check public key coordinates against RustCrypto `p384`
        let sk = SigningKey::from_slice(&x).expect("valid RFC 6979 A.2.6 P-384 private key");
        let ref_pk = sk.verifying_key().to_encoded_point(false);
        assert_eq!(ref_pk.as_bytes(), &pk_uncomp[..], "RFC 6979 A.2.6 (Ux, Uy) mismatch");

        let vectors: [(&[u8], &str, &str); 2] = [
            (
                b"sample",
                "94EDBB92A5ECB8AAD4736E56C691916B3F88140666CE9FA73D64C4EA95AD133C81A648152E44ACF96E36DD1E80FABE46",
                "99EF4AEB15F178CEA1FE40DB2603138F130E740A19624526203B6351D0A3A94FA329C145786E679E7B82C71A38628AC8",
            ),
            (
                b"test",
                "8203B63D3C853E8D77227FB377BCF7B7B772E97892A80F36AB775D509D7A5FEB0542A7F0812998DA8F1DD3CA3CF023DB",
                "DDD0760448D42D8A43AF45AF836FCE4DE8BE06B485E9B61B827C2F13173923E06A739F040649A667BF3B828246BAA5A5",
            ),
        ];

        for (msg, r_hex, s_hex) in vectors {
            let r_want = from_hex_48(r_hex);
            let s_want = from_hex_48(s_hex);

            // Cross-check deterministic RFC 6979 signature from RustCrypto `p384` + `sha2::Sha384`
            let ref_sig: Signature = sk.sign(msg);
            let ref_raw = ref_sig.to_bytes();
            assert_eq!(&ref_raw[..48], &r_want[..], "RFC 6979 A.2.6 r mismatch");
            assert_eq!(&ref_raw[48..96], &s_want[..], "RFC 6979 A.2.6 s mismatch");

            let der_high_s = encode_der_sig(&r_want, &s_want);
            assert_eq!(der_high_s, ref_sig.to_der().as_bytes());
            // Both RFC 6979 A.2.6 vectors have r[0] >= 0x80 and s[0] >= 0x80 (high-S, 49 B INTEGERs)
            assert_eq!(der_high_s.len(), 104, "expected 30 66 + two 49-byte DER integers");

            let digest: [u8; 48] = sha2::Sha384::digest(msg).into();

            // Verify via both prehash API and full rolled SHA-384 + P-384 provider
            verify_p384_prehash_der(&pk_uncomp, &digest, &der_high_s)
                .expect("RFC 6979 A.2.6 uncompressed + high-S prehash MUST verify");
            verify_p384_prehash_der(&pk_comp, &digest, &der_high_s)
                .expect("RFC 6979 A.2.6 compressed + high-S prehash MUST verify");
            crate::tls_provider::ECDSA_P384_SHA384
                .verify_signature(&pk_uncomp, msg, &der_high_s)
                .expect("RFC 6979 A.2.6 full SHA-384 + P-384 uncompressed MUST verify");
            crate::tls_provider::ECDSA_P384_SHA384
                .verify_signature(&pk_comp, msg, &der_high_s)
                .expect("RFC 6979 A.2.6 full SHA-384 + P-384 compressed MUST verify");

            // Also verify low-S equivalent (`n - s`)
            let s_low_bytes = fe_to_be_bytes(&sub_raw(&N, &fe_from_be_bytes(&s_want)).0);
            assert!(s_low_bytes[0] < 0x80, "n - s must be low-S");
            let der_low_s = encode_der_sig(&r_want, &s_low_bytes);
            crate::tls_provider::ECDSA_P384_SHA384
                .verify_signature(&pk_uncomp, msg, &der_low_s)
                .expect("RFC 6979 A.2.6 low-S equivalent MUST verify");

            // Wrong compressed parity tag (0x03 instead of 0x02) MUST reject
            let mut wrong_parity = pk_comp;
            wrong_parity[0] = 0x03;
            assert!(
                crate::tls_provider::ECDSA_P384_SHA384
                    .verify_signature(&wrong_parity, msg, &der_high_s)
                    .is_err(),
                "wrong compressed parity tag MUST reject"
            );

            // Modified message MUST reject
            let mut bad_msg = msg.to_vec();
            bad_msg.push(b'!');
            assert!(
                crate::tls_provider::ECDSA_P384_SHA384
                    .verify_signature(&pk_uncomp, &bad_msg, &der_high_s)
                    .is_err()
            );
        }
    }

    #[test]
    fn wycheproof_official_p384_sha384_vectors() {
        use rustls::pki_types::SignatureVerificationAlgorithm as _;

        // Verbatim Project Wycheproof `ecdsa_secp384r1_sha384_test.json` (v0.9rc5) vectors
        // covering ValidSignature, high-S, 49 B signed INTEGERs, SmallRandS, ArithmeticError
        // (x(kG) >= n, r=n-1/s=n-2, r=p-1), ModularInverse, EdgeCaseShamirMultiplication,
        // SpecialCaseHash, PointDuplication, MissingZero, BerEncodedSignature, RangeCheck,
        // IntegerOverflow, InvalidSignature, and InvalidTypesInSignature.
        struct WycheproofCase {
            tc_id: u32,
            valid: bool,
            pk_hex: &'static str,
            msg_hex: &'static str,
            sig_hex: &'static str,
        }

        const PK_G1: &str = "0429bdb76d5fa741bfd70233cb3a66cc7d44beb3b0663d92a8136650478bcefb61ef182e155a54345a5e8e5e88f064e5bc9a525ab7f764dad3dae1468c2b419f3b62b9ba917d5e8c4fb1ec47404a3fc76474b2713081be9db4c00e043ada9fc4a3";
        const PK_G2: &str = "042da57dda1089276a543f9ffdac0bff0d976cad71eb7280e7d9bfd9fee4bdb2f20f47ff888274389772d98cc5752138aa4b6d054d69dcf3e25ec49df870715e34883b1836197d76f8ad962e78f6571bbc7407b0d6091f9e4d88f014274406174f";

        let cases: &[WycheproofCase] = &[
            // Valid: tcId=1 (empty msg, 48 B low-S, odd-y pubkey -> 0x03)
            WycheproofCase {
                tc_id: 1,
                valid: true,
                pk_hex: PK_G1,
                msg_hex: "",
                sig_hex: "3064023032401249714e9091f05a5e109d5c1216fdc05e98614261aa0dbd9e9cd4415dee29238afbd3b103c1e40ee5c9144aee0f02304326756fb2c4fd726360dd6479b5849478c7a9d054a833a58c1631c33b63c3441336ddf2c7fe0ed129aae6d4ddfeb753",
            },
            // Valid: tcId=2 (both 49 B INTEGERs with 0x00 sign byte, high-S)
            WycheproofCase {
                tc_id: 2,
                valid: true,
                pk_hex: PK_G1,
                msg_hex: "4d7367",
                sig_hex: "3066023100d7143a836608b25599a7f28dec6635494c2992ad1e2bbeecb7ef601a9c01746e710ce0d9c48accb38a79ede5b9638f3402310080f9e165e8c61035bf8aa7b5533960e46dd0e211c904a064edb6de41f797c0eae4e327612ee3f816f4157272bb4fabc9",
            },
            // Valid: tcId=295 (EdgeCaseShamirMultiplication)
            WycheproofCase {
                tc_id: 295,
                valid: true,
                pk_hex: PK_G2,
                msg_hex: "3133323237",
                sig_hex: "3066023100ac042e13ab83394692019170707bc21dd3d7b8d233d11b651757085bdd5767eabbb85322984f14437335de0cdf565684023100bd770d3ee4beadbabe7ca46e8c4702783435228d46e2dd360e322fe61c86926fa49c8116ec940f72ac8c30d9beb3e12f",
            },
            // Valid: tcId=296 (SpecialCaseHash)
            WycheproofCase {
                tc_id: 296,
                valid: true,
                pk_hex: PK_G2,
                msg_hex: "31373530353531383135",
                sig_hex: "3066023100d3298a0193c4316b34e3833ff764a82cff4ef57b5dd79ed6237b51ff76ceab13bf92131f41030515b7e012d2ba857830023100bfc7518d2ad20ed5f58f3be79720f1866f7a23b3bd1bf913d3916819d008497a071046311d3c2fd05fc284c964a39617",
            },
            // Valid: tcId=382 (k*G has x >= n -> 24-byte short r, s = n - 3, even-y 0x02)
            WycheproofCase {
                tc_id: 382,
                valid: true,
                pk_hex: "044bf4e52f958427ebb5915fb8c9595551b4d3a3fdab67badd9d6c3093f425ba43630df71f42f0eb7ceaa94d9f6448a85dd30331588249fd2fdc0b309ec7ed8481bc16f27800c13d7db700fc82e1b1c8545aa0c0d3b56e3bfe789fc18a916887c2",
                msg_hex: "313233343030",
                sig_hex: "304d0218389cb27e0bc8d21fa7e5f24cb74f58851313e696333ad68b023100ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52970",
            },
            // Valid: tcId=384 (r = n - 1, s = n - 2, max valid scalars, even-y 0x02)
            WycheproofCase {
                tc_id: 384,
                valid: true,
                pk_hex: "043623bb296b88f626d0f92656bf016f115b721277ccb4930739bfbd81f9c1e734630e0685d32e154e0b4a5c62e43851f6768356b4a5764c128c7b1105e3d778a89d1e01da297ede1bc4312c2583e0bbddd21613583dd09ab895c63be479f94576",
                msg_hex: "313233343030",
                sig_hex: "3066023100ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52972023100ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52971",
            },
            // Valid: tcId=387 (SmallRandS: r = 2, s = 1, 1-byte canonical DER integers)
            WycheproofCase {
                tc_id: 387,
                valid: true,
                pk_hex: "04554f2fd0b700a9f4568752b673d9c0d29dc96c10fe67e38c6d6d339bfafe05f970da8c3d2164e82031307a44bd32251171312b61b59113ff0bd3b8a9a4934df262aa8096f840e9d8bffa5d7491ded87b38c496f9b9e4f0ba1089f8d3ffc88a9f",
                msg_hex: "313233343030",
                sig_hex: "3006020102020101",
            },
            // Valid: tcId=407 (ModularInverse edge case, even-y 0x02)
            WycheproofCase {
                tc_id: 407,
                valid: true,
                pk_hex: "045abbf618a084f67138c418a896d61af3af1826040835b73e7619846b495eba6f7eeaa2e9cc61c85f6100fedc25c16743b065a427bc503139529e4faa63dda553aed2696fd02c2b6ceb2d941d2c4363cf9ac7a6759d50e8b9d07fe286f17cef5c",
                msg_hex: "313233343030",
                sig_hex: "3064023055555555555555555555555555555555555555555555555542766f2b5167b9f51d5e0490c2e58d28f9a40878eeec63260230427f8227a67d9422557647d27945a90ae1d2ec2931f90113cd5b407099e3d8f5a889d62069e64c0e1c4efe29690b0992",
            },
            // Valid: tcId=453 (PointDuplication during verification)
            WycheproofCase {
                tc_id: 453,
                valid: true,
                pk_hex: "04e585a067d6dff37ae7f17f81583119b61291597345f107acffe237a08f4886d4fdf94fe63182e6143c99be25a7b7d86b572c1e06dd2c7b94b873f0578fcb2b99d60e246e51245d0804edd44b32f0f000c8f8f88f1d4a65fea51dbbb4ab1e2823",
                msg_hex: "313233343030",
                sig_hex: "3065023100b37699e0d518a4d370dbdaaaea3788850fa03f8186d1f78fdfbae6540aa670b31c8ada0fff3e737bd69520560fe0ce60023064adb4d51a93f96bed4665de2d4e1169cc95819ec6e9333edfd5c07ca134ceef7c95957b719ae349fc439eaa49fbbe34",
            },
            // Invalid: tcId=6 (MissingZero: s misses leading 0x00)
            WycheproofCase {
                tc_id: 6,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "3064023012b30abef6b5476fe6b612ae557c0425661e26b44b1bfe19daf2ca28e3113083ba8e4ae4cc45a0320abd3394f1c548d70230e7bf25603e2d07076ff30b7a2abec473da8b11c572b35fc631991d5de62ddca7525aaba89325dfd04fecc47bff426f82",
            },
            // Invalid: tcId=8 (BerEncodedSignature: 0x81 0x65 long-form SEQUENCE length)
            WycheproofCase {
                tc_id: 8,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "308165023012b30abef6b5476fe6b612ae557c0425661e26b44b1bfe19daf2ca28e3113083ba8e4ae4cc45a0320abd3394f1c548d7023100e7bf25603e2d07076ff30b7a2abec473da8b11c572b35fc631991d5de62ddca7525aaba89325dfd04fecc47bff426f82",
            },
            // Invalid: tcId=9 (BerEncodedSignature: 0x82 0x00 0x65 long-form length with leading 0)
            WycheproofCase {
                tc_id: 9,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "30820065023012b30abef6b5476fe6b612ae557c0425661e26b44b1bfe19daf2ca28e3113083ba8e4ae4cc45a0320abd3394f1c548d7023100e7bf25603e2d07076ff30b7a2abec473da8b11c572b35fc631991d5de62ddca7525aaba89325dfd04fecc47bff426f82",
            },
            // Invalid: tcId=152 (RangeCheck: r replaced by r + n)
            WycheproofCase {
                tc_id: 152,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "306602310112b30abef6b5476fe6b612ae557c0425661e26b44b1bfe19a25617aad7485e6312a8589714f647acf7a94cffbe8a724a023100e7bf25603e2d07076ff30b7a2abec473da8b11c572b35fc631991d5de62ddca7525aaba89325dfd04fecc47bff426f82",
            },
            // Invalid: tcId=153 (RangeCheck: r replaced by r - n, negative)
            WycheproofCase {
                tc_id: 153,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "30660231ff12b30abef6b5476fe6b612ae557c0425661e26b44b1bfe1a138f7ca6eeda02a462743d328394f8b71dd11a2a25001f64023100e7bf25603e2d07076ff30b7a2abec473da8b11c572b35fc631991d5de62ddca7525aaba89325dfd04fecc47bff426f82",
            },
            // Invalid: tcId=158 (IntegerOverflow: r + 2^384)
            WycheproofCase {
                tc_id: 158,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "306602310112b30abef6b5476fe6b612ae557c0425661e26b44b1bfe19daf2ca28e3113083ba8e4ae4cc45a0320abd3394f1c548d7023100e7bf25603e2d07076ff30b7a2abec473da8b11c572b35fc631991d5de62ddca7525aaba89325dfd04fecc47bff426f82",
            },
            // Invalid: tcId=168 (InvalidSignature: r = 0, s = 0, CVE-2022-21449 psychic signature)
            WycheproofCase {
                tc_id: 168,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "3006020100020100",
            },
            // Invalid: tcId=169 (InvalidSignature: r = 0, s = 1)
            WycheproofCase {
                tc_id: 169,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "3006020100020101",
            },
            // Invalid: tcId=232 (InvalidTypesInSignature: REAL 0x09 instead of INTEGER 0x02)
            WycheproofCase {
                tc_id: 232,
                valid: false,
                pk_hex: PK_G2,
                msg_hex: "313233343030",
                sig_hex: "3008020100090380fe01",
            },
            // Invalid: tcId=383 (ArithmeticError: r = p - 1 > n)
            WycheproofCase {
                tc_id: 383,
                valid: false,
                pk_hex: "044bf4e52f958427ebb5915fb8c9595551b4d3a3fdab67badd9d6c3093f425ba43630df71f42f0eb7ceaa94d9f6448a85dd30331588249fd2fdc0b309ec7ed8481bc16f27800c13d7db700fc82e1b1c8545aa0c0d3b56e3bfe789fc18a916887c2",
                msg_hex: "313233343030",
                sig_hex: "3066023100fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffe023100ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52970",
            },
            // Invalid: tcId=393 (ArithmeticError: r > n)
            WycheproofCase {
                tc_id: 393,
                valid: false,
                pk_hex: "041301dee63fca91b6de8835480c3d86297b1e6a0a7339fc5011a50c33f350e9938743df496aeaa1e3170ba1e2f0c449187b6812948761816232e414e23b0f9904d171da5cc0492a341e2b4f9477da0a311cdac7c7d01037ed7dddb3376892fd44",
                msg_hex: "313233343030",
                sig_hex: "3036023100ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52976020104",
            },
            // Invalid: tcId=422 (PointDuplication: u1*G + u2*Q = infinity during verify)
            WycheproofCase {
                tc_id: 422,
                valid: false,
                pk_hex: "04f896353cc3a8afdd543ec3aef062ca97bc32ed1724ea38b940b8c0ea0e23b34187afbe70daf8dbaa5b511557e5d2bddac4bd265da67ceeafca636f6f4c0472f22a9d02e2289184f73bbb700ae8fc921eff4920f290bfcb49fbb232cc13a21028",
                msg_hex: "313233343030",
                sig_hex: "306402307fffffffffffffffffffffffffffffffffffffffffffffffe3b1a6c0fa1b96efac0d06d9245853bd76760cb5666294b9023055555555555555555555555555555555555555555555555542766f2b5167b9f51d5e0490c2e58d28f9a40878eeec6326",
            },
            // Invalid: tcId=454 (PointDuplication: duplication bug with negated y)
            WycheproofCase {
                tc_id: 454,
                valid: false,
                pk_hex: "04e585a067d6dff37ae7f17f81583119b61291597345f107acffe237a08f4886d4fdf94fe63182e6143c99be25a7b7d86ba8d3e1f922d3846b478c0fa87034d46629f1db91aedba2f7fb122bb4cd0f0ffe3707076fe2b59a015ae2444c54e1d7dc",
                msg_hex: "313233343030",
                sig_hex: "3065023100b37699e0d518a4d370dbdaaaea3788850fa03f8186d1f78fdfbae6540aa670b31c8ada0fff3e737bd69520560fe0ce60023064adb4d51a93f96bed4665de2d4e1169cc95819ec6e9333edfd5c07ca134ceef7c95957b719ae349fc439eaa49fbbe34",
            },
            // Invalid: tcId=470 (PointDuplication: public key shares x-coordinate with generator)
            WycheproofCase {
                tc_id: 470,
                valid: false,
                pk_hex: "04aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab73617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f",
                msg_hex: "313233343030",
                sig_hex: "3065023100f9b127f0d81ebcd17b7ba0ea131c660d340b05ce557c82160e0f793de07d38179023942871acb7002dfafdfffc8deace02302492492492492492492492492492492492492492492492491c7be680477598d6c3716fabc13dcec86afd2833d41c2a7e",
            },
        ];

        let mut saw_comp_02 = false;
        let mut saw_comp_03 = false;

        for tc in cases {
            let pk = from_hex(tc.pk_hex);
            let msg = from_hex(tc.msg_hex);
            let sig = from_hex(tc.sig_hex);

            let res = crate::tls_provider::ECDSA_P384_SHA384.verify_signature(&pk, &msg, &sig);
            assert_eq!(
                res.is_ok(),
                tc.valid,
                "Wycheproof tcId={} expected valid={}, got {:?}",
                tc.tc_id,
                tc.valid,
                res
            );

            if tc.valid {
                let comp = compress_sec1_uncompressed(&pk);
                if comp[0] == 0x02 {
                    saw_comp_02 = true;
                } else {
                    saw_comp_03 = true;
                }
                crate::tls_provider::ECDSA_P384_SHA384
                    .verify_signature(&comp, &msg, &sig)
                    .unwrap_or_else(|_| {
                        panic!("Wycheproof tcId={} compressed pubkey MUST verify", tc.tc_id)
                    });
                let mut bad_parity = comp;
                bad_parity[0] ^= 0x01; // flip 0x02 <-> 0x03
                assert!(
                    crate::tls_provider::ECDSA_P384_SHA384
                        .verify_signature(&bad_parity, &msg, &sig)
                        .is_err(),
                    "Wycheproof tcId={} wrong compressed parity MUST reject",
                    tc.tc_id
                );
            }
        }
        assert!(saw_comp_02 && saw_comp_03, "expected both 0x02 and 0x03 compressed keys");
    }

    #[test]
    fn wycheproof_asn1_der_and_sec1_malleability_matrix() {
        // Pick two keys: one with even Y (0x02) and one with odd Y (0x03).
        let mut sk_even_opt = None;
        let mut sk_odd_opt = None;
        for b in 1u8..64 {
            let mut raw = [b; 48];
            raw[0] &= 0x7f;
            let sk = SigningKey::from_slice(&raw).unwrap();
            let comp = sk.verifying_key().to_encoded_point(true);
            match comp.as_bytes()[0] {
                0x02 if sk_even_opt.is_none() => sk_even_opt = Some(sk),
                0x03 if sk_odd_opt.is_none() => sk_odd_opt = Some(sk),
                _ => {}
            }
            if sk_even_opt.is_some() && sk_odd_opt.is_some() {
                break;
            }
        }
        let sk_even = sk_even_opt.expect("even-y P-384 key");
        let sk_odd = sk_odd_opt.expect("odd-y P-384 key");

        let digest: [u8; 48] = sha2::Sha384::digest(b"wycheproof-der-matrix").into();
        let sig_even: Signature = sk_even.sign_prehash(&digest).unwrap();
        let sig_odd: Signature = sk_odd.sign_prehash(&digest).unwrap();

        // Valid: compressed 0x02, compressed 0x03, uncompressed 0x04, low-S and high-S
        for (sk, sig, expected_tag) in [(&sk_even, &sig_even, 0x02u8), (&sk_odd, &sig_odd, 0x03u8)] {
            let pk_u = sk.verifying_key().to_encoded_point(false);
            let pk_c = sk.verifying_key().to_encoded_point(true);
            assert_eq!(pk_c.as_bytes()[0], expected_tag);

            let raw = sig.to_bytes();
            let r_bytes: [u8; 48] = raw[..48].try_into().unwrap();
            let s_bytes: [u8; 48] = raw[48..96].try_into().unwrap();
            let s_alt = fe_to_be_bytes(&sub_raw(&N, &fe_from_be_bytes(&s_bytes)).0);
            let der_a = encode_der_sig(&r_bytes, &s_bytes);
            let der_b = encode_der_sig(&r_bytes, &s_alt);

            for der in [&der_a, &der_b] {
                verify_p384_prehash_der(pk_u.as_bytes(), &digest, der).unwrap();
                verify_p384_prehash_der(pk_c.as_bytes(), &digest, der).unwrap();
            }

            // Invalid: wrong compressed parity tag (0x02 <-> 0x03)
            let mut wrong_parity = pk_c.as_bytes().to_vec();
            wrong_parity[0] ^= 0x01;
            assert!(verify_p384_prehash_der(&wrong_parity, &digest, &der_a).is_err());
        }

        // Valid DER parser boundary: MSB 0x80 with 0x00 sign byte (49 B INTEGER) AND short < 48 B INTEGER
        let mut r_msb = [0x11u8; 48];
        r_msb[0] = 0x80;
        let mut s_short = [0x00u8; 48];
        s_short[1] = 0x7f; // 47-byte canonical DER integer (leading 0x00 stripped)
        let der_mixed = encode_der_sig(&r_msb, &s_short);
        assert_eq!(der_mixed[3], 49); // r is 49 B (0x00 + 48 B)
        assert_eq!(der_mixed[4], 0x00);
        assert_eq!(der_mixed[4 + 49 + 1], 47); // s is 47 B
        assert_eq!(
            parse_der_sig(&der_mixed),
            Ok((fe_from_be_bytes(&r_msb), fe_from_be_bytes(&s_short)))
        );

        let pk_u = sk_even.verifying_key().to_encoded_point(false);
        let valid_der = sig_even.to_der().as_bytes().to_vec();

        // Invalid: empty input
        assert!(parse_der_sig(&[]).is_err());
        assert!(verify_p384_prehash_der(pk_u.as_bytes(), &digest, &[]).is_err());

        // Invalid: r = 0, s = 0, r = n, s = n, r = n + 1, s = n + 1
        let zero_bytes = [0u8; 48];
        let one_bytes = fe_to_be_bytes(&ONE);
        let n_bytes = fe_to_be_bytes(&N);
        let n_plus_1_bytes = fe_to_be_bytes(&add_raw(&N, &ONE).0);
        for (bad_r, bad_s) in [
            (zero_bytes, one_bytes),
            (one_bytes, zero_bytes),
            (zero_bytes, zero_bytes),
            (n_bytes, one_bytes),
            (one_bytes, n_bytes),
            (n_plus_1_bytes, one_bytes),
            (one_bytes, n_plus_1_bytes),
        ] {
            let der = encode_der_sig(&bad_r, &bad_s);
            assert!(parse_der_sig(&der).is_err());
            assert!(verify_p384_prehash_der(pk_u.as_bytes(), &digest, &der).is_err());
        }

        // Invalid: BER long-form length 0x81 0x64 (length < 128)
        let mut ber_short = Vec::new();
        ber_short.extend_from_slice(&[0x30, 0x81, 0x64]);
        let mut r_48 = [0x11u8; 48];
        r_48[0] = 0x11;
        let ri_48 = encode_der_int(&r_48);
        assert_eq!(ri_48.len(), 50);
        ber_short.extend_from_slice(&ri_48);
        ber_short.extend_from_slice(&ri_48);
        assert_eq!(ber_short.len(), 3 + 0x64);
        assert!(parse_der_sig(&ber_short).is_err());

        // Invalid: 0x81 0x80 (oversized P-384 SEQUENCE, Helium #117 INFO-01)
        let mut oversized_seq = vec![0x30, 0x81, 0x80];
        oversized_seq.extend_from_slice(&[0x02, 0x01, 0x01, 0x02, 0x01, 0x01]);
        oversized_seq.resize(3 + 0x80, 0x00);
        assert!(parse_der_sig(&oversized_seq).is_err());

        // Invalid: non-minimal leading 0x00 when next byte < 0x80 (both r and s, and double 0x00)
        assert!(parse_der_sig(&[0x30, 0x07, 0x02, 0x02, 0x00, 0x7f, 0x02, 0x01, 0x01]).is_err());
        assert!(parse_der_sig(&[0x30, 0x07, 0x02, 0x01, 0x01, 0x02, 0x02, 0x00, 0x7f]).is_err());
        assert!(
            parse_der_sig(&[0x30, 0x08, 0x02, 0x03, 0x00, 0x00, 0x80, 0x02, 0x01, 0x01]).is_err()
        );

        // Invalid: missing 0x00 when MSB 0x80 set (negative integer, both r and s)
        assert!(parse_der_sig(&[0x30, 0x06, 0x02, 0x01, 0x80, 0x02, 0x01, 0x01]).is_err());
        assert!(parse_der_sig(&[0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0xff]).is_err());

        // Invalid: trailing byte inside SEQUENCE and trailing byte outside SEQUENCE
        let mut trail_in = valid_der.clone();
        trail_in[1] += 1;
        trail_in.push(0x00);
        assert!(parse_der_sig(&trail_in).is_err());
        let mut trail_out = valid_der.clone();
        trail_out.push(0x00);
        assert!(parse_der_sig(&trail_out).is_err());

        // Invalid: truncated SEQUENCE (short body & mid-INTEGER truncation)
        assert!(parse_der_sig(&valid_der[..valid_der.len() - 1]).is_err());
        assert!(parse_der_sig(&[0x30, 0x06, 0x02, 0x02, 0x01]).is_err());
        assert!(parse_der_sig(&[0x30, 0x03, 0x02, 0x01, 0x01]).is_err());

        // Invalid: wrong tags (0x03 BIT STRING, 0x04 OCTET STRING instead of 0x02; wrong SEQUENCE tag)
        assert!(parse_der_sig(&[0x30, 0x06, 0x03, 0x01, 0x01, 0x02, 0x01, 0x01]).is_err());
        assert!(parse_der_sig(&[0x30, 0x06, 0x04, 0x01, 0x01, 0x02, 0x01, 0x01]).is_err());
        assert!(parse_der_sig(&[0x30, 0x06, 0x02, 0x01, 0x01, 0x03, 0x01, 0x01]).is_err());
        assert!(parse_der_sig(&[0x30, 0x06, 0x02, 0x01, 0x01, 0x04, 0x01, 0x01]).is_err());
        assert!(parse_der_sig(&[0x31, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01]).is_err());

        // Invalid: 3 INTEGERs inside SEQUENCE
        assert!(
            parse_der_sig(&[0x30, 0x09, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01])
                .is_err()
        );
    }
}
