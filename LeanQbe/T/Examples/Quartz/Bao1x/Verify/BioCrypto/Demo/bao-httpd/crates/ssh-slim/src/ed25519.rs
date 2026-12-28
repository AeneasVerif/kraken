//! Strict `#![no_std]`, `#![forbid(unsafe_code)]` RFC 8032 Ed25519 signature verifier
//! backed by locked `curve25519-dalek` (`4.1.3`, `default-features = false`) and OpenSSH
//! `ssh-ed25519` / `ssh-mldsa44-ed25519` public-key parsers.
//!
//! Security properties:
//! - Strict RFC 8032 / OpenSSH verification equation: `s * B - k * A == R` (rejects small-subgroup
//!   signature malleability and matches OpenSSH `ref10`).
//! - Rejects `s >= L` strictly (`Scalar::from_canonical_bytes`).
//! - Rejects non-canonical `y >= p` on both `A` and `R`, rejects `x == 0 && sign_bit == 1`, and
//!   rejects off-curve points.
//! - Rejects identity and all low-order torsion points on both `A` and `R` (`!pt.is_small_order()`).
//! - Built with `curve25519-dalek` `default-features = false` (no 30 KiB `precomputed-tables`).

use curve25519_dalek::edwards::{CompressedEdwardsY, EdwardsPoint};
use curve25519_dalek::scalar::Scalar;
use subtle::ConstantTimeEq;

/// Exact wire length of an OpenSSH 10.6 `ssh-mldsa44-ed25519` public key blob:
/// `string("ssh-mldsa44-ed25519") [4 + 19] || string(mldsa44_pk[1312] || ed25519_pk[32]) [4 + 1344] = 1_371`.
pub const MLDSA44_ED25519_BLOB_LEN: usize = 4 + 19 + 4 + ssh_mldsa44::MLDSA44_PK_LEN + 32;

/// An authorized SSH user public key.
///
/// Supports both classic RFC 8032 `ssh-ed25519` and OpenSSH 10.6 hybrid post-quantum
/// `ssh-mldsa44-ed25519`. The 1,312-byte ML-DSA-44 key is stored as `&'static [u8; 1312]`
/// so it remains in XIP RRAM `.rodata` and `size_of::<AuthorizedKey>()` stays ~40 bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AuthorizedKey {
    /// Raw 32-byte RFC 8032 Ed25519 public key (`ssh-ed25519`).
    Ed25519([u8; 32]),
    /// OpenSSH 10.6 hybrid post-quantum `ssh-mldsa44-ed25519` public key.
    Mldsa44Ed25519 {
        mldsa44_pk: &'static [u8; ssh_mldsa44::MLDSA44_PK_LEN],
        ed25519_pk: [u8; 32],
    },
}

impl AuthorizedKey {
    /// Parse an OpenSSH `authorized_keys` line (`"<alg> <base64> [comment]"` for `ssh-ed25519`).
    pub fn from_openssh_line(line: &str) -> Option<Self> {
        parse_openssh_ed25519_pubkey_line(line).map(Self::Ed25519)
    }

    /// Construct a hybrid `ssh-mldsa44-ed25519` key from a static `(mldsa44_pk, ed25519_pk)` pair
    /// (e.g. from `SSH_AUTHORIZED_MLDSA44_ED25519_KEYS` in XIP RRAM `.rodata`).
    #[inline]
    pub const fn from_static_mldsa44_ed25519(
        pair: &'static ([u8; ssh_mldsa44::MLDSA44_PK_LEN], [u8; 32]),
    ) -> Self {
        Self::Mldsa44Ed25519 {
            mldsa44_pk: &pair.0,
            ed25519_pk: pair.1,
        }
    }

    /// Constant-time match against a raw 32-byte Ed25519 public key.
    #[inline]
    pub fn ct_eq_ed25519(&self, pk: &[u8; 32]) -> subtle::Choice {
        match self {
            Self::Ed25519(k) => k.ct_eq(pk),
            Self::Mldsa44Ed25519 { .. } => subtle::Choice::from(0u8),
        }
    }

    /// Constant-time match against a hybrid `ssh-mldsa44-ed25519` public key pair.
    #[inline]
    pub fn ct_eq_mldsa44_ed25519(
        &self,
        mldsa44_pk: &[u8; ssh_mldsa44::MLDSA44_PK_LEN],
        ed25519_pk: &[u8; 32],
    ) -> subtle::Choice {
        match self {
            Self::Mldsa44Ed25519 {
                mldsa44_pk: mk,
                ed25519_pk: ek,
            } => mk.ct_eq(mldsa44_pk) & ek.ct_eq(ed25519_pk),
            Self::Ed25519(_) => subtle::Choice::from(0u8),
        }
    }
}

/// Returns `true` iff the 255-bit little-endian `y` coordinate in `bytes` (bit 255 masked off)
/// is strictly canonical (`y < p = 2^255 - 19`), and rejects the non-canonical `x == 0 && sign == 1`
/// encodings (`y == 1` or `y == p - 1` with sign bit set).
#[inline]
fn is_canonical_edwards_encoding(bytes: &[u8; 32]) -> bool {
    let sign_bit = bytes[31] >> 7;
    let y31 = bytes[31] & 0x7F;

    // p = 2^255 - 19 = [0xED, 0xFF, ..., 0xFF, 0x7F] (LE).
    // Reject y >= p (i.e. bytes[1..31] == 0xFF..FF, y31 == 0x7F, bytes[0] >= 0xED).
    let all_mid_ff = bytes[1..31].iter().all(|&b| b == 0xFF);
    if y31 == 0x7F && all_mid_ff && bytes[0] >= 0xED {
        return false;
    }

    // On Ed25519, x == 0 iff y^2 == 1 (mod p), i.e., y == 1 or y == p - 1.
    // RFC 8032 §5.1.3 rejects x == 0 with sign_bit == 1.
    if sign_bit == 1 {
        let is_y_one =
            bytes[0] == 1 && y31 == 0 && bytes[1..31].iter().all(|&b| b == 0);
        let is_y_neg_one = bytes[0] == 0xEC && y31 == 0x7F && all_mid_ff;
        if is_y_one || is_y_neg_one {
            return false;
        }
    }

    true
}

/// Strict RFC 8032 §5.1.3 point decompression.
///
/// Rejects non-canonical `y >= p`, `x == 0 && sign == 1`, and off-curve points.
#[inline(never)]
fn decompress_strict(bytes: &[u8; 32]) -> Option<EdwardsPoint> {
    if !is_canonical_edwards_encoding(bytes) {
        return None;
    }
    CompressedEdwardsY(*bytes).decompress()
}

/// Compute RFC 8032 challenge scalar `k = SHA-512(R || A || M) mod L` out-of-line so the
/// SHA-512 context does not share stack space with scalar multiplication.
#[inline(never)]
fn ed25519_hash_k(r_bytes: &[u8; 32], pubkey: &[u8; 32], msg_parts: &[&[u8]]) -> Scalar {
    let mut hasher = crate::sha512::Sha512::new();
    hasher.update(r_bytes);
    hasher.update(pubkey);
    for part in msg_parts {
        hasher.update(part);
    }
    let mut h = [0u8; 64];
    hasher.finalize_into(&mut h);
    Scalar::from_bytes_mod_order_wide(&h)
}

/// Verify an RFC 8032 Ed25519 signature over a sequence of message slices (zero allocation).
///
/// Enforces:
/// - Canonical `A` and `R` (`y < p`, valid curve point, `!(x == 0 && sign == 1)`)
/// - Non-low-order `A` and `R` (`!a_pt.is_small_order()`, `!r_pt.is_small_order()`)
/// - Canonical scalar `s < L` (rejects signature malleability)
/// - Strict equation `s * B - k * A == R` (matches RFC 8032 & OpenSSH `ref10`)
#[inline(never)]
pub fn verify_ed25519_slices(
    pubkey: &[u8; 32],
    msg_parts: &[&[u8]],
    sig: &[u8; 64],
) -> Result<(), ()> {
    let r_bytes: &[u8; 32] = sig[0..32].try_into().map_err(|_| ())?;
    let s_bytes: [u8; 32] = sig[32..64].try_into().map_err(|_| ())?;

    // 1. Strict s < L check (rejects malleable s >= L).
    let s = Option::<Scalar>::from(Scalar::from_canonical_bytes(s_bytes)).ok_or(())?;

    // 2. Decompress A strictly and reject identity / small-order public keys.
    let a_pt = decompress_strict(pubkey).ok_or(())?;
    if a_pt.is_small_order() {
        return Err(());
    }

    // 3. Decompress R strictly and reject small-order R.
    let r_pt = decompress_strict(r_bytes).ok_or(())?;
    if r_pt.is_small_order() {
        return Err(());
    }

    // 4. k = SHA-512(R || A || M) mod L.
    let k = ed25519_hash_k(r_bytes, pubkey, msg_parts);

    // 5. Strict RFC 8032 equation: s * B + k * (-A) == R.
    let check = EdwardsPoint::vartime_double_scalar_mul_basepoint(&k, &(-a_pt), &s);
    if check == r_pt { Ok(()) } else { Err(()) }
}

/// Verify an RFC 8032 Ed25519 signature over a contiguous message slice.
#[inline]
pub fn verify_ed25519(pubkey: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> Result<(), ()> {
    verify_ed25519_slices(pubkey, &[msg], sig)
}

/// Helper: decode a single standard RFC 4648 base64 character into its 6-bit value.
#[inline]
fn b64_val(c: u8) -> Option<u8> {
    match c {
        b'A'..=b'Z' => Some(c - b'A'),
        b'a'..=b'z' => Some(c - b'a' + 26),
        b'0'..=b'9' => Some(c - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

/// Decode a standard base64 string into `out`, returning bytes written.
#[inline(never)]
fn b64_decode_into(input: &[u8], out: &mut [u8]) -> Option<usize> {
    if input.is_empty() || (input.len() & 3) != 0 {
        return None;
    }
    let mut pos = 0usize;
    let chunks = input.len() / 4;
    for (ci, chunk) in input.chunks_exact(4).enumerate() {
        let is_last = ci + 1 == chunks;
        let a = b64_val(chunk[0])?;
        let b = b64_val(chunk[1])?;
        if chunk[2] == b'=' {
            if !is_last || chunk[3] != b'=' || (b & 0x0F) != 0 {
                return None;
            }
            if pos + 1 > out.len() {
                return None;
            }
            out[pos] = (a << 2) | (b >> 4);
            pos += 1;
        } else if chunk[3] == b'=' {
            if !is_last {
                return None;
            }
            let c = b64_val(chunk[2])?;
            if (c & 0x03) != 0 || pos + 2 > out.len() {
                return None;
            }
            out[pos] = (a << 2) | (b >> 4);
            out[pos + 1] = (b << 4) | (c >> 2);
            pos += 2;
        } else {
            let c = b64_val(chunk[2])?;
            let d = b64_val(chunk[3])?;
            if pos + 3 > out.len() {
                return None;
            }
            out[pos] = (a << 2) | (b >> 4);
            out[pos + 1] = (b << 4) | (c >> 2);
            out[pos + 2] = (c << 6) | d;
            pos += 3;
        }
    }
    Some(pos)
}

/// Parse an SSH wire `ssh-ed25519` public key blob (`string "ssh-ed25519" || string pk[32]`).
pub fn parse_openssh_ed25519_blob(blob: &[u8]) -> Option<[u8; 32]> {
    // 4 + 11 ("ssh-ed25519") + 4 + 32 = 51 bytes exact.
    if blob.len() != 51 {
        return None;
    }
    if blob[0..4] != 11u32.to_be_bytes() {
        return None;
    }
    if &blob[4..15] != b"ssh-ed25519" {
        return None;
    }
    if blob[15..19] != 32u32.to_be_bytes() {
        return None;
    }
    let mut pk = [0u8; 32];
    pk.copy_from_slice(&blob[19..51]);
    Some(pk)
}

/// Parse an OpenSSH `authorized_keys` / `.pub` line:
/// Format: `"<alg> <base64-wire-blob> [optional comment]"` where `<alg>` is `ssh-ed25519`.
pub fn parse_openssh_ed25519_pubkey_line(line: &str) -> Option<[u8; 32]> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') {
        return None;
    }
    let mut parts = trimmed.split_ascii_whitespace();
    let key_type = parts.next()?;
    if key_type != "ssh-ed25519" {
        return None;
    }
    let b64 = parts.next()?;
    let mut raw = [0u8; 64];
    let len = b64_decode_into(b64.as_bytes(), &mut raw)?;
    parse_openssh_ed25519_blob(&raw[..len])
}

/// Zero-copy parser for an OpenSSH 10.6 `ssh-mldsa44-ed25519` public key wire blob:
/// `string("ssh-mldsa44-ed25519") || string(mldsa44_pk[1312] || ed25519_pk[32])` (`1,371 B`).
pub fn parse_openssh_mldsa44_ed25519_blob(
    blob: &[u8],
) -> Option<(&[u8; ssh_mldsa44::MLDSA44_PK_LEN], &[u8; 32])> {
    if blob.len() != MLDSA44_ED25519_BLOB_LEN {
        return None;
    }
    if blob[0..4] != 19u32.to_be_bytes() {
        return None;
    }
    if &blob[4..23] != b"ssh-mldsa44-ed25519" {
        return None;
    }
    let combined_len = (ssh_mldsa44::MLDSA44_PK_LEN + 32) as u32;
    if blob[23..27] != combined_len.to_be_bytes() {
        return None;
    }
    let ml_end = 27 + ssh_mldsa44::MLDSA44_PK_LEN;
    let mldsa44_pk: &[u8; ssh_mldsa44::MLDSA44_PK_LEN] = blob[27..ml_end].try_into().ok()?;
    let ed25519_pk: &[u8; 32] = blob[ml_end..ml_end + 32].try_into().ok()?;
    Some((mldsa44_pk, ed25519_pk))
}

/// Parse an OpenSSH 10.6 `ssh-mldsa44-ed25519` `.pub` / `authorized_keys` line into
/// `(mldsa44_pk[1312], ed25519_pk[32])`.
#[inline(never)]
pub fn parse_openssh_mldsa44_ed25519_pubkey_line(
    line: &str,
) -> Option<([u8; ssh_mldsa44::MLDSA44_PK_LEN], [u8; 32])> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') {
        return None;
    }
    let mut parts = trimmed.split_ascii_whitespace();
    let key_type = parts.next()?;
    if key_type != "ssh-mldsa44-ed25519" {
        return None;
    }
    let b64 = parts.next()?;
    let mut raw = [0u8; MLDSA44_ED25519_BLOB_LEN + 3];
    let len = b64_decode_into(b64.as_bytes(), &mut raw)?;
    let (ml, ed) = parse_openssh_mldsa44_ed25519_blob(&raw[..len])?;
    Some((*ml, *ed))
}

#[cfg(test)]
mod tests {
    use super::*;
    use curve25519_dalek::constants::{ED25519_BASEPOINT_POINT, EIGHT_TORSION};
    use curve25519_dalek::traits::IsIdentity;

    const SCALAR_L: [u64; 4] = [
        0x5812631a5cf5d3ed,
        0x14def9dea2f79cd6,
        0x0000000000000000,
        0x1000000000000000,
    ];

    fn hex<const N: usize>(s: &str) -> [u8; N] {
        assert_eq!(s.len(), N * 2);
        let mut out = [0u8; N];
        for i in 0..N {
            out[i] = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).unwrap();
        }
        out
    }

    fn le_bytes_to_u64x4(b: &[u8; 32]) -> [u64; 4] {
        [
            u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
            u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
            u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]),
        ]
    }

    #[test]
    fn basepoint_decompress_and_order_l() {
        let b_bytes =
            hex::<32>("5866666666666666666666666666666666666666666666666666666666666666");
        let b = decompress_strict(&b_bytes).expect("basepoint must decompress");
        assert_eq!(b, ED25519_BASEPOINT_POINT);
        assert!(b.is_torsion_free());
        assert!(!b.is_small_order());
        assert!((Scalar::ZERO * b).is_identity());
    }

    #[test]
    fn rfc8032_vector_1_empty() {
        let pk = hex::<32>("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
        let sig = hex::<64>(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
             5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
        );
        assert_eq!(verify_ed25519(&pk, b"", &sig), Ok(()));
        // Flipping 1 bit in message or signature must fail
        assert_eq!(verify_ed25519(&pk, b"\x00", &sig), Err(()));
        let mut bad_sig = sig;
        bad_sig[63] ^= 1;
        assert_eq!(verify_ed25519(&pk, b"", &bad_sig), Err(()));
    }

    #[test]
    fn rfc8032_vector_2_one_byte() {
        let pk = hex::<32>("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c");
        let sig = hex::<64>(
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da\
             085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
        );
        assert_eq!(verify_ed25519(&pk, &[0x72], &sig), Ok(()));
    }

    #[test]
    fn rfc8032_vector_3_two_bytes() {
        let pk = hex::<32>("fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025");
        let sig = hex::<64>(
            "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac\
             18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
        );
        assert_eq!(verify_ed25519(&pk, &[0xaf, 0x82], &sig), Ok(()));
        // Slice equivalence
        assert_eq!(verify_ed25519_slices(&pk, &[&[0xaf], &[0x82]], &sig), Ok(()));
    }

    #[test]
    fn rfc8032_vector_4_1023_bytes() {
        // RFC 8032 §7.1 TEST SHA(abc) (64-byte message)
        let pk = hex::<32>("ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf");
        let msg = hex::<64>(
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
        );
        let sig = hex::<64>(
            "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b589\
             09351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704",
        );
        assert_eq!(verify_ed25519(&pk, &msg, &sig), Ok(()));
    }

    #[test]
    fn reject_malleable_s_ge_l() {
        let pk = hex::<32>("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
        let mut sig = hex::<64>(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
             5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
        );
        // Add L to s (malleable signature s' = s + L, still satisfies s'*B == R + k*A!)
        let s_words = le_bytes_to_u64x4(sig[32..64].try_into().unwrap());
        let mut s_plus_l = [0u64; 4];
        let mut carry = false;
        for i in 0..4 {
            let (a, c1) = s_words[i].overflowing_add(SCALAR_L[i]);
            let (b, c2) = a.overflowing_add(u64::from(carry));
            s_plus_l[i] = b;
            carry = c1 || c2;
        }
        assert!(!carry);
        for i in 0..4 {
            sig[32 + i * 8..32 + (i + 1) * 8].copy_from_slice(&s_plus_l[i].to_le_bytes());
        }
        assert_eq!(verify_ed25519(&pk, b"", &sig), Err(()));

        // Exact s == L must also be rejected
        for i in 0..4 {
            sig[32 + i * 8..32 + (i + 1) * 8].copy_from_slice(&SCALAR_L[i].to_le_bytes());
        }
        assert_eq!(verify_ed25519(&pk, b"", &sig), Err(()));
    }

    #[test]
    fn reject_non_canonical_y_and_bad_points() {
        // y = p = 2^255 - 19 (non-canonical!)
        let mut non_canon = [0xFFu8; 32];
        non_canon[0] = 0xED;
        non_canon[31] = 0x7F;
        assert!(decompress_strict(&non_canon).is_none());

        // y = p + 1
        non_canon[0] = 0xEE;
        assert!(decompress_strict(&non_canon).is_none());

        // x == 0 with sign bit == 1 (y = 1, sign = 1 -> invalid RFC 8032 encoding of identity)
        let mut bad_zero_x = [0u8; 32];
        bad_zero_x[0] = 1;
        bad_zero_x[31] = 0x80;
        assert!(decompress_strict(&bad_zero_x).is_none());

        // x == 0 with sign bit == 1 (y = p - 1, sign = 1 -> invalid RFC 8032 encoding of (0, -1))
        let mut bad_neg_one = [0xFFu8; 32];
        bad_neg_one[0] = 0xEC;
        bad_neg_one[31] = 0xFF;
        assert!(decompress_strict(&bad_neg_one).is_none());

        // Low-order points (order 1: identity y=1; order 2: y=-1=p-1; order 4: 0x00..00)
        let mut id_pk = [0u8; 32];
        id_pk[0] = 1;
        let zero_sig = [0u8; 64];
        assert_eq!(verify_ed25519(&id_pk, b"hi", &zero_sig), Err(()));

        // Order-2 point (0, -1): y = p - 1 = [0xEC, 0xFF, ..., 0x7F]
        let mut ord2_pk = [0xFFu8; 32];
        ord2_pk[0] = 0xEC;
        ord2_pk[31] = 0x7F;
        // Decompresses cleanly, yet MUST fail verify due to is_small_order()
        assert!(decompress_strict(&ord2_pk).is_some());
        let mut sig_id_r = [0u8; 64];
        sig_id_r[0] = 1; // R = identity, s = 0
        assert_eq!(verify_ed25519(&ord2_pk, b"hi", &sig_id_r), Err(()));

        // Order-4 torsion point (y = 0)
        let ord4_pk = [0u8; 32];
        assert!(decompress_strict(&ord4_pk).is_some());
        assert_eq!(verify_ed25519(&ord4_pk, b"hi", &sig_id_r), Err(()));
    }

    #[test]
    fn reject_small_order_and_mixed_order_points() {
        let valid_pk =
            hex::<32>("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
        let valid_sig = hex::<64>(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
             5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
        );

        // 1. Every one of the 8 torsion points must be rejected as public key A and as R.
        for t in &EIGHT_TORSION {
            let t_bytes = t.compress().to_bytes();
            assert_eq!(verify_ed25519(&t_bytes, b"", &valid_sig), Err(()));
            let mut bad_r_sig = valid_sig;
            bad_r_sig[..32].copy_from_slice(&t_bytes);
            assert_eq!(verify_ed25519(&valid_pk, b"", &bad_r_sig), Err(()));
        }

        // 2. Mixed-order / cofactor-malleated signature:
        //    Construct (R_malleated, s) such that `8 * (s*B - k*A) == 8 * R_malleated`
        //    (which a cofactored verifier would ACCEPT), yet `s*B - k*A != R_malleated`!
        let a_sk = Scalar::from(7u64);
        let a_pt = a_sk * ED25519_BASEPOINT_POINT;
        let a_bytes = a_pt.compress().to_bytes();
        let r_sk = Scalar::from(13u64);
        let r_real = r_sk * ED25519_BASEPOINT_POINT;
        let t2 = EIGHT_TORSION[4]; // order-2 torsion point (0, -1)
        let r_malleated = r_real + t2;
        assert!(!r_malleated.is_small_order());
        assert!(!r_malleated.is_torsion_free());
        let r_mal_bytes = r_malleated.compress().to_bytes();

        let msg = b"cofactor-malleability-check";
        let k = ed25519_hash_k(&r_mal_bytes, &a_bytes, &[msg]);
        let s = r_sk + k * a_sk;

        // Sanity: cofactored equation holds (`8 * (s*B - k*A) == 8 * R_malleated`),
        // but strict equation MUST fail!
        let lhs = EdwardsPoint::vartime_double_scalar_mul_basepoint(&k, &(-a_pt), &s);
        assert_eq!(lhs.mul_by_cofactor(), r_malleated.mul_by_cofactor());
        assert_ne!(lhs, r_malleated);

        let mut forged_sig = [0u8; 64];
        forged_sig[..32].copy_from_slice(&r_mal_bytes);
        forged_sig[32..64].copy_from_slice(&s.to_bytes());
        assert_eq!(verify_ed25519(&a_bytes, msg, &forged_sig), Err(()));

        // 3. Mixed-order public key `A_mixed = A + T2` with the valid signature for `A` must fail.
        let a_mixed_bytes = (decompress_strict(&valid_pk).unwrap() + t2)
            .compress()
            .to_bytes();
        assert_eq!(verify_ed25519(&a_mixed_bytes, b"", &valid_sig), Err(()));
    }

    #[test]
    fn parse_openssh_ed25519_line_valid_and_invalid() {
        // RFC 8032 vector 1 Ed25519 pubkey wire blob:
        // string("ssh-ed25519") || string(d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a)
        let line = concat!(
            "ssh-",
            "ed25519 AAAAC3NzaC1lZDI1NTE5AAAAINdamAGCsQq31Uv+08lkBzoO4XLz2qYjJa8CGmj3B1Ea test@bao\n"
        );
        let pk = parse_openssh_ed25519_pubkey_line(line).expect("valid line");
        assert_eq!(
            pk,
            hex::<32>("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
        );

        // Wrong key type, comment, empty, truncated base64
        assert!(parse_openssh_ed25519_pubkey_line("# comment").is_none());
        assert!(parse_openssh_ed25519_pubkey_line(concat!("ssh-", "rsa AAAA")).is_none());
        assert!(parse_openssh_ed25519_pubkey_line(concat!("ssh-", "ed25519 AAAA")).is_none());
        assert!(parse_openssh_ed25519_pubkey_line("").is_none());
    }
}
