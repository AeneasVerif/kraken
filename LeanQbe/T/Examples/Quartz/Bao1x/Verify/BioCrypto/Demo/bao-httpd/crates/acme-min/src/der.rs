use alloc::string::String;
use alloc::vec::Vec;

use crate::base64url::decode_std_pem;

// Standard ASN.1 OIDs (encoded value bytes, without 0x06 tag and length)
pub const OID_COMMON_NAME: &[u8] = &[0x55, 0x04, 0x03]; // 2.5.4.3
pub const OID_SUBJECT_ALT_NAME: &[u8] = &[0x55, 0x1d, 0x11]; // 2.5.29.17
pub const OID_EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]; // 1.2.840.10045.2.1
pub const OID_PRIME256V1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]; // 1.2.840.10045.3.1.7
pub const OID_ECDSA_WITH_SHA256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]; // 1.2.840.10045.4.3.2
pub const OID_PKCS9_EXTENSION_REQUEST: &[u8] =
    &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x0e]; // 1.2.840.113549.1.9.14
pub const OID_ACME_VALIDATION_V1: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x01, 0x1f]; // 1.3.6.1.5.5.7.1.31

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DerError {
    InvalidPublicKey,
    InvalidDomain,
    EmptyDomains,
    Truncated,
    UnexpectedTag,
    InvalidLength,
    InvalidTime,
    InvalidPem,
}

/// Maximum representable X.509 GeneralizedTime Unix timestamp (`9999-12-31T23:59:59Z`,
/// matching BoringSSL `MAX_POSIX_TIME`).
pub const MAX_X509_UNIX_SECS: u64 = 253_402_300_799;

/// P-256 field prime `p = 2^256 - 2^224 + 2^192 + 2^96 - 1` in little-endian 64-bit limbs.
const P256_P: [u64; 4] = [
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_ffff,
    0x0000_0000_0000_0000,
    0xffff_ffff_0000_0001,
];

/// P-256 Weierstrass curve constant `b` (`y^2 = x^3 - 3x + b mod p`) in little-endian 64-bit limbs.
const P256_B: [u64; 4] = [
    0x3bce_3c3e_27d2_604b,
    0x651d_06b0_cc53_b0f6,
    0xb3eb_bd55_7698_86bc,
    0x5ac6_35d8_aa3a_93e7,
];

fn limbs_from_be32(bytes: &[u8]) -> [u64; 4] {
    core::array::from_fn(|i| {
        let off = (3 - i) * 8;
        u64::from_be_bytes(bytes[off..off + 8].try_into().unwrap())
    })
}

fn adc_limbs(a: [u64; 4], b: [u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut carry = false;
    for i in 0..4 {
        let (s1, c1) = a[i].overflowing_add(b[i]);
        let (s2, c2) = s1.overflowing_add(u64::from(carry));
        out[i] = s2;
        carry = c1 || c2;
    }
    (out, carry)
}

fn sbb_limbs(a: [u64; 4], b: [u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut borrow = false;
    for i in 0..4 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
        out[i] = d2;
        borrow = b1 || b2;
    }
    (out, borrow)
}

fn limbs_gte(a: [u64; 4], b: [u64; 4]) -> bool {
    for i in (0..4).rev() {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

fn fp_add(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let (sum, carry) = adc_limbs(a, b);
    if carry || limbs_gte(sum, P256_P) {
        sbb_limbs(sum, P256_P).0
    } else {
        sum
    }
}

fn fp_sub(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let (diff, borrow) = sbb_limbs(a, b);
    if borrow {
        adc_limbs(diff, P256_P).0
    } else {
        diff
    }
}

fn fp_mul(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let mut acc = [0u64; 4];
    for limb_idx in (0..4).rev() {
        let limb = b[limb_idx];
        for bit in (0..64).rev() {
            acc = fp_add(acc, acc);
            if ((limb >> bit) & 1) != 0 {
                acc = fp_add(acc, a);
            }
        }
    }
    acc
}

/// Validate an uncompressed SEC1 P-256 public key (`0x04 || X || Y`):
/// checks prefix `0x04`, non-zero coordinates, `X < p`, `Y < p`, and the exact NIST P-256
/// curve equation `Y^2 ≡ X^3 - 3X + b (mod p)` (`XAUD-02-08`, matching BoringSSL
/// `ec_GFp_simple_is_on_curve`).
pub fn validate_p256_pubkey_sec1(pubkey_sec1: &[u8; 65]) -> Result<(), DerError> {
    if pubkey_sec1[0] != 0x04 {
        return Err(DerError::InvalidPublicKey);
    }
    let x = limbs_from_be32(&pubkey_sec1[1..33]);
    let y = limbs_from_be32(&pubkey_sec1[33..65]);
    if (x == [0; 4] && y == [0; 4]) || limbs_gte(x, P256_P) || limbs_gte(y, P256_P) {
        return Err(DerError::InvalidPublicKey);
    }
    // Verify Y^2 ≡ X^3 - 3*X + b (mod p). Since P-256 has prime order (cofactor = 1),
    // any non-infinity affine point satisfying the curve equation is a valid public key.
    let y2 = fp_mul(y, y);
    let x2 = fp_mul(x, x);
    let x3 = fp_mul(x2, x);
    let three_x = fp_add(fp_add(x, x), x);
    let rhs = fp_add(fp_sub(x3, three_x), P256_B);
    if y2 != rhs {
        return Err(DerError::InvalidPublicKey);
    }
    Ok(())
}

fn validate_dns_label(label: &str) -> bool {
    let bytes = label.as_bytes();
    if bytes.is_empty() || bytes.len() > 63 {
        return false;
    }
    if bytes[0] == b'-' || bytes[bytes.len() - 1] == b'-' {
        return false;
    }
    bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'-')
}

/// Validate a DNS name for inclusion in a CSR SAN extension (RFC 1035 / RFC 1123).
///
/// Permits an optional leftmost wildcard label (`"*.example.com"`) only when followed by
/// at least two valid non-wildcard labels; rejects empty/trailing dots, labels `> 63` bytes,
/// leading/trailing hyphens, and non-leftmost wildcards.
pub fn validate_dns_name(domain: &str) -> Result<(), DerError> {
    if domain.is_empty() || domain.len() > 253 {
        return Err(DerError::InvalidDomain);
    }
    let rest = if let Some(stripped) = domain.strip_prefix("*.") {
        if stripped.contains('*') || !stripped.contains('.') {
            return Err(DerError::InvalidDomain);
        }
        stripped
    } else {
        if domain.contains('*') {
            return Err(DerError::InvalidDomain);
        }
        domain
    };
    if rest.starts_with('.') || rest.ends_with('.') {
        return Err(DerError::InvalidDomain);
    }
    for label in rest.split('.') {
        if !validate_dns_label(label) {
            return Err(DerError::InvalidDomain);
        }
    }
    Ok(())
}

/// Validate a non-wildcard DNS name (e.g. for RFC 8737 `TLS-ALPN-01`, which forbids wildcards).
pub fn validate_non_wildcard_dns_name(domain: &str) -> Result<(), DerError> {
    if domain.contains('*') {
        return Err(DerError::InvalidDomain);
    }
    validate_dns_name(domain)
}

/// Minimal ASN.1 DER writer backed by a `Vec<u8>`.
pub struct DerWriter {
    buf: Vec<u8>,
}

impl DerWriter {
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
        }
    }

    pub fn into_vec(self) -> Vec<u8> {
        self.buf
    }

    pub fn write_raw(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    pub fn write_tlv(&mut self, tag: u8, content: &[u8]) {
        self.buf.push(tag);
        write_der_len(&mut self.buf, content.len());
        self.buf.extend_from_slice(content);
    }

    pub fn write_constructed<F: FnOnce(&mut DerWriter)>(&mut self, tag: u8, f: F) {
        let mut inner = DerWriter::with_capacity(64);
        f(&mut inner);
        self.write_tlv(tag, &inner.buf);
    }

    pub fn write_sequence<F: FnOnce(&mut DerWriter)>(&mut self, f: F) {
        self.write_constructed(0x30, f);
    }

    pub fn write_set<F: FnOnce(&mut DerWriter)>(&mut self, f: F) {
        self.write_constructed(0x31, f);
    }

    /// Context-specific constructed tag `[tag_num]` (`tag_num < 31`).
    pub fn write_context_constructed<F: FnOnce(&mut DerWriter)>(&mut self, tag_num: u8, f: F) {
        assert!(tag_num < 31, "DER short context tag must be < 31");
        self.write_constructed(0xa0 | tag_num, f);
    }

    /// Context-specific primitive tag `[tag_num]` (`tag_num < 31`).
    pub fn write_context_primitive(&mut self, tag_num: u8, content: &[u8]) {
        assert!(tag_num < 31, "DER short context tag must be < 31");
        self.write_tlv(0x80 | tag_num, content);
    }

    pub fn write_bool(&mut self, v: bool) {
        self.write_tlv(0x01, &[if v { 0xff } else { 0x00 }]);
    }

    pub fn write_integer_u64(&mut self, val: u64) {
        let be = val.to_be_bytes();
        self.write_positive_integer_be(&be);
    }

    /// Encode an unsigned big-endian integer in minimal positive DER form.
    pub fn write_positive_integer_be(&mut self, be: &[u8]) {
        if be.is_empty() {
            self.write_tlv(0x02, &[0x00]);
            return;
        }
        let mut start = 0;
        while start + 1 < be.len() && be[start] == 0 {
            start += 1;
        }
        let slice = &be[start..];
        let need_pad = (slice[0] & 0x80) != 0;
        self.buf.push(0x02);
        write_der_len(&mut self.buf, slice.len() + usize::from(need_pad));
        if need_pad {
            self.buf.push(0x00);
        }
        self.buf.extend_from_slice(slice);
    }

    pub fn write_bit_string(&mut self, bytes: &[u8]) {
        self.buf.push(0x03);
        write_der_len(&mut self.buf, bytes.len() + 1);
        self.buf.push(0x00); // 0 unused bits
        self.buf.extend_from_slice(bytes);
    }

    pub fn write_octet_string(&mut self, bytes: &[u8]) {
        self.write_tlv(0x04, bytes);
    }

    pub fn write_oid(&mut self, oid_body: &[u8]) {
        self.write_tlv(0x06, oid_body);
    }

    pub fn write_utf8_string(&mut self, s: &str) {
        self.write_tlv(0x0c, s.as_bytes());
    }

    /// Write AlgorithmIdentifier for `ecdsa-with-SHA256` (RFC 5758: no parameters!).
    pub fn write_ecdsa_sha256_alg_id(&mut self) {
        self.write_sequence(|w| {
            w.write_oid(OID_ECDSA_WITH_SHA256);
        });
    }

    /// Write an RFC 5280 `Extension ::= SEQUENCE { extnID OID, [critical BOOLEAN], extnValue OCTET STRING }`.
    pub fn write_x509_extension<F: FnOnce(&mut DerWriter)>(
        &mut self,
        oid: &[u8],
        critical: bool,
        f: F,
    ) {
        self.write_sequence(|ext| {
            ext.write_oid(oid);
            if critical {
                ext.write_bool(true);
            }
            ext.write_constructed(0x04, f);
        });
    }

    /// Write SubjectPublicKeyInfo for an already-validated uncompressed SEC1 P-256 public key.
    pub(crate) fn write_p256_spki_validated(&mut self, pubkey_sec1: &[u8; 65]) {
        self.write_sequence(|w| {
            w.write_sequence(|alg| {
                alg.write_oid(OID_EC_PUBLIC_KEY);
                alg.write_oid(OID_PRIME256V1);
            });
            w.write_bit_string(pubkey_sec1);
        });
    }

    /// Write SubjectPublicKeyInfo for uncompressed SEC1 P-256 public key (`0x04 || X || Y`).
    pub fn write_p256_spki(&mut self, pubkey_sec1: &[u8; 65]) -> Result<(), DerError> {
        validate_p256_pubkey_sec1(pubkey_sec1)?;
        self.write_p256_spki_validated(pubkey_sec1);
        Ok(())
    }

    /// Write BIT STRING wrapping DER-encoded ECDSA `(r, s)` from fixed 64-byte raw signature.
    pub fn write_ecdsa_signature_bit_string(&mut self, sig_raw64: &[u8; 64]) {
        let mut der_sig = [0u8; 72];
        let der_len = bao_traits::ecdsa_raw64_to_der(sig_raw64, &mut der_sig);
        self.write_bit_string(&der_sig[..der_len]);
    }
}

/// Assemble a DER-encoded ECDSA-SHA256 signed object (PKCS#10 CSR or X.509 certificate)
/// from its TBS bytes and a fixed 64-byte big-endian `(r || s)` signature.
pub(crate) fn assemble_signed_der(tbs: &[u8], sig_raw64: &[u8; 64]) -> Vec<u8> {
    let mut out = DerWriter::with_capacity(tbs.len() + 96);
    out.write_sequence(|w| {
        w.write_raw(tbs);
        w.write_ecdsa_sha256_alg_id();
        w.write_ecdsa_signature_bit_string(sig_raw64);
    });
    out.into_vec()
}

impl DerWriter {

    /// Write RFC 5280 Time (`UTCTime` for years 1950..=2049, `GeneralizedTime` for >= 2050).
    pub fn write_x509_time(&mut self, unix_secs: u64) {
        let (year, month, day, hour, min, sec) = civil_from_unix(unix_secs);
        let bytes = [
            b'0' + ((year / 1000) % 10) as u8,
            b'0' + ((year / 100) % 10) as u8,
            b'0' + ((year / 10) % 10) as u8,
            b'0' + (year % 10) as u8,
            b'0' + (month / 10),
            b'0' + (month % 10),
            b'0' + (day / 10),
            b'0' + (day % 10),
            b'0' + (hour / 10),
            b'0' + (hour % 10),
            b'0' + (min / 10),
            b'0' + (min % 10),
            b'0' + (sec / 10),
            b'0' + (sec % 10),
            b'Z',
        ];
        if (1950..=2049).contains(&year) {
            self.write_tlv(0x17, &bytes[2..]);
        } else {
            self.write_tlv(0x18, &bytes);
        }
    }
}

fn write_der_len(buf: &mut Vec<u8>, len: usize) {
    if len < 0x80 {
        buf.push(len as u8);
        return;
    }
    let be = (len as u64).to_be_bytes();
    let low4 = &be[4..];
    let start = low4.iter().position(|&b| b != 0).unwrap_or(3);
    buf.push(0x80 | (4 - start) as u8);
    buf.extend_from_slice(&low4[start..]);
}

// --- Minimal DER reader for X.509 Validity extraction ---

struct DerReader<'a> {
    data: &'a [u8],
}

impl<'a> DerReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data }
    }

    fn peek_tag(&self) -> Option<u8> {
        self.data.first().copied()
    }

    fn read_tlv(&mut self) -> Result<(u8, &'a [u8]), DerError> {
        if self.data.len() < 2 {
            return Err(DerError::Truncated);
        }
        let tag = self.data[0];
        // Reject high-tag-number form (low 5 bits == 0x1f) and reserved [UNIVERSAL 0]
        // per ITU-T X.690 / BoringSSL `parse_asn1_tag`.
        if (tag & 0x1f) == 0x1f || (tag & !0x20) == 0 {
            return Err(DerError::UnexpectedTag);
        }
        let b1 = self.data[1];
        let (len, hdr_len) = if (b1 & 0x80) == 0 {
            (b1 as usize, 2)
        } else {
            let nbytes = (b1 & 0x7f) as usize;
            if nbytes == 0 || nbytes > 4 || self.data.len() < 2 + nbytes {
                return Err(DerError::InvalidLength);
            }
            let mut len = 0usize;
            for i in 0..nbytes {
                len = (len << 8) | (self.data[2 + i] as usize);
            }
            // ITU-T X.690 §10.1: DER lengths must be minimal (no long form for < 128,
            // no leading zero octets).
            if len < 0x80 || (len >> ((nbytes - 1) * 8)) == 0 {
                return Err(DerError::InvalidLength);
            }
            (len, 2 + nbytes)
        };
        let end = hdr_len.checked_add(len).ok_or(DerError::InvalidLength)?;
        if end > self.data.len() {
            return Err(DerError::Truncated);
        }
        let val = &self.data[hdr_len..end];
        self.data = &self.data[end..];
        Ok((tag, val))
    }

    fn expect_tlv(&mut self, expected_tag: u8) -> Result<&'a [u8], DerError> {
        let (tag, val) = self.read_tlv()?;
        if tag != expected_tag {
            return Err(DerError::UnexpectedTag);
        }
        Ok(val)
    }
}

/// Parse outer `Certificate` + `tbsCertificate` structure, enforcing zero trailing bytes
/// in outer `Certificate`, inner `tbsCertificate` (parsing optional `[1]`/`[2]`/`[3]` fields to
/// EOF, `MED-1`), and returning `(validity_seq, spki_seq, extensions_seq)`.
fn parse_x509_tbs_fields(cert_der: &[u8]) -> Result<(&[u8], &[u8], Option<&[u8]>), DerError> {
    let mut outer = DerReader::new(cert_der);
    let cert_seq = outer.expect_tlv(0x30)?;
    if !outer.data.is_empty() {
        return Err(DerError::InvalidLength);
    }
    let mut cert_r = DerReader::new(cert_seq);
    let tbs_seq = cert_r.expect_tlv(0x30)?;
    let _sig_alg = cert_r.expect_tlv(0x30)?;
    let _sig_val = cert_r.expect_tlv(0x03)?;
    if !cert_r.data.is_empty() {
        return Err(DerError::InvalidLength);
    }

    let mut tbs = DerReader::new(tbs_seq);
    // Optional [0] EXPLICIT version
    if tbs.peek_tag() == Some(0xa0) {
        let _ = tbs.read_tlv()?;
    }
    // serialNumber (INTEGER), signature (AlgId), issuer (Name)
    let _ = tbs.expect_tlv(0x02)?;
    let _ = tbs.expect_tlv(0x30)?;
    let _ = tbs.expect_tlv(0x30)?;
    // validity (SEQUENCE { notBefore Time, notAfter Time })
    let validity_seq = tbs.expect_tlv(0x30)?;
    // subject (Name SEQUENCE) + subjectPublicKeyInfo (SEQUENCE)
    let _ = tbs.expect_tlv(0x30)?;
    let spki_seq = tbs.expect_tlv(0x30)?;
    // Optional [1] IMPLICIT issuerUniqueID (BIT STRING)
    if tbs.peek_tag() == Some(0x81) {
        let _ = tbs.read_tlv()?;
    }
    // Optional [2] IMPLICIT subjectUniqueID (BIT STRING)
    if tbs.peek_tag() == Some(0x82) {
        let _ = tbs.read_tlv()?;
    }
    // Optional [3] EXPLICIT extensions (SEQUENCE OF Extension)
    let mut extensions_seq = None;
    if tbs.peek_tag() == Some(0xa3) {
        let ext_explicit = tbs.expect_tlv(0xa3)?;
        let mut ext_r = DerReader::new(ext_explicit);
        let seq = ext_r.expect_tlv(0x30)?;
        if !ext_r.data.is_empty() {
            return Err(DerError::InvalidLength);
        }
        extensions_seq = Some(seq);
    }
    if !tbs.data.is_empty() {
        return Err(DerError::InvalidLength);
    }
    Ok((validity_seq, spki_seq, extensions_seq))
}

/// Maximum number of SAN `dNSName` entries extracted from a single certificate (`MED-1`).
pub const MAX_SAN_DNS_NAMES: usize = 64;

/// Parse all `dNSName` (`[2] IMPLICIT IA5String`) entries from a DER-encoded X.509 certificate's
/// `SubjectAltName` (`2.5.29.17`) extension (`MED-1`).
pub fn parse_x509_san_dns_names(cert_der: &[u8]) -> Result<Vec<String>, DerError> {
    let (_, _, extensions_opt) = parse_x509_tbs_fields(cert_der)?;
    let mut names = Vec::new();
    let Some(extensions_seq) = extensions_opt else {
        return Ok(names);
    };
    let mut exts = DerReader::new(extensions_seq);
    let mut saw_san = false;
    while !exts.data.is_empty() {
        let ext_seq = exts.expect_tlv(0x30)?;
        let mut ext = DerReader::new(ext_seq);
        let oid = ext.expect_tlv(0x06)?;
        if ext.peek_tag() == Some(0x01) {
            let _ = ext.read_tlv()?;
        }
        let ext_val = ext.expect_tlv(0x04)?;
        if !ext.data.is_empty() {
            return Err(DerError::InvalidLength);
        }
        if oid == OID_SUBJECT_ALT_NAME {
            if saw_san {
                return Err(DerError::InvalidDomain);
            }
            saw_san = true;
            let mut gn_outer = DerReader::new(ext_val);
            let gn_seq = gn_outer.expect_tlv(0x30)?;
            if !gn_outer.data.is_empty() {
                return Err(DerError::InvalidLength);
            }
            let mut gn = DerReader::new(gn_seq);
            while !gn.data.is_empty() {
                let (tag, val) = gn.read_tlv()?;
                if tag == 0x82 {
                    if names.len() >= MAX_SAN_DNS_NAMES {
                        return Err(DerError::InvalidLength);
                    }
                    if val.is_empty() || val.iter().any(|&b| b <= b' ' || b >= 0x7f) {
                        return Err(DerError::InvalidDomain);
                    }
                    let s = core::str::from_utf8(val).map_err(|_| DerError::InvalidDomain)?;
                    validate_dns_name(s)?;
                    names.push(String::from(s));
                }
            }
        }
    }
    Ok(names)
}

/// Parse `(not_before_unix, not_after_unix)` from a DER-encoded X.509 certificate.
///
/// Enforces outer `Certificate` structure (`tbsCertificate`, `signatureAlgorithm`,
/// `signatureValue` with zero trailing bytes) and required TBS fields (`XAUD-02-08`, `MED-1`).
pub fn parse_x509_validity(cert_der: &[u8]) -> Result<(u64, u64), DerError> {
    let (validity_seq, _, _) = parse_x509_tbs_fields(cert_der)?;
    let mut val_r = DerReader::new(validity_seq);
    let (t1_tag, t1_val) = val_r.read_tlv()?;
    let (t2_tag, t2_val) = val_r.read_tlv()?;
    if !val_r.data.is_empty() {
        return Err(DerError::InvalidLength);
    }
    let not_before = parse_asn1_time(t1_tag, t1_val)?;
    let not_after = parse_asn1_time(t2_tag, t2_val)?;
    if not_before > not_after {
        return Err(DerError::InvalidTime);
    }
    Ok((not_before, not_after))
}

/// Parse the uncompressed SEC1 P-256 `SubjectPublicKeyInfo` (`0x04 || X || Y`) from a
/// DER-encoded X.509 certificate (`PRO-16` HIGH-1, matching BoringSSL `ssl_cert_parse_pubkey`).
pub fn parse_x509_spki_p256(cert_der: &[u8]) -> Result<[u8; 65], DerError> {
    let (_, spki_seq, _) = parse_x509_tbs_fields(cert_der)?;
    let mut spki = DerReader::new(spki_seq);
    let alg_seq = spki.expect_tlv(0x30)?;
    let bit_str = spki.expect_tlv(0x03)?;
    if !spki.data.is_empty() {
        return Err(DerError::InvalidPublicKey);
    }

    let mut alg = DerReader::new(alg_seq);
    let alg_oid = alg.expect_tlv(0x06)?;
    let curve_oid = alg.expect_tlv(0x06)?;
    if !alg.data.is_empty() || alg_oid != OID_EC_PUBLIC_KEY || curve_oid != OID_PRIME256V1 {
        return Err(DerError::InvalidPublicKey);
    }

    if bit_str.len() != 66 || bit_str[0] != 0x00 {
        return Err(DerError::InvalidPublicKey);
    }
    let mut pk = [0u8; 65];
    pk.copy_from_slice(&bit_str[1..66]);
    validate_p256_pubkey_sec1(&pk)?;
    Ok(pk)
}

fn parse_2digits(b: &[u8]) -> Result<u32, DerError> {
    if b.len() < 2 || !b[0].is_ascii_digit() || !b[1].is_ascii_digit() {
        return Err(DerError::InvalidTime);
    }
    Ok(((b[0] - b'0') as u32) * 10 + ((b[1] - b'0') as u32))
}

fn parse_asn1_time(tag: u8, bytes: &[u8]) -> Result<u64, DerError> {
    let (year, rest) = match tag {
        0x17 => {
            // UTCTime: YYMMDDHHMMSSZ (13 bytes)
            if bytes.len() != 13 || bytes[12] != b'Z' {
                return Err(DerError::InvalidTime);
            }
            let yy = parse_2digits(&bytes[0..2])?;
            let year = if yy >= 50 { 1900 + yy } else { 2000 + yy };
            (year as i32, &bytes[2..12])
        }
        0x18 => {
            // GeneralizedTime: YYYYMMDDHHMMSSZ (15 bytes); RFC 5280 §4.1.2.5.1 requires
            // GeneralizedTime strictly for years >= 2050 (`XAUD-02-08`).
            if bytes.len() != 15 || bytes[14] != b'Z' {
                return Err(DerError::InvalidTime);
            }
            let hi = parse_2digits(&bytes[0..2])?;
            let lo = parse_2digits(&bytes[2..4])?;
            let year = (hi * 100 + lo) as i32;
            if year < 2050 {
                return Err(DerError::InvalidTime);
            }
            (year, &bytes[4..14])
        }
        _ => return Err(DerError::UnexpectedTag),
    };
    let month = parse_2digits(&rest[0..2])? as u8;
    let day = parse_2digits(&rest[2..4])? as u8;
    let hour = parse_2digits(&rest[4..6])? as u8;
    let min = parse_2digits(&rest[6..8])? as u8;
    let sec = parse_2digits(&rest[8..10])? as u8;
    unix_from_civil(year, month, day, hour, min, sec).ok_or(DerError::InvalidTime)
}

/// Convert Unix seconds to `(year, month 1..=12, day 1..=31, hour, min, sec)`.
/// Uses Howard Hinnant's exact civil-from-days algorithm, clamped to `MAX_X509_UNIX_SECS`
/// (`9999-12-31T23:59:59Z`) so `year` never overflows `i32` or 4-digit X.509 GeneralizedTime.
pub fn civil_from_unix(unix_secs: u64) -> (i32, u8, u8, u8, u8, u8) {
    let unix_secs = unix_secs.min(MAX_X509_UNIX_SECS);
    let sec = (unix_secs % 60) as u8;
    let rem = unix_secs / 60;
    let min = (rem % 60) as u8;
    let rem = rem / 60;
    let hour = (rem % 24) as u8;
    let days = (rem / 24) as i64;

    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = (z - era * 146_097) as u64; // [0, 146096]
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365; // [0, 399]
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100); // [0, 365]
    let mp = (5 * doy + 2) / 153; // [0, 11]
    let d = doy - (153 * mp + 2) / 5 + 1; // [1, 31]
    let m = if mp < 10 { mp + 3 } else { mp - 9 }; // [1, 12]
    let year = (y + if m <= 2 { 1 } else { 0 }) as i32;
    (year, m as u8, d as u8, hour, min, sec)
}

/// Convert UTC calendar fields to Unix seconds (returns `None` for invalid dates or pre-1970).
pub fn unix_from_civil(
    year: i32,
    month: u8,
    day: u8,
    hour: u8,
    min: u8,
    sec: u8,
) -> Option<u64> {
    if !(1970..=9999).contains(&year)
        || !(1..=12).contains(&month)
        || !(1..=31).contains(&day)
        || hour > 23
        || min > 59
        || sec > 59
    {
        return None;
    }
    let is_leap = (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0);
    let max_day = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if is_leap {
                29
            } else {
                28
            }
        }
        _ => return None,
    };
    if day > max_day {
        return None;
    }
    let y = (year as i64) - if month <= 2 { 1 } else { 0 };
    let era = y.div_euclid(400);
    let yoe = (y - era * 400) as u64;
    let m = month as u64;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + (day as u64) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146_097 + (doe as i64) - 719_468;
    if days < 0 {
        return None;
    }
    let secs = (days as u64) * 86_400
        + (hour as u64) * 3600
        + (min as u64) * 60
        + (sec as u64);
    Some(secs)
}

/// Maximum number of certificates accepted in a single PEM chain (`PRO-15-06`).
pub const MAX_PEM_CERTS: usize = 16;

fn is_line_start(buf: &[u8], idx: usize) -> bool {
    idx == 0 || buf[idx - 1] == b'\n'
}

fn is_line_end(buf: &[u8], idx: usize) -> bool {
    if idx == buf.len() {
        return true;
    }
    if buf[idx] == b'\n' {
        return true;
    }
    buf[idx] == b'\r' && (idx + 1 == buf.len() || buf[idx + 1] == b'\n')
}

fn find_pem_line(haystack: &[u8], start: usize, marker: &[u8]) -> Option<usize> {
    let mut pos = start;
    while pos + marker.len() <= haystack.len() {
        let rel = find_subslice(&haystack[pos..], marker)?;
        let abs = pos + rel;
        if is_line_start(haystack, abs) && is_line_end(haystack, abs + marker.len()) {
            return Some(abs);
        }
        pos = abs + 1;
    }
    None
}

/// Extract all PEM `CERTIFICATE` blocks into a `Vec` of DER byte vectors.
/// Enforces line-oriented PEM boundaries, rejects malformed/unexpected `-----BEGIN ` markers,
/// and caps chain length at [`MAX_PEM_CERTS`].
pub fn parse_pem_cert_chain(pem: &[u8]) -> Result<Vec<Vec<u8>>, DerError> {
    parse_pem_cert_chain_bounded(pem, MAX_PEM_CERTS)
}

/// Extract PEM `CERTIFICATE` blocks with an explicit caller-supplied `max_items` cap (`MED-3`).
/// Rejects chains exceeding `max_items` BEFORE decoding/allocating excess certificates.
pub fn parse_pem_cert_chain_bounded(pem: &[u8], max_items: usize) -> Result<Vec<Vec<u8>>, DerError> {
    const BEGIN: &[u8] = b"-----BEGIN CERTIFICATE-----";
    const ANY_BEGIN: &[u8] = b"-----BEGIN ";
    const END: &[u8] = b"-----END CERTIFICATE-----";

    if max_items == 0 {
        return Err(DerError::InvalidPem);
    }
    let cap = max_items.min(MAX_PEM_CERTS);
    let mut certs = Vec::new();
    let mut pos = 0;
    while pos < pem.len() {
        let next_cert_begin = find_pem_line(pem, pos, BEGIN);
        // Reject any malformed or non-CERTIFICATE `-----BEGIN ` marker before the next valid block
        if let Some(rel_any) = find_subslice(&pem[pos..], ANY_BEGIN) {
            let abs_any = pos + rel_any;
            if next_cert_begin != Some(abs_any) {
                return Err(DerError::InvalidPem);
            }
        }
        let Some(begin_pos) = next_cert_begin else {
            break;
        };
        if certs.len() >= cap {
            return Err(DerError::InvalidPem);
        }
        let mut body_start = begin_pos + BEGIN.len();
        if pem.get(body_start) == Some(&b'\r') {
            body_start += 1;
        }
        if pem.get(body_start) == Some(&b'\n') {
            body_start += 1;
        }
        let Some(end_pos) = find_pem_line(pem, body_start, END) else {
            return Err(DerError::InvalidPem);
        };
        let body = &pem[body_start..end_pos];
        let der = decode_std_pem(body).map_err(|_| DerError::InvalidPem)?;
        if der.is_empty() {
            return Err(DerError::InvalidPem);
        }
        certs.push(der);
        pos = end_pos + END.len();
    }
    if certs.is_empty() {
        return Err(DerError::InvalidPem);
    }
    Ok(certs)
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || needle.len() > haystack.len() {
        return None;
    }
    haystack.windows(needle.len()).position(|w| w == needle)
}

#[cfg(test)]
mod tests {
    use super::*;
    use p256::ecdsa::SigningKey;

    #[test]
    fn civil_unix_roundtrip() {
        let samples = [
            (1970, 1, 1, 0, 0, 0, 0u64),
            (2024, 2, 29, 12, 34, 56, 1_709_210_096u64),
            (2026, 12, 26, 5, 51, 24, 1_798_264_284u64),
            (2050, 1, 1, 0, 0, 0, 2_524_608_000u64),
        ];
        for (y, m, d, hh, mm, ss, ts) in samples {
            assert_eq!(unix_from_civil(y, m, d, hh, mm, ss), Some(ts));
            assert_eq!(civil_from_unix(ts), (y, m, d, hh, mm, ss));
        }
    }

    #[test]
    fn xaud02_08_p256_on_curve_validation() {
        // Real P-256 public keys across multiple scalars MUST pass.
        for seed_byte in 1u8..=32 {
            let mut sk_bytes = [0u8; 32];
            sk_bytes[0] = seed_byte;
            sk_bytes[31] = seed_byte.wrapping_mul(7).wrapping_add(1);
            let sk = SigningKey::from_bytes(&sk_bytes.into()).unwrap();
            let ep = sk.verifying_key().to_encoded_point(false);
            let pk: [u8; 65] = ep.as_bytes().try_into().unwrap();
            assert_eq!(validate_p256_pubkey_sec1(&pk), Ok(()));

            // Flipping 1 bit in Y pushes the point off the curve and MUST fail!
            let mut bad_pk = pk;
            bad_pk[64] ^= 0x01;
            assert_eq!(
                validate_p256_pubkey_sec1(&bad_pk),
                Err(DerError::InvalidPublicKey)
            );
        }

        // Off-curve (X=1, Y=1) MUST be rejected.
        let mut off_curve = [0u8; 65];
        off_curve[0] = 0x04;
        off_curve[32] = 1;
        off_curve[64] = 1;
        assert_eq!(
            validate_p256_pubkey_sec1(&off_curve),
            Err(DerError::InvalidPublicKey)
        );

        // Point at infinity (0, 0) and coordinate >= p MUST be rejected.
        let mut zero_pt = [0u8; 65];
        zero_pt[0] = 0x04;
        assert_eq!(
            validate_p256_pubkey_sec1(&zero_pt),
            Err(DerError::InvalidPublicKey)
        );
        let mut ge_p = [0xffu8; 65];
        ge_p[0] = 0x04;
        assert_eq!(
            validate_p256_pubkey_sec1(&ge_p),
            Err(DerError::InvalidPublicKey)
        );
    }

    #[test]
    fn xaud02_08_parse_x509_validity_outer_and_time_rules() {
        // Build a minimal valid cert via alpn01 helper with a real P-256 key.
        let mut sk_bytes = [0u8; 32];
        sk_bytes[31] = 0x42;
        let sk = SigningKey::from_bytes(&sk_bytes.into()).unwrap();
        let pk: [u8; 65] = sk
            .verifying_key()
            .to_encoded_point(false)
            .as_bytes()
            .try_into()
            .unwrap();
        let tbs =
            crate::alpn01::build_alpn01_cert_tbs(&pk, "test.example.com", &[0xaa; 32], 1_798_264_284)
                .unwrap();
        let cert = crate::alpn01::assemble_alpn01_cert(&tbs, &[0x11; 64]);
        let (nb, na) = parse_x509_validity(&cert).unwrap();
        assert_eq!(nb, 1_798_264_284 - 3600);
        assert_eq!(na, 1_798_264_284 + 86_400);

        // Cert missing signatureAlgorithm / signatureValue MUST be rejected.
        let mut no_sig = DerWriter::with_capacity(tbs.len() + 8);
        no_sig.write_sequence(|w| w.write_raw(&tbs));
        assert_eq!(parse_x509_validity(&no_sig.into_vec()), Err(DerError::Truncated));

        // Cert with trailing garbage inside outer Certificate SEQUENCE MUST be rejected.
        let mut trailing_inner = DerWriter::with_capacity(cert.len() + 8);
        trailing_inner.write_sequence(|w| {
            w.write_raw(&tbs);
            w.write_ecdsa_sha256_alg_id();
            w.write_ecdsa_signature_bit_string(&[0x11; 64]);
            w.write_integer_u64(1);
        });
        assert_eq!(
            parse_x509_validity(&trailing_inner.into_vec()),
            Err(DerError::InvalidLength)
        );

        // RFC 5280 §4.1.2.5.1: GeneralizedTime (0x18) for year < 2050 MUST be rejected,
        // while >= 2050 MUST be accepted.
        assert_eq!(
            parse_asn1_time(0x18, b"20261226055124Z"),
            Err(DerError::InvalidTime)
        );
        assert_eq!(
            parse_asn1_time(0x18, b"20500101000000Z"),
            Ok(2_524_608_000)
        );
    }

    #[test]
    fn med1_tbs_trailing_bytes_and_san_extraction() {
        let mut sk_bytes = [0u8; 32];
        sk_bytes[31] = 0x42;
        let sk = SigningKey::from_bytes(&sk_bytes.into()).unwrap();
        let pk: [u8; 65] = sk
            .verifying_key()
            .to_encoded_point(false)
            .as_bytes()
            .try_into()
            .unwrap();
        let tbs =
            crate::alpn01::build_alpn01_cert_tbs(&pk, "test.example.com", &[0xaa; 32], 1_798_264_284)
                .unwrap();
        let cert = crate::alpn01::assemble_alpn01_cert(&tbs, &[0x11; 64]);
        let sans = parse_x509_san_dns_names(&cert).unwrap();
        assert_eq!(sans, alloc::vec![String::from("test.example.com")]);

        // Trailing unexpected field inside tbsCertificate MUST be rejected (`MED-1`).
        let mut tbs_r = DerReader::new(&tbs);
        let tbs_body = tbs_r.expect_tlv(0x30).unwrap();
        let mut bad_tbs = DerWriter::with_capacity(tbs.len() + 8);
        bad_tbs.write_sequence(|w| {
            w.write_raw(tbs_body);
            w.write_integer_u64(0x99);
        });
        let bad_cert = crate::alpn01::assemble_alpn01_cert(&bad_tbs.into_vec(), &[0x11; 64]);
        assert_eq!(parse_x509_validity(&bad_cert), Err(DerError::InvalidLength));
        assert_eq!(
            parse_x509_san_dns_names(&bad_cert),
            Err(DerError::InvalidLength)
        );
    }

    #[test]
    fn low3_parse_x509_san_dns_names_rejects_control_whitespace_and_invalid_dns() {
        let mut sk_bytes = [0u8; 32];
        sk_bytes[31] = 0x42;
        let sk = SigningKey::from_bytes(&sk_bytes.into()).unwrap();
        let pk: [u8; 65] = sk
            .verifying_key()
            .to_encoded_point(false)
            .as_bytes()
            .try_into()
            .unwrap();
        let good_tbs =
            crate::alpn01::build_alpn01_cert_tbs(&pk, "test.example.com", &[0xaa; 32], 1_798_264_284)
                .unwrap();

        // Replace the 16-byte SAN dNSName "test.example.com" (the last occurrence, inside SAN)
        // in-place with same-length invalid values.
        let needle = b"test.example.com";
        let pos = good_tbs
            .windows(needle.len())
            .rposition(|w| w == needle)
            .expect("SAN present in TBS");
        for bad_san in [
            b"test\nexample.com".as_slice(),
            b"test example.com".as_slice(),
            b"test\x00example.com".as_slice(),
            b"test\x7fexample.com".as_slice(),
            b"-bad.example.com".as_slice(),
            b"bad..example.com".as_slice(),
            b"bad*.example.com".as_slice(),
            b"bad_example..com".as_slice(),
        ] {
            let mut mutated_tbs = good_tbs.clone();
            mutated_tbs[pos..pos + needle.len()].copy_from_slice(bad_san);
            let cert = crate::alpn01::assemble_alpn01_cert(&mutated_tbs, &[0x11; 64]);
            assert_eq!(
                parse_x509_san_dns_names(&cert),
                Err(DerError::InvalidDomain),
                "bad SAN {:?} MUST be rejected",
                bad_san
            );
        }

        // Valid wildcard SAN (`*.example.com`) passes `validate_dns_name`.
        let wild_san = b"*.ab.example.com";
        let mut wild_tbs = good_tbs.clone();
        wild_tbs[pos..pos + needle.len()].copy_from_slice(wild_san);
        let wild_cert = crate::alpn01::assemble_alpn01_cert(&wild_tbs, &[0x11; 64]);
        assert_eq!(
            parse_x509_san_dns_names(&wild_cert),
            Ok(alloc::vec![String::from("*.ab.example.com")])
        );
    }
}
