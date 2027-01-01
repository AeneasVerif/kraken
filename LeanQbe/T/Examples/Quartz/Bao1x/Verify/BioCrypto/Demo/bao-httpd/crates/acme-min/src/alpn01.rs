use alloc::vec::Vec;

use crate::der::{
    DerError, DerWriter, MAX_X509_UNIX_SECS, OID_ACME_VALIDATION_V1, OID_COMMON_NAME,
    OID_SUBJECT_ALT_NAME, validate_non_wildcard_dns_name, validate_p256_pubkey_sec1,
};
use crate::sntp::{MAX_SANE_UNIX_SECS, MIN_SANE_UNIX_SECS};

/// RFC 8737 TLS ALPN protocol identifier (`"acme-tls/1"`).
pub const ACME_TLS_ALPN_PROTO: &[u8] = b"acme-tls/1";

/// Build the DER-encoded `TBSCertificate` for an RFC 8737 `TLS-ALPN-01` self-signed
/// X.509 v3 certificate containing:
/// - `subjectAltName` with single `dNSName = domain`
/// - critical `id-pe-acmeIdentifier` (`1.3.6.1.5.5.7.1.31`) wrapping
///   `OCTET STRING (SIZE (32))` = `SHA-256(keyAuthorization)`.
///
/// The caller hashes the returned bytes with SHA-256, signs the digest with P-256 ECDSA,
/// and passes `(tbs, sig_raw64)` to [`assemble_alpn01_cert`].
pub fn build_alpn01_cert_tbs(
    pubkey_sec1: &[u8; 65],
    domain: &str,
    key_auth_sha256: &[u8; 32],
    now_unix_secs: u64,
) -> Result<Vec<u8>, DerError> {
    // RFC 8737 Section 3 forbids wildcard domains in TLS-ALPN-01 validation certificates.
    validate_non_wildcard_dns_name(domain)?;

    // Derive a deterministic, strictly positive 127-bit serial number from the challenge digest.
    let mut serial = [0u8; 16];
    serial.copy_from_slice(&key_auth_sha256[..16]);
    serial[0] &= 0x7f;
    serial[15] |= 0x01;

    // Validity window (`XAUD-02-03`):
    // - When wall clock is synced (`now_unix_secs >= 3600`), use `[now - 1h, now + 24h]`,
    //   checked against overflow and X.509 year 9999.
    // - Only when wall clock is explicitly unsynced (`now_unix_secs == 0`), fall back cleanly
    //   to the reasonable epoch window `[MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS]` (2025..2038).
    // - Reject invalid tiny pre-epoch values (`1..3600`).
    let (not_before, not_after) = if now_unix_secs == 0 {
        (MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS)
    } else if now_unix_secs >= 3600 {
        let not_after = now_unix_secs
            .checked_add(86_400)
            .filter(|&t| t <= MAX_X509_UNIX_SECS)
            .ok_or(DerError::InvalidTime)?;
        (now_unix_secs - 3600, not_after)
    } else {
        return Err(DerError::InvalidTime);
    };

    // Validate P-256 public key upfront (`XAUD-02-08`) before allocating any DER buffers.
    validate_p256_pubkey_sec1(pubkey_sec1)?;

    // RFC 5280 Appendix A.1 (`ub-common-name ::= 64`): cap CN <= 64 octets while keeping
    // the full domain in the SAN `dNSName` entry (PRO-14 HIGH-1 / F-17).
    let cn = if domain.len() <= 64 {
        domain
    } else {
        "acme-tls-alpn-01"
    };

    // Pre-encode Name { CN = cn } (used for both Issuer and Subject)
    let mut name_w = DerWriter::with_capacity(cn.len() + 16);
    name_w.write_sequence(|name| {
        name.write_set(|rdn| {
            rdn.write_sequence(|atv| {
                atv.write_oid(OID_COMMON_NAME);
                atv.write_utf8_string(cn);
            });
        });
    });
    let name_der = name_w.into_vec();

    let mut tbs = DerWriter::with_capacity(320 + domain.len() * 3);
    tbs.write_sequence(|cert| {
        // version [0] EXPLICIT INTEGER v3(2)
        cert.write_context_constructed(0, |v| {
            v.write_integer_u64(2);
        });
        // serialNumber
        cert.write_positive_integer_be(&serial);
        // signature AlgorithmIdentifier (ecdsa-with-SHA256)
        cert.write_ecdsa_sha256_alg_id();
        // issuer
        cert.write_raw(&name_der);
        // validity
        cert.write_sequence(|val| {
            val.write_x509_time(not_before);
            val.write_x509_time(not_after);
        });
        // subject (self-signed: identical to issuer)
        cert.write_raw(&name_der);
        // subjectPublicKeyInfo
        cert.write_p256_spki_validated(pubkey_sec1);
        // extensions [3] EXPLICIT Extensions
        cert.write_context_constructed(3, |exts_wrap| {
            exts_wrap.write_sequence(|exts| {
                // 1. subjectAltName (2.5.29.17): SEQUENCE { [2] domain }
                exts.write_x509_extension(OID_SUBJECT_ALT_NAME, false, |w| {
                    w.write_sequence(|san| {
                        san.write_context_primitive(2, domain.as_bytes());
                    });
                });
                // 2. id-pe-acmeIdentifier (1.3.6.1.5.5.7.1.31), CRITICAL = TRUE (RFC 8737 Sec 3)
                exts.write_x509_extension(OID_ACME_VALIDATION_V1, true, |w| {
                    w.write_octet_string(key_auth_sha256);
                });
            });
        });
    });
    Ok(tbs.into_vec())
}

/// Assemble the final DER-encoded self-signed X.509 v3 certificate for `TLS-ALPN-01`.
pub fn assemble_alpn01_cert(tbs: &[u8], sig_raw64: &[u8; 64]) -> Vec<u8> {
    crate::der::assemble_signed_der(tbs, sig_raw64)
}

/// Convenience synchronous `TLS-ALPN-01` certificate builder.
pub fn build_alpn01_cert_sync<H, S, E>(
    pubkey_sec1: &[u8; 65],
    domain: &str,
    key_auth_sha256: &[u8; 32],
    now_unix_secs: u64,
    sha256: H,
    sign_digest: S,
) -> Result<Vec<u8>, Result<DerError, E>>
where
    H: FnOnce(&[u8]) -> [u8; 32],
    S: FnOnce(&[u8; 32]) -> Result<[u8; 64], E>,
{
    let tbs = build_alpn01_cert_tbs(pubkey_sec1, domain, key_auth_sha256, now_unix_secs)
        .map_err(Ok)?;
    let digest = sha256(&tbs);
    let sig = sign_digest(&digest).map_err(Err)?;
    Ok(assemble_alpn01_cert(&tbs, &sig))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::der::parse_x509_validity;
    use p256::ecdsa::SigningKey;

    #[test]
    fn xaud02_03_alpn01_validity_synced_and_unsynced_fallback() {
        let mut sk_bytes = [0u8; 32];
        sk_bytes[31] = 0x19;
        let sk = SigningKey::from_bytes(&sk_bytes.into()).unwrap();
        let pk: [u8; 65] = sk
            .verifying_key()
            .to_encoded_point(false)
            .as_bytes()
            .try_into()
            .unwrap();

        // Synced wall clock -> [now - 3600, now + 86400]
        let now = 1_798_264_284u64;
        let tbs = build_alpn01_cert_tbs(&pk, "alpn.example.org", &[0x55; 32], now).unwrap();
        let cert = assemble_alpn01_cert(&tbs, &[0x22; 64]);
        assert_eq!(parse_x509_validity(&cert).unwrap(), (now - 3600, now + 86_400));

        // Explicitly unsynced (0) -> [MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS] (2025..2038)
        let tbs_fb = build_alpn01_cert_tbs(&pk, "alpn.example.org", &[0x55; 32], 0).unwrap();
        let cert_fb = assemble_alpn01_cert(&tbs_fb, &[0x22; 64]);
        assert_eq!(
            parse_x509_validity(&cert_fb).unwrap(),
            (MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS)
        );

        // Bogus tiny pre-epoch value (1..3599) rejected
        assert_eq!(
            build_alpn01_cert_tbs(&pk, "alpn.example.org", &[0x55; 32], 123),
            Err(DerError::InvalidTime)
        );
    }
}
