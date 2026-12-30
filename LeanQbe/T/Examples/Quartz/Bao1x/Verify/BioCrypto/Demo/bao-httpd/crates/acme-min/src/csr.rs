use alloc::vec::Vec;

use crate::der::{
    DerError, DerWriter, OID_PKCS9_EXTENSION_REQUEST, OID_SUBJECT_ALT_NAME, validate_dns_name,
    validate_p256_pubkey_sec1,
};

/// Build the DER-encoded `CertificationRequestInfo` (TBS) for an ECDSA P-256 PKCS#10 CSR
/// containing the requested DNS Subject Alternative Names (RFC 2986 + RFC 5280).
///
/// The caller hashes the returned bytes with SHA-256, signs the digest with P-256 ECDSA,
/// and passes `(tbs, sig_raw64)` to [`assemble_csr`].
pub fn build_csr_tbs(pubkey_sec1: &[u8; 65], domains: &[&str]) -> Result<Vec<u8>, DerError> {
    if domains.is_empty() {
        return Err(DerError::EmptyDomains);
    }
    for &d in domains {
        validate_dns_name(d)?;
    }
    validate_p256_pubkey_sec1(pubkey_sec1)?;

    // Build CertificationRequestInfo
    let mut tbs = DerWriter::with_capacity(160 + 32 * domains.len());
    tbs.write_sequence(|cri| {
        // version INTEGER { v1(0) }
        cri.write_integer_u64(0);
        // subject Name (empty SEQUENCE; modern ACME CAs read DNS names from SAN)
        cri.write_sequence(|_| {});
        // subjectPKInfo SubjectPublicKeyInfo
        cri.write_p256_spki_validated(pubkey_sec1);
        // attributes [0] IMPLICIT Attributes
        cri.write_context_constructed(0, |attrs| {
            // Attribute { type = extensionRequest, values = SET { Extensions } }
            attrs.write_sequence(|attr| {
                attr.write_oid(OID_PKCS9_EXTENSION_REQUEST);
                attr.write_set(|vals| {
                    // Extensions ::= SEQUENCE OF Extension
                    vals.write_sequence(|exts| {
                        // Extension { extnID = subjectAltName, extnValue = OCTET STRING { GeneralNames } }
                        exts.write_x509_extension(OID_SUBJECT_ALT_NAME, false, |san| {
                            san.write_sequence(|w| {
                                for &d in domains {
                                    w.write_context_primitive(2, d.as_bytes());
                                }
                            });
                        });
                    });
                });
            });
        });
    });
    Ok(tbs.into_vec())
}

/// Assemble the final DER-encoded PKCS#10 `CertificationRequest` from TBS bytes and a
/// fixed 64-byte big-endian ECDSA P-256 `(r || s)` signature.
pub fn assemble_csr(tbs: &[u8], sig_raw64: &[u8; 64]) -> Vec<u8> {
    crate::der::assemble_signed_der(tbs, sig_raw64)
}

/// Convenience synchronous CSR builder when signing can complete immediately.
pub fn build_csr_sync<H, S, E>(
    pubkey_sec1: &[u8; 65],
    domains: &[&str],
    sha256: H,
    sign_digest: S,
) -> Result<Vec<u8>, Result<DerError, E>>
where
    H: FnOnce(&[u8]) -> [u8; 32],
    S: FnOnce(&[u8; 32]) -> Result<[u8; 64], E>,
{
    let tbs = build_csr_tbs(pubkey_sec1, domains).map_err(Ok)?;
    let digest = sha256(&tbs);
    let sig = sign_digest(&digest).map_err(Err)?;
    Ok(assemble_csr(&tbs, &sig))
}
