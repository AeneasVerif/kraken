//! Minimal self-signed ECDSA P-256 X.509 v3 DER boot certificate generator.
//!
//! Used at boot when no persisted ACME certificate bundle is present in RRAM.
//! Includes Subject Alternative Names for both `DNS:bao.local` and `IP:10.77.0.2`.

use alloc::vec::Vec;

use acme_min::der::{
    DerError, DerWriter, OID_COMMON_NAME, OID_SUBJECT_ALT_NAME, validate_non_wildcard_dns_name,
};
use bao_traits::{AsyncP256Sign, CryptoError, CryptoPoll, SymCrypto};

/// Default self-signed boot cert `notBefore`: 2026-01-01T00:00:00Z.
pub const BOOT_CERT_NOT_BEFORE: u64 = 1_767_225_600;
/// Default self-signed boot cert `notAfter`: 2030-01-01T00:00:00Z.
pub const BOOT_CERT_NOT_AFTER: u64 = 1_893_456_000;

/// Build and sign a self-signed ECDSA P-256 X.509 v3 DER certificate for `(dns_name, ipv4)`
/// using any [`AsyncP256Sign`] backend (3+1-core BIO P-256 or constant-time SW P-256).
pub fn build_self_signed_boot_cert<P: AsyncP256Sign, S: SymCrypto>(
    signer: &mut P,
    sym: &S,
    dns_name: &str,
    ipv4: [u8; 4],
    serial_seed: &[u8; 16],
) -> Result<Vec<u8>, CryptoError> {
    let pubkey_sec1 = signer.public_key_sec1();
    let tbs = build_tbs_der(&pubkey_sec1, dns_name, ipv4, serial_seed)
        .map_err(|_| CryptoError::InvalidInput)?;
    let digest = sym.sha256(&tbs);
    let sig = sign_sync_bounded(signer, &digest)?;

    let mut cert = DerWriter::with_capacity(tbs.len() + 96);
    cert.write_sequence(|w| {
        w.write_raw(&tbs);
        w.write_ecdsa_sha256_alg_id();
        w.write_ecdsa_signature_bit_string(&sig);
    });
    Ok(cert.into_vec())
}

/// Synchronously drive an [`AsyncP256Sign`] job to completion with a bounded poll ceiling.
pub fn sign_sync_bounded<P: AsyncP256Sign>(
    signer: &mut P,
    digest: &[u8; 32],
) -> Result<[u8; 64], CryptoError> {
    let job = signer.submit_p256_sign(digest)?;
    for _ in 0..2_000_000u32 {
        match signer.poll_p256_sign(job) {
            CryptoPoll::Pending => core::hint::spin_loop(),
            CryptoPoll::Ready(res) => return res,
        }
    }
    signer.cancel_p256_sign(job);
    Err(CryptoError::HardwareFault)
}

fn build_tbs_der(
    pubkey_sec1: &[u8; 65],
    dns_name: &str,
    ipv4: [u8; 4],
    serial_seed: &[u8; 16],
) -> Result<Vec<u8>, DerError> {
    // `LOW-5`: Validate `dns_name` strictly before embedding in CN & SAN dNSName.
    validate_non_wildcard_dns_name(dns_name)?;
    let mut serial = *serial_seed;
    serial[0] &= 0x7f;
    serial[15] |= 0x01;

    // Name { CN = dns_name }
    let mut name_w = DerWriter::with_capacity(dns_name.len() + 24);
    name_w.write_sequence(|name| {
        name.write_set(|rdn| {
            rdn.write_sequence(|atv| {
                atv.write_oid(OID_COMMON_NAME);
                atv.write_utf8_string(dns_name);
            });
        });
    });
    let name_der = name_w.into_vec();

    // SAN extension value: SEQUENCE { [2] dNSName, [7] iPAddress }
    let mut san_w = DerWriter::with_capacity(dns_name.len() + 16);
    san_w.write_sequence(|w| {
        w.write_context_primitive(2, dns_name.as_bytes());
        w.write_context_primitive(7, &ipv4);
    });
    let san_der = san_w.into_vec();

    let mut spki_err = Ok(());
    let mut tbs = DerWriter::with_capacity(320 + dns_name.len() * 3);
    tbs.write_sequence(|cert| {
        // version [0] EXPLICIT INTEGER v3(2)
        cert.write_context_constructed(0, |v| {
            v.write_integer_u64(2);
        });
        cert.write_positive_integer_be(&serial);
        cert.write_ecdsa_sha256_alg_id();
        cert.write_raw(&name_der);
        cert.write_sequence(|val| {
            val.write_x509_time(BOOT_CERT_NOT_BEFORE);
            val.write_x509_time(BOOT_CERT_NOT_AFTER);
        });
        cert.write_raw(&name_der);
        spki_err = cert.write_p256_spki(pubkey_sec1);
        cert.write_context_constructed(3, |exts_wrap| {
            exts_wrap.write_sequence(|exts| {
                exts.write_sequence(|ext| {
                    ext.write_oid(OID_SUBJECT_ALT_NAME);
                    ext.write_octet_string(&san_der);
                });
            });
        });
    });
    spki_err?;
    Ok(tbs.into_vec())
}

/// Return `true` iff `cert_der` parses cleanly as X.509 and its SubjectPublicKeyInfo
/// P-256 public key matches `pubkey_sec1` (`XAUD-02-01`).
pub fn cert_contains_pubkey(cert_der: &[u8], pubkey_sec1: &[u8; 65]) -> bool {
    acme_min::der::parse_x509_spki_p256(cert_der).is_ok_and(|spki| spki == *pubkey_sec1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use acme_min::der::parse_x509_validity;
    use bao1x_rram_vault::SwP256Signer;
    use bao1x_zkne_sym::{Aes128CtrDrbg, ZkneSymCrypto};

    #[test]
    fn self_signed_boot_cert_is_valid_der_with_matching_key() {
        let secret = [0x42u8; 32];
        let mut signer = SwP256Signer::<4>::from_secret_bytes(&secret).unwrap();
        let sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x11u8; 64]));
        let serial = [0x99u8; 16];

        let der = build_self_signed_boot_cert(&mut signer, &sym, "bao.local", [10, 77, 0, 2], &serial)
            .expect("cert generation must succeed");
        assert!(der.len() > 200 && der.len() < 600);
        assert_eq!(der[0], 0x30);

        let (nb, na) = parse_x509_validity(&der).expect("DER validity must parse");
        assert_eq!(nb, BOOT_CERT_NOT_BEFORE);
        assert_eq!(na, BOOT_CERT_NOT_AFTER);
        assert!(cert_contains_pubkey(&der, &signer.public_key_sec1()));
        assert!(der.windows(9).any(|w| w == b"bao.local"));
        assert!(der.windows(6).any(|w| w == [0x87, 0x04, 10, 77, 0, 2]));
    }

    #[test]
    fn self_signed_boot_cert_rejects_invalid_and_wildcard_dns_names() {
        let secret = [0x42u8; 32];
        let mut signer = SwP256Signer::<4>::from_secret_bytes(&secret).unwrap();
        let sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x11u8; 64]));
        let serial = [0x99u8; 16];

        for bad in ["", "*.bao.local", "bad host", "a..b", "-bad.local", "foo\r\nbar"] {
            assert_eq!(
                build_self_signed_boot_cert(&mut signer, &sym, bad, [10, 77, 0, 2], &serial),
                Err(CryptoError::InvalidInput),
                "expected InvalidInput for dns_name={bad:?}"
            );
        }
    }
}
