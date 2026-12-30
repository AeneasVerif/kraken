use std::process::Command;

use acme_min::{DualSlotNvStore, StoredAcmeAccount, StoredCertBundle};
use bao_traits::{AsyncP256Sign, CryptoError, CryptoPoll, NvStore, SlotId, ecdsa_raw64_to_der};
use bao1x_rram_vault::*;
use sha2::{Digest, Sha256};

// ---------------------------------------------------------------------------
// 1. Anti-Brick RRAM Bounds & Hardware Retry Tests
// ---------------------------------------------------------------------------

#[test]
fn anti_brick_rejects_all_forbidden_rram_and_mmio_ranges() {
    let mut user_rram = CheckedUserRram::new(SimRram::new_bao1x_vault());
    let payload = [0xA5u8; 32];

    // boot0 (0x6000_0000..0x6002_0000)
    assert_eq!(
        validate_hardware_write_range(0x6000_0000, 32),
        Err(RramError::BootloaderForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x6000_0000, &payload),
        Err(RramError::BootloaderForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x6001_FFE0, &payload),
        Err(RramError::BootloaderForbidden)
    );

    // boot1 (0x6002_0000..0x6006_0000) and straddling 0x6006_0000
    assert_eq!(
        user_rram.write_abs(0x6002_0000, &payload),
        Err(RramError::BootloaderForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x6005_FFE0, &payload),
        Err(RramError::BootloaderForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x6005_FFF0, &payload),
        Err(RramError::BootloaderForbidden)
    );

    // Firmware XIP space (0x6006_0000..0x603B_0000) rejected by user-data guard
    assert_eq!(
        user_rram.write_abs(0x6006_0000, &payload),
        Err(RramError::OutOfPartitionBounds)
    );
    assert_eq!(
        user_rram.write_abs(0x603A_FFE0, &payload),
        Err(RramError::OutOfPartitionBounds)
    );
    assert_eq!(
        user_rram.write_abs(0x603A_FFF0, &payload),
        Err(RramError::OutOfPartitionBounds)
    );

    // M-mode Sv32 Key-Vault (0x603D_9000..0x603D_A000) rejected by user-data guard
    assert_eq!(
        user_rram.write_abs(0x603D_9000, &payload),
        Err(RramError::KeyVaultForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x603D_8FF0, &payload),
        Err(RramError::KeyVaultForbidden)
    );

    // One-Way Counters (0x603D_A000..0x603D_C000)
    assert_eq!(
        validate_hardware_write_range(0x603D_A000, 32),
        Err(RramError::SecurityRegionForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x603D_A000, &payload),
        Err(RramError::SecurityRegionForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x603D_9FF0, &payload),
        Err(RramError::SecurityRegionForbidden)
    );

    // Access Control Bank (0x603D_C000..0x603E_0000)
    assert_eq!(
        user_rram.write_abs(0x603D_C000, &payload),
        Err(RramError::SecurityRegionForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x603D_FFE0, &payload),
        Err(RramError::SecurityRegionForbidden)
    );

    // Crypto Data Slots (0x603E_0000..0x603F_0000)
    assert_eq!(
        user_rram.write_abs(0x603E_0000, &payload),
        Err(RramError::SecurityRegionForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x603E_FFE0, &payload),
        Err(RramError::SecurityRegionForbidden)
    );

    // DEPRECATED Crypto Key Slots (0x603F_0000..0x6040_0000, BLEP-004 broken on A0 & A1!)
    assert_eq!(
        validate_hardware_write_range(0x603F_0000, 32),
        Err(RramError::DeprecatedKeySlotForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x603F_0000, &payload),
        Err(RramError::DeprecatedKeySlotForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x603F_FFE0, &payload),
        Err(RramError::DeprecatedKeySlotForbidden)
    );

    // IFR (0x6040_0000..0x6040_0400)
    assert_eq!(
        user_rram.write_abs(0x6040_0000, &payload),
        Err(RramError::SecurityRegionForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x6040_03E0, &payload),
        Err(RramError::SecurityRegionForbidden)
    );

    // RRC MMIO (0x4000_0000 RRC_CR, 0x4000_00F0 self-destruct RRC_AR, aliases)
    assert_eq!(
        validate_hardware_write_range(0x4000_0000, 4),
        Err(RramError::ControlRegisterForbidden)
    );
    assert_eq!(
        validate_hardware_write_range(0x4000_00F0, 4),
        Err(RramError::ControlRegisterForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x4000_0000, &payload),
        Err(RramError::ControlRegisterForbidden)
    );
    assert_eq!(
        user_rram.write_abs(0x4000_00F0, &payload),
        Err(RramError::ControlRegisterForbidden)
    );

    // u32 overflow & out-of-range
    assert_eq!(
        validate_hardware_write_range(0xFFFF_FFF0, 32),
        Err(RramError::AddressOutOfRange)
    );
    assert_eq!(
        validate_hardware_write_range(0x603B_0000, usize::MAX),
        Err(RramError::AddressOutOfRange)
    );

    // Zero physical commits happened!
    assert_eq!(user_rram.backend().total_word_commits, 0);

    // Valid write inside user data partition succeeds!
    user_rram.write_abs(0x603B_0000, &payload).unwrap();
    let mut rb = [0u8; 32];
    user_rram.read_abs(0x603B_0000, &mut rb).unwrap();
    assert_eq!(rb, payload);
    assert_eq!(user_rram.backend().total_word_commits, 1);
}

#[test]
fn rram_region_readback_verify_retries_and_wear_skip() {
    let sim = SimRram::new_bao1x_vault();
    let mut region =
        RramRegion::<PART_ACME_AB_BASE, PART_ACME_AB_LEN, SimRram>::new_user_data(sim);

    // 1. Transient verify failures within RRAM_WRITE_RETRIES (2) must recover cleanly.
    region.backend_mut().inject_verify_failures = 2;
    let w = [0x42u8; 32];
    region.write_word32(0, &w).unwrap();
    assert_eq!(region.backend().total_word_commits, 3); // 1 initial + 2 retries
    let mut rb = [0u8; 32];
    region.read_bytes(0, &mut rb).unwrap();
    assert_eq!(rb, w);

    // 2. Writing identical bytes skips physical commit (0 wear!).
    region.write_word32(0, &w).unwrap();
    assert_eq!(region.backend().total_word_commits, 3);

    // 3. Persistent failure (> RRAM_WRITE_RETRIES) returns VerifyFailed.
    region.backend_mut().inject_verify_failures = 3;
    let w2 = [0x99u8; 32];
    assert_eq!(region.write_word32(32, &w2), Err(RramError::VerifyFailed));
    assert_eq!(region.backend().total_word_commits, 6);

    // 4. Ragged unaligned start + middle + ragged end write preserves neighbors.
    region.backend_mut().inject_verify_failures = 0;
    let pattern: Vec<u8> = (0..75).map(|i| (i * 7 + 13) as u8).collect();
    region.write_bytes(13, &pattern).unwrap();
    let mut full = [0u8; 128];
    region.read_bytes(0, &mut full).unwrap();
    assert_eq!(&full[0..13], &[0x42u8; 13]);
    assert_eq!(&full[13..88], pattern.as_slice());

    // 5. Partition-relative bounds checks.
    assert_eq!(
        region.write_bytes(PART_ACME_AB_LEN, &[1]),
        Err(RramError::OutOfPartitionBounds)
    );
    assert_eq!(
        region.write_bytes(PART_ACME_AB_LEN - 4, &[1; 8]),
        Err(RramError::OutOfPartitionBounds)
    );
    assert_eq!(region.write_word32(1, &w), Err(RramError::Unaligned));
}

// ---------------------------------------------------------------------------
// 2. Unified 168 KiB Vault Partition Table & Dual-Slot ACME Store
// ---------------------------------------------------------------------------

#[test]
fn unified_vault_partition_layout_is_contiguous_and_non_overlapping() {
    assert_eq!(VAULT_PARTITIONS.len(), 3);
    assert_eq!(PART_ACME_AB_BASE, 0x603B_0000);
    assert_eq!(PART_ACME_AB_LEN, 16 * 1024);
    assert_eq!(PART_RRAM_FS_BASE, 0x603B_4000);
    assert_eq!(PART_RRAM_FS_LEN, 148 * 1024);
    assert_eq!(PART_KEYVAULT_BASE, 0x603D_9000);
    assert_eq!(PART_KEYVAULT_LEN, 4 * 1024);
    assert_eq!(VAULT_TOTAL_LEN, 168 * 1024);

    for pair in VAULT_PARTITIONS.windows(2) {
        assert_eq!(pair[0].end(), pair[1].base);
    }
    assert_eq!(VAULT_PARTITIONS[0].base, USER_DATA_MIN_ADDR);
    assert_eq!(VAULT_PARTITIONS[2].end(), HARD_MAX_WRITE_ADDR);
    assert!(VAULT_PARTITIONS[2].end() <= 0x603D_A000);
}

#[test]
fn acme_dual_slot_round_trips_over_rram_region() {
    let sim_acme = SimRram::new_bao1x_vault();
    let acme_region =
        RramRegion::<PART_ACME_AB_BASE, PART_ACME_AB_LEN, SimRram>::new_user_data(sim_acme);

    let mut store = DualSlotNvStore::new(acme_region, BAO_ACME_LAYOUT_16K).unwrap();

    // 1. CertBundle -> DualSlotNvStore
    let bundle = StoredCertBundle {
        not_before_unix: 1_760_000_000,
        not_after_unix: 1_767_776_000,
        chain_der: vec![vec![0x30, 0x82, 0x01, 0x0A, 0xAA, 0xBB], vec![0x30, 0x82, 0x02, 0xCC]],
    };
    let encoded_bundle = bundle.encode();
    store.store(SlotId::CertBundle, &encoded_bundle).unwrap();

    // 2. AcmeAccount -> DualSlotNvStore
    let acct = StoredAcmeAccount {
        account_url: String::from("https://acme-v02.api.letsencrypt.org/acme/acct/123456789"),
    };
    let encoded_acct = acct.encode();
    store.store(SlotId::AcmeAccount, &encoded_acct).unwrap();

    let mut buf = [0u8; 512];
    let n_cert = store.load(SlotId::CertBundle, &mut buf).unwrap().unwrap();
    assert_eq!(StoredCertBundle::decode(&buf[..n_cert]).unwrap(), bundle);

    let n_acct = store.load(SlotId::AcmeAccount, &mut buf).unwrap().unwrap();
    assert_eq!(StoredAcmeAccount::decode(&buf[..n_acct]).unwrap(), acct);
    assert_eq!(store.active_generation(SlotId::CertBundle), Some(1));
    assert_eq!(store.active_generation(SlotId::AcmeAccount), Some(1));

    // Confirm RRAM `erase_range` no-op didn't waste thousands of writes on the 6 KiB half!
    let acme_commits = store.flash().backend().total_word_commits;
    assert!(
        acme_commits <= 12,
        "expected no-op erase on RRAM; got {acme_commits} word commits"
    );
}

#[test]
fn dual_slot_on_rram_region_survives_torn_writes_with_noop_erase() {
    let sim = SimRram::new_bao1x_vault();
    let region =
        RramRegion::<PART_ACME_AB_BASE, PART_ACME_AB_LEN, SimRram>::new_user_data(sim);
    let mut store = acme_min::DualSlotNvStore::new(region, BAO_ACME_LAYOUT_16K).unwrap();

    let v1 = b"first-cert-bundle-gen-1-payload";
    let v2 = b"second-cert-bundle-gen-2-longer-payload-0123456789abcdef";
    let v3 = b"third-cert-bundle-gen-3-overwriting-old-slot-a-0123456789";

    store.store(SlotId::CertBundle, v1).unwrap();
    store.store(SlotId::CertBundle, v2).unwrap();
    assert_eq!(store.active_generation(SlotId::CertBundle), Some(2));

    // Overwriting inactive Slot A (which still holds old gen 1, with NO erase!) must survive
    // sudden power loss at every 1-byte cut point across the entire write!
    let total_v3_bytes = acme_min::RECORD_OVERHEAD + v3.len() + 64;
    for cut in 0..total_v3_bytes {
        let mut sim_copy = store.flash().backend().clone();
        sim_copy.fail_after_bytes = Some(cut);
        let region_copy =
            RramRegion::<PART_ACME_AB_BASE, PART_ACME_AB_LEN, SimRram>::new_user_data(sim_copy);
        let mut torn = acme_min::DualSlotNvStore::new(region_copy, BAO_ACME_LAYOUT_16K).unwrap();

        let _ = torn.store(SlotId::CertBundle, v3);
        let mut buf = [0u8; 256];
        let n = torn.load(SlotId::CertBundle, &mut buf).unwrap().unwrap();
        let active_gen = torn.active_generation(SlotId::CertBundle);
        assert!(
            (active_gen == Some(2) && &buf[..n] == v2)
                || (active_gen == Some(3) && &buf[..n] == v3),
            "corrupted state after torn RRAM write at cut={cut}: gen={active_gen:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// 4. Constant-Time SwP256Signer: RFC 6979 Vectors, Low-S, & OpenSSL Interop
// ---------------------------------------------------------------------------

fn hex_decode(s: &str) -> Vec<u8> {
    let s = s.trim();
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02X}");
    }
    out
}

#[test]
fn sw_p256_signer_matches_rfc6979_appendix_a25_vectors_and_low_s() {
    // Official RFC 6979 Appendix A.2.5 — ECDSA, 256 Bits (NIST P-256) with SHA-256
    let priv_bytes: [u8; 32] =
        hex_decode("C9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721")
            .try_into()
            .unwrap();
    let expected_qx = "60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6";
    let expected_qy = "7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299";

    let signer = SwP256Signer::<8>::from_secret_bytes(&priv_bytes).unwrap();
    let sec1 = signer.public_key_sec1();
    assert_eq!(sec1[0], 0x04);
    assert_eq!(hex_encode(&sec1[1..33]), expected_qx);
    assert_eq!(hex_encode(&sec1[33..65]), expected_qy);

    // Vector 1: message = "sample"
    // RFC 6979 raw (r, s):
    //   r = EFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716
    //   s = F7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8 (> n/2!)
    // Low-S normalized (n - s):
    //   s_low = 0834E36AD29A83BF2BC9385E491D6099C8FDF9D1ED67AA7EA5F51F93782857A9
    let sample_digest: [u8; 32] = Sha256::digest(b"sample").into();
    let sig_sample = signer.sign_prehash_sync(&sample_digest).unwrap();
    assert_eq!(
        hex_encode(&sig_sample[0..32]),
        "EFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716"
    );
    assert_eq!(
        hex_encode(&sig_sample[32..64]),
        "0834E36AD29A83BF2BC9385E491D6099C8FDF9D1ED67AA7EA5F51F93782857A9"
    );
    assert!(is_low_s(&sig_sample));
    assert!(signer.verify_prehash(&sample_digest, &sig_sample));

    // Vector 2: message = "test"
    // RFC 6979 raw (r, s):
    //   r = F1ABB023518351CD71D881567B1EA663ED3EFCF6C5132B354F28D3B0B7D38367
    //   s = 019F4113742A2B14BD25926B49C649155F267E60D3814B4C0CC84250E46F0083 (already <= n/2!)
    let test_digest: [u8; 32] = Sha256::digest(b"test").into();
    let sig_test = signer.sign_prehash_sync(&test_digest).unwrap();
    assert_eq!(
        hex_encode(&sig_test[0..32]),
        "F1ABB023518351CD71D881567B1EA663ED3EFCF6C5132B354F28D3B0B7D38367"
    );
    assert_eq!(
        hex_encode(&sig_test[32..64]),
        "019F4113742A2B14BD25926B49C649155F267E60D3814B4C0CC84250E46F0083"
    );
    assert!(is_low_s(&sig_test));
    assert!(signer.verify_prehash(&test_digest, &sig_test));

    // Sign 100 distinct digests: 100% must verify & satisfy strict low-S (s <= n/2)
    for idx in 0u32..100 {
        let d: [u8; 32] = Sha256::digest(idx.to_le_bytes()).into();
        let sig = signer.sign_prehash_sync(&d).unwrap();
        assert!(is_low_s(&sig), "non-low-S signature on iter {idx}");
        assert!(signer.verify_prehash(&d, &sig));
    }
}

#[test]
fn sw_p256_signer_verifies_with_real_openssl_cli() {
    let priv_bytes: [u8; 32] =
        hex_decode("C9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721")
            .try_into()
            .unwrap();
    let signer = SwP256Signer::<4>::from_secret_bytes(&priv_bytes).unwrap();
    let pub_sec1 = signer.public_key_sec1();

    // Build ASN.1 DER SubjectPublicKeyInfo for P-256 (fixed 26-byte prefix + 65-byte SEC1 key)
    const P256_SPKI_PREFIX: [u8; 26] = [
        0x30, 0x59, // SEQUENCE (89 B)
        0x30, 0x13, // SEQUENCE (19 B): AlgorithmIdentifier
        0x06, 0x07, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01, // OID id-ecPublicKey
        0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07, // OID prime256v1
        0x03, 0x42, 0x00, // BIT STRING (66 B, 0 unused bits)
    ];
    let mut spki_der = Vec::with_capacity(91);
    spki_der.extend_from_slice(&P256_SPKI_PREFIX);
    spki_der.extend_from_slice(&pub_sec1);

    let tmp_dir = std::env::temp_dir().join("bao1x_rram_vault_openssl_test");
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let pub_der_path = tmp_dir.join("pub.der");
    let msg_path = tmp_dir.join("msg.bin");
    let sig_der_path = tmp_dir.join("sig.der");
    let tls_msg_path = tmp_dir.join("tls_cert_verify.bin");
    let tls_sig_path = tmp_dir.join("tls_sig.der");

    std::fs::write(&pub_der_path, &spki_der).unwrap();

    // Test 1: Standard message signature via `openssl dgst -sha256 -verify`
    let msg = b"bao-httpd Baochip-1x Hacker-News-proof HTTPS test message";
    let digest: [u8; 32] = Sha256::digest(msg).into();
    let raw_sig = signer.sign_prehash_sync(&digest).unwrap();
    let mut der_buf = [0u8; 72];
    let der_len = ecdsa_raw64_to_der(&raw_sig, &mut der_buf);
    std::fs::write(&msg_path, msg).unwrap();
    std::fs::write(&sig_der_path, &der_buf[..der_len]).unwrap();

    let out = Command::new("openssl")
        .args([
            "dgst",
            "-sha256",
            "-keyform",
            "DER",
            "-verify",
            pub_der_path.to_str().unwrap(),
            "-signature",
            sig_der_path.to_str().unwrap(),
            msg_path.to_str().unwrap(),
        ])
        .output()
        .expect("openssl CLI must be installed");
    assert!(
        out.status.success(),
        "openssl verify failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("Verified OK"));

    // Test 2: RFC 8446 §4.4.3 TLS 1.3 CertificateVerify signature via OpenSSL!
    let transcript_hash: [u8; 32] = Sha256::digest(b"tls13-handshake-transcript").into();
    let tls_sig = signer.sign_tls13_cert_verify(&transcript_hash).unwrap();
    let tls_der_len = ecdsa_raw64_to_der(&tls_sig, &mut der_buf);
    let mut tls_signed_content = Vec::new();
    tls_signed_content.extend_from_slice(&[0x20u8; 64]);
    tls_signed_content.extend_from_slice(b"TLS 1.3, server CertificateVerify\0");
    tls_signed_content.extend_from_slice(&transcript_hash);
    std::fs::write(&tls_msg_path, &tls_signed_content).unwrap();
    std::fs::write(&tls_sig_path, &der_buf[..tls_der_len]).unwrap();

    let out2 = Command::new("openssl")
        .args([
            "dgst",
            "-sha256",
            "-keyform",
            "DER",
            "-verify",
            pub_der_path.to_str().unwrap(),
            "-signature",
            tls_sig_path.to_str().unwrap(),
            tls_msg_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(out2.status.success());
    assert!(String::from_utf8_lossy(&out2.stdout).contains("Verified OK"));

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn pluggable_signer_async_queue_lifecycle() {
    let priv_bytes = [0x11u8; 32];
    let sw = SwP256Signer::<2>::from_secret_bytes(&priv_bytes).unwrap();
    let mut signer = PluggableP256Signer::new(sw);
    assert_eq!(signer.engine().backend_name(), "sw-p256-ct-rfc6979");
    assert_eq!(signer.engine().queue_capacity(), 2);

    let d1: [u8; 32] = Sha256::digest(b"job1").into();
    let d2: [u8; 32] = Sha256::digest(b"job2").into();
    let d3: [u8; 32] = Sha256::digest(b"job3").into();

    let j1 = signer.submit_p256_sign(&d1).unwrap();
    let j2 = signer.submit_p256_sign(&d2).unwrap();
    assert_eq!(signer.engine().queue_depth(), 2);
    assert_eq!(signer.submit_p256_sign(&d3), Err(CryptoError::QueueFull));

    // Cancel j1 -> frees slot for j3
    signer.cancel_p256_sign(j1);
    assert_eq!(signer.poll_p256_sign(j1), CryptoPoll::Ready(Err(CryptoError::UnknownJob)));
    let j3 = signer.submit_p256_sign(&d3).unwrap();

    let sig2 = match signer.poll_p256_sign(j2) {
        CryptoPoll::Ready(Ok(s)) => s,
        other => panic!("unexpected poll: {other:?}"),
    };
    let sig3 = match signer.poll_p256_sign(j3) {
        CryptoPoll::Ready(Ok(s)) => s,
        other => panic!("unexpected poll: {other:?}"),
    };
    assert!(SwP256Signer::<1>::verify_with_sec1(
        &signer.public_key_sec1(),
        &d2,
        &sig2
    ));
    assert!(SwP256Signer::<1>::verify_with_sec1(
        &signer.public_key_sec1(),
        &d3,
        &sig3
    ));
    assert_eq!(signer.engine().queue_depth(), 0);
}

// ---------------------------------------------------------------------------
// 5. Sv32 M-Mode Key-Vault (0x603D_9000..0x603D_A000) Compatibility & Security
// ---------------------------------------------------------------------------

#[test]
fn keyvault_mmode_bkv1_compat_tamper_detection_and_destroy() {
    let sim = SimRram::new_bao1x_vault();
    let mut kv = KeyVaultMMode::new(sim);

    assert_eq!(kv.status(KeyVaultSlot::TlsLeaf).unwrap(), KeyVaultStatus::Empty);
    assert_eq!(kv.status(KeyVaultSlot::AcmeAccount).unwrap(), KeyVaultStatus::Empty);

    let leaf_sk = [0x33u8; 32];
    let acme_sk = [0x55u8; 32];

    let leaf_pub = kv.provision(KeyVaultSlot::TlsLeaf, &leaf_sk).unwrap();
    let acme_pub = kv.provision(KeyVaultSlot::AcmeAccount, &acme_sk).unwrap();
    assert_ne!(leaf_pub, acme_pub);

    // Refuses duplicate provision without explicit destroy!
    assert_eq!(
        kv.provision(KeyVaultSlot::TlsLeaf, &acme_sk),
        Err(KeyVaultError::AlreadyExists)
    );

    // Verify exact `dabao-sdk/src/mmu/bao_keyvault.c` "BKV1" wire layout at 0x603D_9000!
    let mut raw = [0u8; BKV1_RECORD_LEN];
    kv.region().read_bytes(0, &mut raw).unwrap();
    assert_eq!(&raw[0..4], b"BKV1");
    assert_eq!(u32::from_le_bytes(raw[4..8].try_into().unwrap()), BKV1_CURVE_P256);
    assert_eq!(&raw[8..40], &leaf_sk);
    assert_eq!(&raw[40..104], &leaf_pub[1..65]);
    let expected_sum: [u8; 32] = Sha256::digest(&raw[0..104]).into();
    assert_eq!(&raw[104..136], &expected_sum);

    // Domain-separated TLS 1.3 CertificateVerify signature verifies against leaf_pub!
    let th: [u8; 32] = Sha256::digest(b"handshake-transcript").into();
    let sig = kv.sign_tls13_cert_verify(&th, None).unwrap();
    let expected_digest = tls13_server_cert_verify_digest(&th);
    assert!(SwP256Signer::<1>::verify_with_sec1(&leaf_pub, &expected_digest, &sig));
    assert!(!SwP256Signer::<1>::verify_with_sec1(&acme_pub, &expected_digest, &sig));

    // RA22-S2-01: Hedged RFC 6979 §3.6 signing produces distinct, verified low-S signature.
    let hedge = [0x9Au8; 32];
    let sig_hedged = kv.sign_tls13_cert_verify(&th, Some(&hedge)).unwrap();
    assert!(is_low_s(&sig_hedged));
    assert!(SwP256Signer::<1>::verify_with_sec1(&leaf_pub, &expected_digest, &sig_hedged));
    assert_ne!(sig_hedged, sig);

    // RA22-S2-02: `load_for_bio_signer` verifies BKV1 and returns verified scalar cleanly.
    let (st, sk_opt) = kv.load_for_bio_signer(KeyVaultSlot::TlsLeaf).unwrap();
    assert_eq!(st, KeyVaultStatus::Ready);
    assert_eq!(*sk_opt.unwrap(), leaf_sk);

    // Tamper 1 bit in RRAM -> SHA-256 check detects Corrupt and refuses signing!
    let kv_off = (KEYVAULT_BASE_ADDR - USER_DATA_MIN_ADDR) as usize;
    kv.region_mut().backend_mut().as_mut_slice()[kv_off + 20] ^= 0x01;
    assert_eq!(kv.status(KeyVaultSlot::TlsLeaf).unwrap(), KeyVaultStatus::Corrupt);
    assert_eq!(
        kv.load_for_bio_signer(KeyVaultSlot::TlsLeaf).unwrap(),
        (KeyVaultStatus::Corrupt, None)
    );
    assert_eq!(
        kv.sign_tls13_cert_verify(&th, None),
        Err(KeyVaultError::NoKey)
    );

    // Destroy requires exact KEYVAULT_DESTROY_MAGIC ("DEST")
    assert_eq!(
        kv.destroy(KeyVaultSlot::TlsLeaf, 0xDEAD_BEEF),
        Err(KeyVaultError::InvalidArg)
    );
    kv.destroy(KeyVaultSlot::TlsLeaf, KEYVAULT_DESTROY_MAGIC).unwrap();
    assert_eq!(kv.status(KeyVaultSlot::TlsLeaf).unwrap(), KeyVaultStatus::Empty);
    assert_eq!(
        kv.load_for_bio_signer(KeyVaultSlot::TlsLeaf).unwrap(),
        (KeyVaultStatus::Empty, None)
    );
    // AcmeAccount slot at +0x100 remains completely untouched!
    assert_eq!(kv.status(KeyVaultSlot::AcmeAccount).unwrap(), KeyVaultStatus::Ready);
}

#[test]
fn ra22_s2_05_keyvault_provision_writes_word0_last_and_wipes_on_mid_write_error() {
    use core::cell::RefCell;

    struct RecordingFailRram {
        inner: SimRram,
        written_addrs: RefCell<Vec<u32>>,
        fail_on_write_n: usize,
        writes_seen: core::cell::Cell<usize>,
    }

    impl RramBackend for RecordingFailRram {
        fn read_raw(&self, addr: u32, out: &mut [u8]) -> Result<(), RramError> {
            self.inner.read_raw(addr, out)
        }
        fn write_word32_raw(
            &mut self,
            page_addr: u32,
            data: &[u8; RRAM_WORD_SIZE],
        ) -> Result<(), RramError> {
            let n = self.writes_seen.get() + 1;
            self.writes_seen.set(n);
            self.written_addrs.borrow_mut().push(page_addr);
            if n == self.fail_on_write_n {
                return Err(RramError::HardwareFault);
            }
            self.inner.write_word32_raw(page_addr, data)
        }
    }

    // 1. Healthy provision commits words 1, 2, 3, 4 first and word 0 ("BKV1" magic) strictly LAST!
    let backend_ok = RecordingFailRram {
        inner: SimRram::new_bao1x_vault(),
        written_addrs: RefCell::new(Vec::new()),
        fail_on_write_n: 0,
        writes_seen: core::cell::Cell::new(0),
    };
    let mut kv_ok = KeyVaultMMode::new(backend_ok);
    kv_ok.provision(KeyVaultSlot::TlsLeaf, &[0x33u8; 32]).unwrap();
    let order = kv_ok.region().backend().written_addrs.borrow().clone();
    assert_eq!(
        order,
        vec![
            KEYVAULT_BASE_ADDR + 32,
            KEYVAULT_BASE_ADDR + 64,
            KEYVAULT_BASE_ADDR + 96,
            KEYVAULT_BASE_ADDR + 128,
            KEYVAULT_BASE_ADDR,
        ]
    );

    // 2. Mid-write failure on 3rd word (word 3) must wipe already-written words 1, 2, 3 back to 0!
    let backend_fail = RecordingFailRram {
        inner: SimRram::new_bao1x_vault(),
        written_addrs: RefCell::new(Vec::new()),
        fail_on_write_n: 3,
        writes_seen: core::cell::Cell::new(0),
    };
    let mut kv_fail = KeyVaultMMode::new(backend_fail);
    assert_eq!(
        kv_fail.provision(KeyVaultSlot::TlsLeaf, &[0x44u8; 32]),
        Err(KeyVaultError::Hardware(RramError::HardwareFault))
    );
    let mut slot_bytes = [0xFFu8; BKV1_RRAM_SPAN];
    kv_fail.region().read_bytes(0, &mut slot_bytes).unwrap();
    assert!(
        slot_bytes.iter().all(|&b| b == 0),
        "mid-write error must wipe all previously written secret words"
    );
    assert_eq!(kv_fail.status(KeyVaultSlot::TlsLeaf).unwrap(), KeyVaultStatus::Empty);
}

#[test]
fn rram_write_word32_handles_readback_error_on_retry_cleanly() {
    struct FailOnNthRead {
        inner: SimRram,
        reads_seen: core::cell::Cell<usize>,
        fail_on_read: usize,
    }

    impl RramBackend for FailOnNthRead {
        fn read_raw(&self, addr: u32, out: &mut [u8]) -> Result<(), RramError> {
            let n = self.reads_seen.get() + 1;
            self.reads_seen.set(n);
            self.inner.read_raw(addr, out)?;
            if n == self.fail_on_read {
                return Err(RramError::HardwareFault);
            }
            Ok(())
        }

        fn write_word32_raw(
            &mut self,
            page_addr: u32,
            data: &[u8; RRAM_WORD_SIZE],
        ) -> Result<(), RramError> {
            self.inner.write_word32_raw(page_addr, data)
        }
    }

    // Read 1 = wear-skip check (`existing`), Read 2 = attempt 0 verify (corrupted -> retry),
    // Read 3 = attempt 1 verify -> injects HardwareFault after populating `verify_buf`.
    let mut sim = SimRram::new_bao1x_vault();
    sim.inject_verify_failures = 1;
    let backend = FailOnNthRead {
        inner: sim,
        reads_seen: core::cell::Cell::new(0),
        fail_on_read: 3,
    };
    let mut region =
        RramRegion::<PART_ACME_AB_BASE, PART_ACME_AB_LEN, FailOnNthRead>::new_user_data(backend);
    assert_eq!(
        region.write_word32(0, &[0x77u8; 32]),
        Err(RramError::HardwareFault)
    );
    assert_eq!(region.backend().reads_seen.get(), 3);
}

#[test]
fn keyvault_ssh_host_slot_persists_at_0x603d_9200_independently_of_tls_and_acme() {
    let sim = SimRram::new_bao1x_vault();
    let mut kv = KeyVaultMMode::new(sim);

    assert_eq!(KeyVaultSlot::TlsLeaf.offset(), 0x000);
    assert_eq!(KeyVaultSlot::AcmeAccount.offset(), 0x100);
    assert_eq!(KeyVaultSlot::SshHost.offset(), 0x200);
    assert_eq!(KEYVAULT_BASE_ADDR + KeyVaultSlot::SshHost.offset() as u32, 0x603D_9200);

    let tls_sk = [0x31u8; 32];
    let acme_sk = [0x51u8; 32];
    let ssh_sk = [0x71u8; 32];

    let tls_pub = kv.provision(KeyVaultSlot::TlsLeaf, &tls_sk).unwrap();
    let acme_pub = kv.provision(KeyVaultSlot::AcmeAccount, &acme_sk).unwrap();
    let ssh_pub = kv.provision(KeyVaultSlot::SshHost, &ssh_sk).unwrap();

    // Verify exact "BKV1" wire layout at 0x603D_9200 (offset +0x200 in Key-Vault page).
    let mut raw_ssh = [0u8; BKV1_RECORD_LEN];
    kv.region().read_bytes(0x200, &mut raw_ssh).unwrap();
    assert_eq!(&raw_ssh[0..4], b"BKV1");
    assert_eq!(u32::from_le_bytes(raw_ssh[4..8].try_into().unwrap()), BKV1_CURVE_P256);
    assert_eq!(&raw_ssh[8..40], &ssh_sk);
    assert_eq!(&raw_ssh[40..104], &ssh_pub[1..65]);
    let expected_sum: [u8; 32] = Sha256::digest(&raw_ssh[0..104]).into();
    assert_eq!(&raw_ssh[104..136], &expected_sum);

    // Cold-reboot simulation: clone backing SimRram and mount fresh KeyVaultMMode.
    let rebooted_sim = kv.region().backend().clone();
    let mut kv_reboot = KeyVaultMMode::new(rebooted_sim);
    assert_eq!(kv_reboot.public_key_sec1(KeyVaultSlot::TlsLeaf).unwrap(), tls_pub);
    assert_eq!(kv_reboot.public_key_sec1(KeyVaultSlot::AcmeAccount).unwrap(), acme_pub);
    assert_eq!(kv_reboot.public_key_sec1(KeyVaultSlot::SshHost).unwrap(), ssh_pub);

    let (st, loaded_ssh) = kv_reboot.load_for_bio_signer(KeyVaultSlot::SshHost).unwrap();
    assert_eq!(st, KeyVaultStatus::Ready);
    assert_eq!(*loaded_ssh.unwrap(), ssh_sk);

    // Sign SSH exchange hash H with SshHost slot; verifies against ssh_pub only.
    let ssh_exchange_hash: [u8; 32] = Sha256::digest(b"ssh-kex-exchange-hash-H").into();
    let sig = kv_reboot.sign_hash(KeyVaultSlot::SshHost, &ssh_exchange_hash, None).unwrap();
    assert!(is_low_s(&sig));
    assert!(SwP256Signer::<1>::verify_with_sec1(&ssh_pub, &ssh_exchange_hash, &sig));
    assert!(!SwP256Signer::<1>::verify_with_sec1(&tls_pub, &ssh_exchange_hash, &sig));
    assert!(!SwP256Signer::<1>::verify_with_sec1(&acme_pub, &ssh_exchange_hash, &sig));

    // Corrupting 1 bit in SshHost (+0x200) marks ONLY SshHost Corrupt; TlsLeaf & AcmeAccount stay Ready!
    let ssh_abs_off = (KEYVAULT_BASE_ADDR + 0x200 - USER_DATA_MIN_ADDR) as usize;
    kv_reboot.region_mut().backend_mut().as_mut_slice()[ssh_abs_off + 16] ^= 0x80;
    assert_eq!(kv_reboot.status(KeyVaultSlot::SshHost).unwrap(), KeyVaultStatus::Corrupt);
    assert_eq!(kv_reboot.status(KeyVaultSlot::TlsLeaf).unwrap(), KeyVaultStatus::Ready);
    assert_eq!(kv_reboot.status(KeyVaultSlot::AcmeAccount).unwrap(), KeyVaultStatus::Ready);

    // Destroy SshHost -> Ready slots remain completely intact!
    kv_reboot.destroy(KeyVaultSlot::SshHost, KEYVAULT_DESTROY_MAGIC).unwrap();
    assert_eq!(kv_reboot.status(KeyVaultSlot::SshHost).unwrap(), KeyVaultStatus::Empty);
    assert_eq!(kv_reboot.public_key_sec1(KeyVaultSlot::TlsLeaf).unwrap(), tls_pub);
    assert_eq!(kv_reboot.public_key_sec1(KeyVaultSlot::AcmeAccount).unwrap(), acme_pub);
}
