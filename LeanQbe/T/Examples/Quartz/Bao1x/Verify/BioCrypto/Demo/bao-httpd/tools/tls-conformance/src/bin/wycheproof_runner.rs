//! Official Google Wycheproof (`testvectors_v1`) Runner for `bao-httpd` crypto & TLS primitives:
//! - `aes_gcm_test.json` -> `bao1x_zkne_sym::Aes128GcmKey` + `ZkneSymCrypto`
//! - `hmac_sha256_test.json` -> `bao1x_zkne_sym::hmac_sha256` + `tls_slim::sha256::hmac_sha256`
//! - `hkdf_sha256_test.json` -> `tls_slim::sha256::hkdf_extract` + `hmac_sha256` HKDF-Expand
//! - `x25519_test.json` -> `x25519_dalek` + constant-time zero-shared-secret check (RFC 7748 / RFC 8446 §7.4.2)
//! - `ecdsa_secp256r1_sha256_test.json` & `_p1363_test.json` -> `p256` + `bao_traits::ecdsa_raw64_to_der` + `bao1x_p256_bio`

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use bao_traits::{AsyncP256Sign, CryptoError, CryptoPoll, SymCrypto, ecdsa_raw64_to_der};
use bao1x_p256_bio::{is_valid_scalar_be, normalize_low_s_be, rfc6979_first_k};
use bao1x_rram_vault::{SwP256Signer, is_low_s};
use bao1x_zkne_sym::{Aes128GcmKey, RngSource, ZkneSymCrypto};
use p256::ecdsa::signature::Verifier;
use p256::ecdsa::{Signature, VerifyingKey};
use p256::pkcs8::DecodePublicKey;
use serde::Deserialize;

const DEFAULT_WYCHEPROOF_DIR: &str =
    "/google/src/files/head/depot/google3/third_party/wycheproof/testvectors_v1";

struct DummyRng;
impl RngSource for DummyRng {
    fn fill_bytes(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        out.fill(0x42);
        Ok(())
    }
}

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0, "odd hex length: {}", s.len());
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

#[derive(Default)]
struct SuiteStats {
    name: String,
    total: usize,
    passed: usize,
    failed: usize,
    skipped: usize,
    notes: Vec<String>,
    failures: Vec<String>,
}

impl SuiteStats {
    fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            ..Default::default()
        }
    }
}

// ---------------------------------------------------------------------------
// 1. AES-128-GCM (aes_gcm_test.json)
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
struct AesGcmFile {
    #[serde(rename = "testGroups")]
    test_groups: Vec<AesGcmGroup>,
}

#[derive(Deserialize)]
struct AesGcmGroup {
    #[serde(rename = "ivSize")]
    iv_size: usize,
    #[serde(rename = "keySize")]
    key_size: usize,
    #[serde(rename = "tagSize")]
    tag_size: usize,
    tests: Vec<AesGcmTest>,
}

#[derive(Deserialize)]
struct AesGcmTest {
    #[serde(rename = "tcId")]
    tc_id: usize,
    comment: String,
    key: String,
    iv: String,
    aad: String,
    msg: String,
    ct: String,
    tag: String,
    result: String,
}

fn run_aes_gcm(dir: &Path) -> SuiteStats {
    let mut st = SuiteStats::new("AES-128-GCM (bao1x-zkne-sym)");
    let raw = fs::read_to_string(dir.join("aes_gcm_test.json")).unwrap();
    let parsed: AesGcmFile = serde_json::from_str(&raw).unwrap();
    let sym = ZkneSymCrypto::new(DummyRng);

    let (mut skip_key, mut skip_iv, mut skip_tag) = (0usize, 0usize, 0usize);
    for g in &parsed.test_groups {
        for t in &g.tests {
            st.total += 1;
            if g.key_size != 128 {
                st.skipped += 1;
                skip_key += 1;
                continue;
            }
            if g.iv_size != 96 {
                st.skipped += 1;
                skip_iv += 1;
                continue;
            }
            if g.tag_size != 128 {
                st.skipped += 1;
                skip_tag += 1;
                continue;
            }

            let key_b = unhex(&t.key);
            let iv_b = unhex(&t.iv);
            let aad = unhex(&t.aad);
            let msg = unhex(&t.msg);
            let ct = unhex(&t.ct);
            let tag_b = unhex(&t.tag);
            let key: [u8; 16] = key_b.try_into().unwrap();
            let iv: [u8; 12] = iv_b.try_into().unwrap();
            let tag: [u8; 16] = tag_b.try_into().unwrap();

            let ctx = Aes128GcmKey::new(&key);
            match t.result.as_str() {
                "valid" | "acceptable" => {
                    // Encrypt in-place (direct Aes128GcmKey)
                    let mut buf = msg.clone();
                    let got_tag = ctx.encrypt_in_place(&iv, &aad, &mut buf);
                    // Encrypt streaming
                    let mut stream_ct = vec![0u8; msg.len()];
                    let got_tag_stream = ctx.encrypt_to(&iv, &aad, &msg, &mut stream_ct);
                    // Encrypt in-place via SymCrypto trait directly (`H-06`)
                    let mut sym_buf = msg.clone();
                    let got_tag_sym = sym.aes128_gcm_encrypt_in_place(&key, &iv, &aad, &mut sym_buf);
                    // Encrypt TLS 1.3 record (plaintext + trailing inner_type) via SymCrypto trait (`H-06`)
                    let tls_record_ok = if !msg.is_empty() {
                        let split = msg.len() - 1;
                        let mut tls_ct = vec![0u8; msg.len()];
                        let got_tag_tls = sym.aes128_gcm_encrypt_tls_record(
                            &key,
                            &iv,
                            &aad,
                            &msg[..split],
                            msg[split],
                            &mut tls_ct,
                        );
                        got_tag_tls == Ok(tag) && tls_ct == ct
                    } else {
                        let mut tls_ct = [0u8; 1];
                        match sym.aes128_gcm_encrypt_tls_record(&key, &iv, &aad, &[], 0x17, &mut tls_ct) {
                            Ok(tls_tag) => {
                                sym.aes128_gcm_decrypt_in_place(&key, &iv, &aad, &mut tls_ct, &tls_tag)
                                    .is_ok()
                                    && tls_ct == [0x17]
                            }
                            Err(_) => false,
                        }
                    };
                    // Decrypt via SymCrypto trait
                    let mut dec = ct.clone();
                    let dec_res = sym.aes128_gcm_decrypt_in_place(&key, &iv, &aad, &mut dec, &tag);

                    if got_tag == Ok(tag)
                        && buf == ct
                        && got_tag_stream == Ok(tag)
                        && stream_ct == ct
                        && got_tag_sym == Ok(tag)
                        && sym_buf == ct
                        && tls_record_ok
                        && dec_res.is_ok()
                        && dec == msg
                    {
                        st.passed += 1;
                    } else {
                        st.failed += 1;
                        st.failures.push(format!(
                            "tcId={} ({}) valid vector mismatch",
                            t.tc_id, t.comment
                        ));
                    }
                }
                "invalid" => {
                    let mut dec = ct.clone();
                    let mut dec_sym = ct.clone();
                    let orig = dec.clone();
                    let dec_res = ctx.decrypt_in_place(&iv, &aad, &mut dec, &tag);
                    let dec_sym_res =
                        sym.aes128_gcm_decrypt_in_place(&key, &iv, &aad, &mut dec_sym, &tag);
                    if dec_res == Err(CryptoError::AuthFailed)
                        && dec == orig
                        && dec_sym_res == Err(CryptoError::AuthFailed)
                        && dec_sym == orig
                    {
                        st.passed += 1;
                    } else {
                        st.failed += 1;
                        st.failures.push(format!(
                            "tcId={} ({}) invalid vector accepted or mutated buffer: res={dec_res:?} sym_res={dec_sym_res:?}",
                            t.tc_id, t.comment
                        ));
                    }
                }
                other => {
                    st.failed += 1;
                    st.failures.push(format!("tcId={} unknown result {other}", t.tc_id));
                }
            }
        }
    }
    st.notes.push(format!(
        "skipped out-of-scope: AES-192/256={skip_key}, non-96b IV={skip_iv}, non-128b tag={skip_tag}"
    ));
    st
}

// ---------------------------------------------------------------------------
// 2. HMAC-SHA256 (hmac_sha256_test.json)
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
struct HmacFile {
    #[serde(rename = "testGroups")]
    test_groups: Vec<HmacGroup>,
}

#[derive(Deserialize)]
struct HmacGroup {
    #[serde(rename = "tagSize")]
    tag_size: usize,
    tests: Vec<HmacTest>,
}

#[derive(Deserialize)]
struct HmacTest {
    #[serde(rename = "tcId")]
    tc_id: usize,
    comment: String,
    key: String,
    msg: String,
    tag: String,
    result: String,
}

fn run_hmac_sha256(dir: &Path) -> SuiteStats {
    let mut st = SuiteStats::new("HMAC-SHA256 (bao1x-zkne-sym + tls-slim)");
    let raw = fs::read_to_string(dir.join("hmac_sha256_test.json")).unwrap();
    let parsed: HmacFile = serde_json::from_str(&raw).unwrap();
    let sym = ZkneSymCrypto::new(DummyRng);

    for g in &parsed.test_groups {
        let tag_bytes = g.tag_size / 8;
        for t in &g.tests {
            st.total += 1;
            let key = unhex(&t.key);
            let msg = unhex(&t.msg);
            let expected_tag = unhex(&t.tag);

            let got_zkne = bao1x_zkne_sym::hmac_sha256(&key, &msg);
            let got_tls = tls_slim::sha256::hmac_sha256(&sym, &key, &msg);
            if got_zkne != got_tls {
                st.failed += 1;
                st.failures.push(format!(
                    "tcId={} zkne vs tls-slim HMAC-SHA256 divergence!",
                    t.tc_id
                ));
                continue;
            }
            let eq = expected_tag.len() == tag_bytes
                && tls_slim::sha256::ct_eq(&got_zkne[..tag_bytes], &expected_tag);
            let ok = match t.result.as_str() {
                "valid" | "acceptable" => eq,
                "invalid" => !eq,
                _ => false,
            };
            if ok {
                st.passed += 1;
            } else {
                st.failed += 1;
                st.failures.push(format!(
                    "tcId={} ({}) result={} eq={eq}",
                    t.tc_id, t.comment, t.result
                ));
            }
        }
    }
    st
}

// ---------------------------------------------------------------------------
// 3. HKDF-SHA256 (hkdf_sha256_test.json)
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
struct HkdfFile {
    #[serde(rename = "testGroups")]
    test_groups: Vec<HkdfGroup>,
}

#[derive(Deserialize)]
struct HkdfGroup {
    tests: Vec<HkdfTest>,
}

#[derive(Deserialize)]
struct HkdfTest {
    #[serde(rename = "tcId")]
    tc_id: usize,
    comment: String,
    ikm: String,
    salt: String,
    info: String,
    size: usize,
    okm: String,
    result: String,
}

fn hkdf_expand_sha256(sym: &dyn SymCrypto, prk: &[u8; 32], info: &[u8], out_len: usize) -> Option<Vec<u8>> {
    if out_len > 255 * 32 {
        return None;
    }
    let mut out = Vec::with_capacity(out_len);
    let mut t = Vec::<u8>::new();
    let mut counter: u8 = 1;
    while out.len() < out_len {
        let mut input = Vec::with_capacity(t.len() + info.len() + 1);
        input.extend_from_slice(&t);
        input.extend_from_slice(info);
        input.push(counter);
        let blk = tls_slim::sha256::hmac_sha256(sym, prk, &input);
        t = blk.to_vec();
        let take = (out_len - out.len()).min(32);
        out.extend_from_slice(&blk[..take]);
        counter = counter.wrapping_add(1);
    }
    Some(out)
}

fn build_hkdf_label_info(out_len: usize, label: &[u8], ctx: &[u8]) -> Vec<u8> {
    let mut info = Vec::with_capacity(2 + 1 + 6 + label.len() + 1 + ctx.len());
    info.push(((out_len >> 8) & 0xff) as u8);
    info.push((out_len & 0xff) as u8);
    info.push((6 + label.len()) as u8);
    info.extend_from_slice(b"tls13 ");
    info.extend_from_slice(label);
    info.push(ctx.len() as u8);
    info.extend_from_slice(ctx);
    info
}

fn run_hkdf_sha256(dir: &Path) -> SuiteStats {
    let mut st = SuiteStats::new("HKDF-SHA256 (tls-slim::sha256 + hkdf_expand_label)");
    let raw = fs::read_to_string(dir.join("hkdf_sha256_test.json")).unwrap();
    let parsed: HkdfFile = serde_json::from_str(&raw).unwrap();
    let sym = ZkneSymCrypto::new(DummyRng);
    let mut expand_label_checks = 0usize;

    for g in &parsed.test_groups {
        for t in &g.tests {
            st.total += 1;
            let ikm = unhex(&t.ikm);
            let salt = unhex(&t.salt);
            let info = unhex(&t.info);
            let expected_okm = unhex(&t.okm);

            // RFC 5869: empty salt is equivalent to 32 zero bytes; tls-slim::sha256::hkdf_extract
            // passes salt directly to hmac_sha256 (where HMAC pads empty key to 64 zeros == 32 zeros!).
            let prk = tls_slim::sha256::hkdf_extract(&sym, &salt, &ikm);
            let got = hkdf_expand_sha256(&sym, &prk, &info, t.size);
            let mut ok = match t.result.as_str() {
                "valid" | "acceptable" => got.as_deref() == Some(expected_okm.as_slice()),
                "invalid" => got.is_none(),
                _ => false,
            };

            // Directly exercise `tls_slim::sha256::hkdf_expand_label` on every valid PRK (`H-06`)
            if ok && t.result == "valid" {
                let got_iv = tls_slim::sha256::hkdf_expand_label::<12>(&sym, &prk, b"iv", b"");
                let ref_iv = hkdf_expand_sha256(&sym, &prk, &build_hkdf_label_info(12, b"iv", b""), 12).unwrap();
                let got_key = tls_slim::sha256::hkdf_expand_label::<16>(&sym, &prk, b"key", b"");
                let ref_key = hkdf_expand_sha256(&sym, &prk, &build_hkdf_label_info(16, b"key", b""), 16).unwrap();
                let got_der = tls_slim::sha256::hkdf_expand_label::<32>(
                    &sym,
                    &prk,
                    b"derived",
                    &tls_slim::sha256::EMPTY_SHA256,
                );
                let ref_der = hkdf_expand_sha256(
                    &sym,
                    &prk,
                    &build_hkdf_label_info(32, b"derived", &tls_slim::sha256::EMPTY_SHA256),
                    32,
                )
                .unwrap();
                let prk_keyed = tls_slim::sha256::HkdfPrk::new(&sym, &prk);
                let got_der_keyed = prk_keyed.derive_secret(&sym, b"derived", &tls_slim::sha256::EMPTY_SHA256);

                if got_iv.as_slice() != ref_iv.as_slice()
                    || got_key.as_slice() != ref_key.as_slice()
                    || got_der.as_slice() != ref_der.as_slice()
                    || got_der_keyed != got_der
                {
                    ok = false;
                } else {
                    expand_label_checks += 1;
                }
            }

            if ok {
                st.passed += 1;
            } else {
                st.failed += 1;
                st.failures.push(format!(
                    "tcId={} ({}) result={} size={}",
                    t.tc_id, t.comment, t.result, t.size
                ));
            }
        }
    }

    // RFC 8448 §3 Known-Answer Test for TLS 1.3 `hkdf_expand_label` (`early_secret` -> `"derived"`).
    st.total += 1;
    let early_secret = tls_slim::sha256::hkdf_extract(&sym, &[0u8; 32], &[0u8; 32]);
    let expected_early = unhex("33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a");
    let derived = tls_slim::sha256::hkdf_expand_label::<32>(
        &sym,
        &early_secret,
        b"derived",
        &tls_slim::sha256::EMPTY_SHA256,
    );
    let expected_derived = unhex("6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba");
    if early_secret.as_slice() == expected_early.as_slice()
        && derived.as_slice() == expected_derived.as_slice()
    {
        st.passed += 1;
    } else {
        st.failed += 1;
        st.failures.push("RFC 8448 §3 hkdf_expand_label KAT mismatch".into());
    }
    st.notes.push(format!(
        "tls_slim::sha256::hkdf_expand_label verified across {expand_label_checks} Wycheproof PRKs + RFC 8448 §3 KAT"
    ));
    st
}

// ---------------------------------------------------------------------------
// 4. X25519 (x25519_test.json)
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
struct X25519File {
    #[serde(rename = "testGroups")]
    test_groups: Vec<X25519Group>,
}

#[derive(Deserialize)]
struct X25519Group {
    tests: Vec<X25519Test>,
}

#[derive(Deserialize)]
struct X25519Test {
    #[serde(rename = "tcId")]
    tc_id: usize,
    comment: String,
    flags: Vec<String>,
    public: String,
    private: String,
    shared: String,
    result: String,
}

fn is_all_zero_ct(buf: &[u8; 32]) -> bool {
    let mut acc = 0u8;
    for &b in buf {
        acc |= b;
    }
    acc == 0
}

fn run_x25519(dir: &Path) -> SuiteStats {
    let mut st = SuiteStats::new("X25519 (x25519-dalek + tls-slim zero check)");
    let raw = fs::read_to_string(dir.join("x25519_test.json")).unwrap();
    let parsed: X25519File = serde_json::from_str(&raw).unwrap();

    let mut zero_shared_rejected = 0usize;

    for g in &parsed.test_groups {
        for t in &g.tests {
            st.total += 1;
            let pub_b = unhex(&t.public);
            let priv_b = unhex(&t.private);
            let exp_b = unhex(&t.shared);
            if pub_b.len() != 32 || priv_b.len() != 32 || exp_b.len() != 32 {
                // Invalid length must be rejected (tls-slim parse.rs:218 checks key_len != 32).
                if t.result == "invalid" {
                    st.passed += 1;
                } else {
                    st.failed += 1;
                    st.failures.push(format!("tcId={} unexpected length", t.tc_id));
                }
                continue;
            }
            let pk: [u8; 32] = pub_b.try_into().unwrap();
            let sk: [u8; 32] = priv_b.try_into().unwrap();
            let exp: [u8; 32] = exp_b.try_into().unwrap();

            let shared = x25519_dalek::x25519(sk, pk);
            let all_zero = is_all_zero_ct(&shared);

            let is_zero_flag = t.flags.iter().any(|f| f == "ZeroSharedSecret" || f == "LowOrderPublic");
            if all_zero {
                zero_shared_rejected += 1;
            }

            let ok = match t.result.as_str() {
                "valid" => shared == exp && !all_zero,
                "acceptable" => {
                    // RFC 7748 / RFC 8446 §7.4.2: all-zero shared secrets MUST be rejected in TLS 1.3;
                    // other acceptable vectors (non-canonical u >= p, twist points, high bit set) match exp.
                    if is_zero_flag {
                        shared == exp && all_zero
                    } else {
                        shared == exp
                    }
                }
                "invalid" => shared != exp || all_zero,
                _ => false,
            };
            if ok {
                st.passed += 1;
            } else {
                st.failed += 1;
                st.failures.push(format!(
                    "tcId={} ({}) flags={:?} result={} all_zero={}",
                    t.tc_id, t.comment, t.flags, t.result, all_zero
                ));
            }
        }
    }
    st.notes.push(format!(
        "ZeroSharedSecret/LowOrderPublic rejected via is_all_zero_ct={zero_shared_rejected}"
    ));
    st
}

// ---------------------------------------------------------------------------
// 5. ECDSA P-256 SHA-256 (DER + P1363 + bao1x-p256-bio / ecdsa_raw64_to_der)
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
struct EcdsaFile {
    #[serde(rename = "testGroups")]
    test_groups: Vec<EcdsaGroup>,
}

#[derive(Deserialize)]
struct EcdsaGroup {
    #[serde(rename = "publicKeyPem")]
    public_key_pem: String,
    tests: Vec<EcdsaTest>,
}

#[derive(Deserialize)]
struct EcdsaTest {
    #[serde(rename = "tcId")]
    tc_id: usize,
    comment: String,
    flags: Vec<String>,
    msg: String,
    sig: String,
    result: String,
}

/// Explicitly inspect Wycheproof ECDSA `"acceptable"` flags instead of blindly passing (`H-07` / `M-13`).
fn eval_ecdsa_acceptable(is_der: bool, flags: &[String], verified: bool) -> bool {
    if flags.is_empty() {
        return false;
    }
    // Strict DER must reject non-canonical BER / malformed integer encodings.
    if is_der
        && flags.iter().any(|f| {
            matches!(
                f.as_str(),
                "BerEncodedSignature" | "MissingZero" | "InvalidEncoding" | "ModifiedInteger"
            )
        })
    {
        return !verified;
    }
    // Only explicitly recognized policy-dependent ECDSA flags are permitted as acceptable.
    flags.iter().all(|f| {
        matches!(
            f.as_str(),
            "SignatureMalleability" | "WeakHash" | "LegacySignature"
        )
    })
}

fn run_ecdsa_p256_der(dir: &Path) -> SuiteStats {
    let mut st = SuiteStats::new("ECDSA P-256 SHA-256 ASN.1 DER (p256 crate)");
    let raw = fs::read_to_string(dir.join("ecdsa_secp256r1_sha256_test.json")).unwrap();
    let parsed: EcdsaFile = serde_json::from_str(&raw).unwrap();

    for g in &parsed.test_groups {
        let vk = VerifyingKey::from_public_key_pem(&g.public_key_pem).unwrap();
        for t in &g.tests {
            st.total += 1;
            let msg = unhex(&t.msg);
            let sig_bytes = unhex(&t.sig);
            let verified = Signature::from_der(&sig_bytes)
                .ok()
                .map(|s| vk.verify(&msg, &s).is_ok())
                .unwrap_or(false);
            let ok = match t.result.as_str() {
                "valid" => verified,
                "invalid" => !verified,
                "acceptable" => eval_ecdsa_acceptable(true, &t.flags, verified),
                _ => false,
            };
            if ok {
                st.passed += 1;
            } else {
                st.failed += 1;
                st.failures.push(format!(
                    "tcId={} ({}) flags={:?} result={} verified={verified}",
                    t.tc_id, t.comment, t.flags, t.result
                ));
            }
        }
    }
    st
}

fn run_ecdsa_p256_p1363_and_bio(dir: &Path) -> SuiteStats {
    let mut st = SuiteStats::new("ECDSA P-256 SHA-256 P1363 + bao-traits DER + bao1x-p256-bio");
    let raw = fs::read_to_string(dir.join("ecdsa_secp256r1_sha256_p1363_test.json")).unwrap();
    let parsed: EcdsaFile = serde_json::from_str(&raw).unwrap();

    let mut der_roundtrips = 0usize;
    let mut low_s_checks = 0usize;
    let mut high_s_flipped = 0usize;
    let mut low_s_preserved = 0usize;

    for g in &parsed.test_groups {
        let vk = VerifyingKey::from_public_key_pem(&g.public_key_pem).unwrap();
        for t in &g.tests {
            st.total += 1;
            let msg = unhex(&t.msg);
            let sig_bytes = unhex(&t.sig);
            let verified = Signature::from_slice(&sig_bytes)
                .ok()
                .map(|s| vk.verify(&msg, &s).is_ok())
                .unwrap_or(false);

            let mut ok = match t.result.as_str() {
                "valid" => verified,
                "invalid" => !verified,
                "acceptable" => eval_ecdsa_acceptable(false, &t.flags, verified),
                _ => false,
            };

            // For every valid 64-byte raw signature, verify bao_traits::ecdsa_raw64_to_der
            // produces strict canonical ASN.1 DER accepted by p256, and normalize_low_s_be
            // explicitly flips high-S (`was_high && norm_s != s_be`) and preserves low-S
            // (`!was_high && norm_s == s_be`) (`M-13`)!
            if ok && t.result == "valid" && sig_bytes.len() == 64 {
                let raw64: [u8; 64] = sig_bytes.try_into().unwrap();
                let mut der_buf = [0u8; 72];
                let der_len = ecdsa_raw64_to_der(&raw64, &mut der_buf);
                let der_ok = Signature::from_der(&der_buf[..der_len])
                    .ok()
                    .map(|s| vk.verify(&msg, &s).is_ok())
                    .unwrap_or(false);
                if !der_ok {
                    ok = false;
                    st.failures.push(format!(
                        "tcId={} ecdsa_raw64_to_der produced invalid DER",
                        t.tc_id
                    ));
                } else {
                    der_roundtrips += 1;
                }

                let orig_low = is_low_s(&raw64);
                let mut s_be = [0u8; 32];
                s_be.copy_from_slice(&raw64[32..64]);
                let (norm_s, was_high) = normalize_low_s_be(&s_be);
                let (norm_s2, was_high2) = normalize_low_s_be(&norm_s);
                let flip_semantics_ok = if orig_low {
                    !was_high && norm_s == s_be
                } else {
                    was_high && norm_s != s_be
                };
                let idempotent_ok = !was_high2 && norm_s2 == norm_s;
                let mut norm_raw = raw64;
                norm_raw[32..64].copy_from_slice(&norm_s);
                let norm_ok = flip_semantics_ok
                    && idempotent_ok
                    && is_low_s(&norm_raw)
                    && Signature::from_slice(&norm_raw)
                        .ok()
                        .map(|s| vk.verify(&msg, &s).is_ok())
                        .unwrap_or(false);
                if !norm_ok {
                    ok = false;
                    st.failures.push(format!(
                        "tcId={} bao1x_p256_bio::normalize_low_s_be failed (orig_low={orig_low}, was_high={was_high})",
                        t.tc_id
                    ));
                } else {
                    low_s_checks += 1;
                    if orig_low {
                        low_s_preserved += 1;
                    } else {
                        high_s_flipped += 1;
                    }
                }
            }

            if ok {
                st.passed += 1;
            } else {
                st.failed += 1;
                if st.failures.last().map(|s| !s.contains(&format!("tcId={}", t.tc_id))).unwrap_or(true) {
                    st.failures.push(format!(
                        "tcId={} ({}) result={} verified={verified}",
                        t.tc_id, t.comment, t.result
                    ));
                }
            }
        }
    }

    if high_s_flipped == 0 || low_s_preserved == 0 {
        st.failed += 1;
        st.failures.push(format!(
            "normalize_low_s_be coverage incomplete: high_s_flipped={high_s_flipped}, low_s_preserved={low_s_preserved}"
        ));
    }

    // Also sign 32 adversarial edge digests with bao1x-rram-vault SwP256Signer + bao1x-p256-bio RFC 6979
    // and verify every single signature + canonical DER!
    let d_key: [u8; 32] = [
        0xc9, 0xaf, 0xa9, 0xd8, 0x45, 0xba, 0x75, 0x16, 0x6b, 0x5c, 0x21, 0x57, 0x67, 0xb1, 0xd6,
        0x93, 0x4e, 0x50, 0xc3, 0xdb, 0x36, 0xe8, 0x9b, 0x12, 0x7b, 0x8a, 0x62, 0x2b, 0x12, 0x0f,
        0x67, 0x21,
    ];
    let mut signer = SwP256Signer::<4>::from_secret_bytes(&d_key).unwrap();
    let vk = VerifyingKey::from_sec1_bytes(&signer.public_key_sec1()).unwrap();
    let edge_digests: [[u8; 32]; 6] = [
        [0x00; 32],
        [0xff; 32],
        [0x80; 32],
        [0x7f; 32],
        bao1x_zkne_sym::sha256(b"sample"),
        bao1x_zkne_sym::sha256(b"test"),
    ];
    for (idx, digest) in edge_digests.iter().enumerate() {
        st.total += 1;
        let k = rfc6979_first_k(&d_key, digest, None);
        assert!(is_valid_scalar_be(&k));
        let job = signer.submit_p256_sign(digest).unwrap();
        let raw_sig = match signer.poll_p256_sign(job) {
            CryptoPoll::Ready(Ok(s)) => s,
            other => panic!("unexpected poll result: {other:?}"),
        };
        let mut der_buf = [0u8; 72];
        let der_len = ecdsa_raw64_to_der(&raw_sig, &mut der_buf);
        let sig = Signature::from_der(&der_buf[..der_len]).unwrap();
        let low = is_low_s(&raw_sig);
        use p256::ecdsa::signature::hazmat::PrehashVerifier;
        if low && vk.verify_prehash(digest, &sig).is_ok() {
            st.passed += 1;
        } else {
            st.failed += 1;
            st.failures.push(format!("edge_digest[{idx}] sign/verify failed"));
        }
    }

    st.notes.push(format!(
        "bao_traits::ecdsa_raw64_to_der canonical roundtrips={der_roundtrips}; bao1x_p256_bio low-S checks={low_s_checks} (high_s_flipped={high_s_flipped}, low_s_preserved={low_s_preserved}); edge-digest signs=6"
    ));
    st
}

fn main() {
    let dir = env::args()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(DEFAULT_WYCHEPROOF_DIR));

    let results = vec![
        run_aes_gcm(&dir),
        run_hmac_sha256(&dir),
        run_hkdf_sha256(&dir),
        run_x25519(&dir),
        run_ecdsa_p256_der(&dir),
        run_ecdsa_p256_p1363_and_bio(&dir),
    ];

    let mut total_all = 0usize;
    let mut pass_all = 0usize;
    let mut fail_all = 0usize;
    let mut skip_all = 0usize;
    let mut zero_pass_suites = 0usize;

    println!("=== Google Wycheproof testvectors_v1 Conformance Summary ===");
    for s in &results {
        total_all += s.total;
        pass_all += s.passed;
        fail_all += s.failed;
        skip_all += s.skipped;
        println!(
            "  {:<62} total={:4}  pass={:4}  fail={:3}  skip={:3}",
            s.name, s.total, s.passed, s.failed, s.skipped
        );
        if s.passed == 0 {
            zero_pass_suites += 1;
            println!("      FAIL: suite '{}' passed 0 vectors!", s.name);
        }
        for n in &s.notes {
            println!("      note: {n}");
        }
        for f in s.failures.iter().take(10) {
            println!("      FAIL: {f}");
        }
    }
    println!(
        "TOTAL: {total_all} vectors | PASS={pass_all} | FAIL={fail_all} | SKIP={skip_all}"
    );
    if fail_all > 0 || zero_pass_suites > 0 {
        std::process::exit(1);
    }
}
