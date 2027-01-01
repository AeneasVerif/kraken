//! Live OpenSSL 3.6.5 ML-DSA-44, OpenSSH 10.6 `ssh-mldsa44-ed25519`, and FIPS 204
//! negative edge-case integration tests for `ssh-mldsa44`.

use ssh_mldsa44::{
    COMPOSITE_LABEL, MLDSA44_PK_LEN, MLDSA44_SIG_LEN, build_composite_m_prime, verify_mldsa44,
    verify_openssh_mldsa44_half,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ssh_mldsa44_test_{}_{}_{}",
            std::process::id(),
            id,
            tag
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Generates an OpenSSL 3.6.5 ML-DSA-44 keypair and returns `(sk_pem_path, raw_pk[1312])`.
fn openssl_gen_mldsa44(dir: &Path) -> (PathBuf, [u8; MLDSA44_PK_LEN]) {
    let sk_path = dir.join("mldsa44.pem");
    let pk_der_path = dir.join("mldsa44_pk.der");

    let st = Command::new("openssl")
        .args(["genpkey", "-algorithm", "ML-DSA-44", "-out"])
        .arg(&sk_path)
        .status()
        .expect("run openssl genpkey");
    assert!(st.success(), "openssl genpkey ML-DSA-44 failed");

    let st = Command::new("openssl")
        .args(["pkey", "-in"])
        .arg(&sk_path)
        .args(["-pubout", "-outform", "DER", "-out"])
        .arg(&pk_der_path)
        .status()
        .expect("run openssl pkey -pubout");
    assert!(st.success(), "openssl pkey -pubout failed");

    let der = fs::read(&pk_der_path).expect("read pk.der");
    assert!(
        der.len() > MLDSA44_PK_LEN,
        "unexpected SPKI DER len {}",
        der.len()
    );
    let mut pk = [0u8; MLDSA44_PK_LEN];
    pk.copy_from_slice(&der[der.len() - MLDSA44_PK_LEN..]);
    (sk_path, pk)
}

/// Signs `msg` with OpenSSL 3.6.5 ML-DSA-44 using optional `ctx` (raw hex context string).
fn openssl_sign_mldsa44(
    dir: &Path,
    sk_path: &Path,
    msg: &[u8],
    ctx: &[u8],
) -> [u8; MLDSA44_SIG_LEN] {
    let msg_path = dir.join("msg.bin");
    let sig_path = dir.join("sig.bin");
    fs::write(&msg_path, msg).expect("write msg");

    let mut cmd = Command::new("openssl");
    cmd.args(["pkeyutl", "-sign", "-inkey"])
        .arg(sk_path)
        .arg("-in")
        .arg(&msg_path)
        .arg("-out")
        .arg(&sig_path)
        .arg("-rawin");
    if !ctx.is_empty() {
        let hex_ctx: String = ctx.iter().map(|b| format!("{b:02x}")).collect();
        cmd.args(["-pkeyopt", &format!("hexcontext-string:{hex_ctx}")]);
    }
    let out = cmd.output().expect("run openssl pkeyutl -sign");
    assert!(
        out.status.success(),
        "openssl sign failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let sig_bytes = fs::read(&sig_path).expect("read sig");
    assert_eq!(sig_bytes.len(), MLDSA44_SIG_LEN);
    let mut sig = [0u8; MLDSA44_SIG_LEN];
    sig.copy_from_slice(&sig_bytes);
    sig
}

/// Computes SHA-512 using `/usr/bin/openssl dgst -sha512 -binary`.
fn openssl_sha512(dir: &Path, data: &[u8]) -> [u8; 64] {
    let in_path = dir.join("sha512_in.bin");
    fs::write(&in_path, data).expect("write sha512 input");
    let out = Command::new("openssl")
        .args(["dgst", "-sha512", "-binary"])
        .arg(&in_path)
        .output()
        .expect("run openssl dgst -sha512");
    assert!(out.status.success());
    assert_eq!(out.stdout.len(), 64);
    let mut digest = [0u8; 64];
    digest.copy_from_slice(&out.stdout);
    digest
}

fn decode_base64(input: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let mut buf = 0u32;
    let mut bits = 0u32;
    for b in input.bytes() {
        let val = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            b'=' | b'\n' | b'\r' | b' ' | b'\t' => continue,
            other => panic!("unexpected base64 byte {other}"),
        };
        buf = (buf << 6) | (val as u32);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((buf >> bits) as u8);
        }
    }
    out
}

fn read_ssh_string<'a>(buf: &'a [u8], off: &mut usize) -> &'a [u8] {
    let len = u32::from_be_bytes(buf[*off..*off + 4].try_into().unwrap()) as usize;
    *off += 4;
    let s = &buf[*off..*off + len];
    *off += len;
    s
}

fn push_ssh_string(out: &mut Vec<u8>, s: &[u8]) {
    out.extend_from_slice(&(s.len() as u32).to_be_bytes());
    out.extend_from_slice(s);
}

/// Encodes one 18-bit LE `z` coefficient at `poly_idx`, `coeff_idx` inside `sig`.
fn set_z_coeff(sig: &mut [u8; MLDSA44_SIG_LEN], poly_idx: usize, coeff_idx: usize, val: i32) {
    let raw = (131_072 - val) as u32;
    assert!(raw < (1 << 18));
    let blk = coeff_idx / 4;
    let lane = coeff_idx % 4;
    let base = 32 + poly_idx * 576 + blk * 9;
    let mut bits = 0u128;
    for i in 0..9 {
        bits |= (sig[base + i] as u128) << (8 * i);
    }
    let shift = lane * 18;
    bits &= !(((1u128 << 18) - 1) << shift);
    bits |= (raw as u128) << shift;
    for i in 0..9 {
        sig[base + i] = ((bits >> (8 * i)) & 0xFF) as u8;
    }
}

#[test]
fn openssl_mldsa44_empty_ctx_and_tamper_rejection() {
    let tmp = TempDir::new("openssl_empty_ctx");
    let (sk_path, pk) = openssl_gen_mldsa44(tmp.path());

    for msg in [
        b"a".as_slice(),
        b"bao-httpd ML-DSA-44 verification test",
        &vec![0x5Au8; 1024],
    ] {
        let sig = openssl_sign_mldsa44(tmp.path(), &sk_path, msg, b"");
        assert!(
            verify_mldsa44(&pk, b"", msg, &sig).is_ok(),
            "valid OpenSSL ML-DSA-44 signature (empty ctx) must verify"
        );

        // 1-bit tamper on pk (rho and t1)
        for idx in [0usize, 31, 32, MLDSA44_PK_LEN - 1] {
            let mut bad_pk = pk;
            bad_pk[idx] ^= 0x01;
            assert!(verify_mldsa44(&bad_pk, b"", msg, &sig).is_err());
        }

        // 1-bit tamper on sig (c_tilde, z, and h)
        for idx in [0usize, 31, 32, 1200, 2335, 2419] {
            let mut bad_sig = sig;
            bad_sig[idx] ^= 0x01;
            assert!(verify_mldsa44(&pk, b"", msg, &bad_sig).is_err());
        }

        // 1-bit tamper on msg
        if !msg.is_empty() {
            let mut bad_msg = msg.to_vec();
            bad_msg[0] ^= 0x01;
            assert!(verify_mldsa44(&pk, b"", &bad_msg, &sig).is_err());
        }

        // Wrong context
        assert!(verify_mldsa44(&pk, b"x", msg, &sig).is_err());
    }
}

#[test]
fn openssl_mldsa44_composite_ctx_and_max_ctx_len() {
    let tmp = TempDir::new("openssl_ctx");
    let (sk_path, pk) = openssl_gen_mldsa44(tmp.path());
    let msg = b"CompositeAlgorithmSignatures2025 test payload";

    // Context = COMPSIG-MLDSA44-Ed25519-SHA512
    let sig = openssl_sign_mldsa44(tmp.path(), &sk_path, msg, COMPOSITE_LABEL);
    assert!(verify_mldsa44(&pk, COMPOSITE_LABEL, msg, &sig).is_ok());

    // 1-bit tamper on ctx
    let mut bad_ctx = *COMPOSITE_LABEL;
    bad_ctx[0] ^= 0x01;
    assert!(verify_mldsa44(&pk, &bad_ctx, msg, &sig).is_err());
    assert!(verify_mldsa44(&pk, b"", msg, &sig).is_err());

    // Max valid context length = 255 bytes
    let max_ctx = [0x42u8; 255];
    let sig_255 = openssl_sign_mldsa44(tmp.path(), &sk_path, msg, &max_ctx);
    assert!(verify_mldsa44(&pk, &max_ctx, msg, &sig_255).is_ok());
}

#[test]
fn openssh_10_6_mldsa44_ed25519_live_interop() {
    let tmp = TempDir::new("openssh_interop");
    let key_path = tmp.path().join("id_mldsa44_ed25519");
    let msg_path = tmp.path().join("payload.bin");
    let msg = b"Hello from bao-httpd OpenSSH 10.6 ssh-mldsa44-ed25519 live interop test!\n";
    fs::write(&msg_path, msg).expect("write msg");

    // 1. Generate real OpenSSH 10.6 mldsa44-ed25519 keypair
    let out = Command::new("ssh-keygen")
        .args(["-t", "mldsa44-ed25519", "-N", "", "-q", "-f"])
        .arg(&key_path)
        .output()
        .expect("run ssh-keygen -t mldsa44-ed25519");
    assert!(
        out.status.success(),
        "ssh-keygen keygen failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    // 2. Sign via `ssh-keygen -Y sign`
    let out = Command::new("ssh-keygen")
        .args(["-Y", "sign", "-n", "file", "-f"])
        .arg(&key_path)
        .arg(&msg_path)
        .output()
        .expect("run ssh-keygen -Y sign");
    assert!(
        out.status.success(),
        "ssh-keygen -Y sign failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    // 3. Parse `.pub` -> extract 1,312-byte ML-DSA-44 public key
    let pub_text = fs::read_to_string(key_path.with_extension("pub")).expect("read .pub");
    let parts: Vec<&str> = pub_text.split_whitespace().collect();
    assert_eq!(parts[0], "ssh-mldsa44-ed25519");
    let pub_blob = decode_base64(parts[1]);
    let mut off = 0usize;
    let alg = read_ssh_string(&pub_blob, &mut off);
    assert_eq!(alg, b"ssh-mldsa44-ed25519");
    let raw_pk = read_ssh_string(&pub_blob, &mut off);
    assert_eq!(raw_pk.len(), MLDSA44_PK_LEN + 32);
    assert_eq!(off, pub_blob.len());
    let mldsa44_pk: [u8; MLDSA44_PK_LEN] = raw_pk[..MLDSA44_PK_LEN].try_into().unwrap();

    // 4. Parse `.sig` (SSHSIG v1) -> extract 2,420-byte ML-DSA-44 signature
    let sig_armor = fs::read_to_string(tmp.path().join("payload.bin.sig")).expect("read .sig");
    let b64: String = sig_armor
        .lines()
        .filter(|l| !l.starts_with("-----"))
        .collect();
    let sshsig = decode_base64(&b64);
    assert_eq!(&sshsig[0..6], b"SSHSIG");
    assert_eq!(u32::from_be_bytes(sshsig[6..10].try_into().unwrap()), 1);
    let mut soff = 10usize;
    let sig_pubkey = read_ssh_string(&sshsig, &mut soff);
    assert_eq!(sig_pubkey, pub_blob.as_slice());
    let namespace = read_ssh_string(&sshsig, &mut soff);
    let reserved = read_ssh_string(&sshsig, &mut soff);
    let hash_alg = read_ssh_string(&sshsig, &mut soff);
    assert_eq!(hash_alg, b"sha512");
    let sig_blob = read_ssh_string(&sshsig, &mut soff);
    assert_eq!(soff, sshsig.len());

    let mut boff = 0usize;
    let sig_alg = read_ssh_string(sig_blob, &mut boff);
    assert_eq!(sig_alg, b"ssh-mldsa44-ed25519");
    let raw_sig = read_ssh_string(sig_blob, &mut boff);
    assert_eq!(raw_sig.len(), MLDSA44_SIG_LEN + 64);
    assert_eq!(boff, sig_blob.len());
    let mldsa44_sig: [u8; MLDSA44_SIG_LEN] = raw_sig[..MLDSA44_SIG_LEN].try_into().unwrap();

    // 5. Reconstruct SSHSIG signed data and OpenSSH composite M'
    let h_msg = openssl_sha512(tmp.path(), msg);
    let mut sig_data = Vec::new();
    sig_data.extend_from_slice(b"SSHSIG");
    push_ssh_string(&mut sig_data, namespace);
    push_ssh_string(&mut sig_data, reserved);
    push_ssh_string(&mut sig_data, hash_alg);
    push_ssh_string(&mut sig_data, &h_msg);

    let sha512_sig_data = openssl_sha512(tmp.path(), &sig_data);
    let m_prime = build_composite_m_prime(&sha512_sig_data);

    // 6. Positive verification!
    assert!(
        verify_openssh_mldsa44_half(&mldsa44_pk, &m_prime, &mldsa44_sig).is_ok(),
        "genuine OpenSSH 10.6 ssh-mldsa44-ed25519 signature MUST verify!"
    );

    // 7. Negative tamper checks
    let mut bad_sig = mldsa44_sig;
    bad_sig[100] ^= 0x80;
    assert!(verify_openssh_mldsa44_half(&mldsa44_pk, &m_prime, &bad_sig).is_err());

    let mut bad_mp = m_prime;
    bad_mp[126] ^= 0x01;
    assert!(verify_openssh_mldsa44_half(&mldsa44_pk, &bad_mp, &mldsa44_sig).is_err());

    let mut bad_pk = mldsa44_pk;
    bad_pk[40] ^= 0x01;
    assert!(verify_openssh_mldsa44_half(&bad_pk, &m_prime, &mldsa44_sig).is_err());

    // Wrong context (empty ctx instead of COMPOSITE_LABEL)
    assert!(verify_mldsa44(&mldsa44_pk, b"", &m_prime, &mldsa44_sig).is_err());
}

#[test]
fn fips204_negative_edge_cases() {
    let tmp = TempDir::new("fips204_edges");
    let (sk_path, pk) = openssl_gen_mldsa44(tmp.path());
    let msg = b"edge case verification baseline";
    let valid_sig = openssl_sign_mldsa44(tmp.path(), &sk_path, msg, b"");
    assert!(verify_mldsa44(&pk, b"", msg, &valid_sig).is_ok());

    const H_OFF: usize = 2_336;
    const OMEGA: usize = 80;

    // 1. ctx.len() == 256 MUST be rejected
    let long_ctx = [0u8; 256];
    assert!(verify_mldsa44(&pk, &long_ctx, msg, &valid_sig).is_err());

    // 2. Non-monotonic hint indices within a row (h[0] > h[1])
    {
        let mut bad = valid_sig;
        bad[H_OFF..H_OFF + OMEGA].fill(0);
        bad[H_OFF] = 10;
        bad[H_OFF + 1] = 5;
        bad[H_OFF + OMEGA] = 2;
        bad[H_OFF + OMEGA + 1] = 2;
        bad[H_OFF + OMEGA + 2] = 2;
        bad[H_OFF + OMEGA + 3] = 2;
        assert!(verify_mldsa44(&pk, b"", msg, &bad).is_err());
    }

    // 3. Duplicate hint index within a row (h[0] == h[1])
    {
        let mut bad = valid_sig;
        bad[H_OFF..H_OFF + OMEGA].fill(0);
        bad[H_OFF] = 7;
        bad[H_OFF + 1] = 7;
        bad[H_OFF + OMEGA] = 2;
        bad[H_OFF + OMEGA + 1] = 2;
        bad[H_OFF + OMEGA + 2] = 2;
        bad[H_OFF + OMEGA + 3] = 2;
        assert!(verify_mldsa44(&pk, b"", msg, &bad).is_err());
    }

    // 4. Non-zero trailing hint pad (even with valid row hints, mutate unused slot!)
    {
        let mut bad = valid_sig;
        let total = bad[H_OFF + OMEGA + 3] as usize;
        assert!(
            total < OMEGA,
            "expected valid sig to have < 80 hints for pad mutation test"
        );
        // Set unused pad byte to 1 while keeping everything else identical to valid_sig!
        bad[H_OFF + total] = 1;
        assert!(
            verify_mldsa44(&pk, b"", msg, &bad).is_err(),
            "non-zero trailing hint pad MUST be rejected"
        );
    }

    // 5. Out-of-range cumulative count h[omega + 3] = 81 > omega
    {
        let mut bad = valid_sig;
        bad[H_OFF + OMEGA + 3] = 81;
        assert!(verify_mldsa44(&pk, b"", msg, &bad).is_err());
    }

    // 6. Non-monotonic cumulative counts (h[omega + 1] < h[omega + 0])
    {
        let mut bad = valid_sig;
        bad[H_OFF..H_OFF + OMEGA].fill(0);
        bad[H_OFF] = 1;
        bad[H_OFF + 1] = 2;
        bad[H_OFF + OMEGA] = 2;
        bad[H_OFF + OMEGA + 1] = 1;
        bad[H_OFF + OMEGA + 2] = 2;
        bad[H_OFF + OMEGA + 3] = 2;
        assert!(verify_mldsa44(&pk, b"", msg, &bad).is_err());
    }

    // 7. ||z||_∞ == gamma1 - beta (130_994) boundary rejected for both +130_994 and -130_994
    for bad_z in [130_994i32, -130_994i32, 131_072i32, -131_071i32] {
        let mut bad = valid_sig;
        set_z_coeff(&mut bad, 2, 17, bad_z);
        assert!(
            verify_mldsa44(&pk, b"", msg, &bad).is_err(),
            "z coeff {bad_z} (>= gamma1 - beta) MUST be rejected"
        );
    }
}
