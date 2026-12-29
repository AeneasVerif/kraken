//! Live OpenSSH 10.6p2 loopback end-to-end interoperability tests for `ssh-slim`.
//!
//! Spawns an in-process Rust `TcpListener` on `127.0.0.1:0` driving `SshSession` with
//! `SwP256Signer` + `ZkneSymCrypto` + `x25519-dalek`, and invokes real `/usr/bin/ssh`.

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use bao_traits::{
    AsyncX25519, CryptoError, CryptoPoll, JobId, MLKEM768_CT_LEN, MLKEM768_EK_LEN, MLKEM768_SS_LEN,
    Mlkem768Encaps,
};
use bao1x_mlkem_bio::mlkem768_encaps_sw;
use bao1x_rram_vault::SwP256Signer;
use bao1x_zkne_sym::{Aes128CtrDrbg, ZkneSymCrypto};
use ssh_slim::wire::{SSH_MSG_DISCONNECT, SSH_MSG_IGNORE, SSH_MSG_KEXINIT, encode_packet};
use ssh_slim::{
    AuthorizedKey, KexAlg, SshCommandHandler, SshError, SshExecResult, SshPollStatus, SshSession,
    parse_openssh_ed25519_pubkey_line, parse_openssh_mldsa44_ed25519_pubkey_line,
};
use x25519_dalek::{PublicKey, StaticSecret};

/// Pure-software FIPS 203 ML-KEM-768 encapsulation provider backed by `bao1x-mlkem-bio`.
struct SwMlkem768;

impl Mlkem768Encaps for SwMlkem768 {
    fn encaps(
        &mut self,
        ek: &[u8; MLKEM768_EK_LEN],
        m: &[u8; 32],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), CryptoError> {
        mlkem768_encaps_sw(ek, m, ct_out, ss_out).map_err(|e| match e {
            bao1x_mlkem_bio::MlkemError::InvalidEncapKey => CryptoError::InvalidInput,
            _ => CryptoError::HardwareFault,
        })
    }
}

/// Minimal synchronous-backed `AsyncX25519` harness using real `x25519-dalek`.
struct DalekX25519 {
    rng: Aes128CtrDrbg,
    next_id: u32,
    pending: Option<(JobId, [u8; 32])>,
}

impl DalekX25519 {
    fn new(seed: u8) -> Self {
        Self {
            rng: Aes128CtrDrbg::from_seed_512(&[seed; 64]),
            next_id: 1,
            pending: None,
        }
    }
}

impl AsyncX25519 for DalekX25519 {
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
        let mut sk = [0u8; 32];
        self.rng.fill_random(&mut sk);
        let secret = StaticSecret::from(sk);
        let pubkey = PublicKey::from(&secret);
        Ok((sk, pubkey.to_bytes()))
    }

    fn submit_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError> {
        if self.pending.is_some() {
            return Err(CryptoError::QueueFull);
        }
        let secret = StaticSecret::from(*sk);
        let peer = PublicKey::from(*peer_pk);
        let shared = secret.diffie_hellman(&peer).to_bytes();
        let id = JobId(self.next_id);
        self.next_id = self.next_id.wrapping_add(1);
        self.pending = Some((id, shared));
        Ok(id)
    }

    fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
        match self.pending {
            Some((pid, shared)) if pid == id => {
                self.pending = None;
                CryptoPoll::Ready(Ok(shared))
            }
            _ => CryptoPoll::Ready(Err(CryptoError::UnknownJob)),
        }
    }

    fn cancel_x25519(&mut self, id: JobId) {
        if let Some((pid, _)) = self.pending
            && pid == id
        {
            self.pending = None;
        }
    }

    fn queue_depth(&self) -> usize {
        usize::from(self.pending.is_some())
    }

    fn queue_capacity(&self) -> usize {
        1
    }
}

/// Temporary directory with generated Ed25519 keypair cleaned up on drop.
struct TempEd25519Key {
    dir: PathBuf,
    priv_path: PathBuf,
    pubkey: [u8; 32],
}

static KEY_SEQ: AtomicU64 = AtomicU64::new(1);

impl TempEd25519Key {
    fn generate(label: &str) -> Self {
        let seq = KEY_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ssh_slim_test_{}_{}_{}",
            std::process::id(),
            label,
            seq
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp key dir");
        let priv_path = dir.join("id_ed25519");
        let status = Command::new("ssh-keygen")
            .args(["-t", "ed25519", "-N", "", "-q", "-f"])
            .arg(&priv_path)
            .status()
            .expect("invoke ssh-keygen");
        assert!(status.success(), "ssh-keygen failed");
        let pub_line =
            std::fs::read_to_string(dir.join("id_ed25519.pub")).expect("read generated .pub");
        let pubkey = parse_openssh_ed25519_pubkey_line(&pub_line)
            .expect("parse ssh-keygen ed25519 public key line");
        Self {
            dir,
            priv_path,
            pubkey,
        }
    }
}

impl Drop for TempEd25519Key {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Temporary directory with generated OpenSSH 10.6 `ssh-mldsa44-ed25519` keypair.
struct TempMldsa44Ed25519Key {
    dir: PathBuf,
    priv_path: PathBuf,
    mldsa44_pk: &'static [u8; 1312],
    ed25519_pk: [u8; 32],
}

impl TempMldsa44Ed25519Key {
    fn generate(label: &str) -> Self {
        let seq = KEY_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ssh_slim_pq_test_{}_{}_{}",
            std::process::id(),
            label,
            seq
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp pq key dir");
        let priv_path = dir.join("id_mldsa44_ed25519");
        let status = Command::new("ssh-keygen")
            .args(["-t", "mldsa44-ed25519", "-N", "", "-q", "-f"])
            .arg(&priv_path)
            .status()
            .expect("invoke ssh-keygen -t mldsa44-ed25519");
        assert!(status.success(), "ssh-keygen -t mldsa44-ed25519 failed");
        let pub_line = std::fs::read_to_string(dir.join("id_mldsa44_ed25519.pub"))
            .expect("read generated pq .pub");
        let (ml_pk, ed_pk) = parse_openssh_mldsa44_ed25519_pubkey_line(&pub_line)
            .expect("parse ssh-keygen mldsa44-ed25519 public key line");
        let leaked: &'static [u8; 1312] = Box::leak(Box::new(ml_pk));
        Self {
            dir,
            priv_path,
            mldsa44_pk: leaked,
            ed25519_pk: ed_pk,
        }
    }

    fn authorized_key(&self) -> AuthorizedKey {
        AuthorizedKey::Mldsa44Ed25519 {
            mldsa44_pk: self.mldsa44_pk,
            ed25519_pk: self.ed25519_pk,
        }
    }
}

impl Drop for TempMldsa44Ed25519Key {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

struct TestHandler {
    calls: Arc<AtomicUsize>,
    large_payload: Vec<u8>,
    allow_sftp_echo: bool,
    sub_closed: Arc<AtomicBool>,
}

impl SshCommandHandler for TestHandler {
    fn exec_command(&mut self, username: &str, command: &str, out: &mut [u8]) -> SshExecResult {
        self.calls.fetch_add(1, Ordering::SeqCst);
        match command {
            "status" => {
                let msg = format!("bao-httpd ok user={username}\n");
                let b = msg.as_bytes();
                let n = b.len().min(out.len());
                out[..n].copy_from_slice(&b[..n]);
                SshExecResult::Inline {
                    len: n,
                    exit_code: 0,
                }
            }
            "large" => {
                let n = self.large_payload.len().min(out.len());
                out[..n].copy_from_slice(&self.large_payload[..n]);
                SshExecResult::Inline {
                    len: n,
                    exit_code: 0,
                }
            }
            other => {
                let msg = format!("unknown command: {other}\n");
                let b = msg.as_bytes();
                let n = b.len().min(out.len());
                out[..n].copy_from_slice(&b[..n]);
                SshExecResult::Inline {
                    len: n,
                    exit_code: 127,
                }
            }
        }
    }

    fn open_subsystem(&mut self, _username: &str, subsystem: &str) -> bool {
        self.allow_sftp_echo && subsystem == "sftp"
    }

    fn on_subsystem_data(&mut self, data: &[u8], out: &mut [u8]) -> Result<(usize, usize), ()> {
        let n = data.len().min(out.len()).min(512);
        out[..n].copy_from_slice(&data[..n]);
        Ok((n, n))
    }

    fn close_subsystem(&mut self) {
        self.sub_closed.store(true, Ordering::SeqCst);
    }
}

struct ServerOutcome {
    strict_kex: bool,
    kex_alg: KexAlg,
    authenticated: bool,
    sub_closed: bool,
    last_err: Option<SshError>,
}

fn spawn_single_shot_server(
    authorized: Vec<AuthorizedKey>,
    calls: Arc<AtomicUsize>,
    large_payload: Vec<u8>,
    seed: u8,
) -> (u16, thread::JoinHandle<ServerOutcome>) {
    spawn_single_shot_server_full(authorized, calls, large_payload, None, false, false, seed)
}

fn spawn_single_shot_server_with_banner(
    authorized: Vec<AuthorizedKey>,
    calls: Arc<AtomicUsize>,
    large_payload: Vec<u8>,
    banner: Option<Vec<u8>>,
    seed: u8,
) -> (u16, thread::JoinHandle<ServerOutcome>) {
    spawn_single_shot_server_full(authorized, calls, large_payload, banner, false, false, seed)
}

fn spawn_single_shot_server_full(
    authorized: Vec<AuthorizedKey>,
    calls: Arc<AtomicUsize>,
    large_payload: Vec<u8>,
    banner: Option<Vec<u8>>,
    enable_mlkem: bool,
    allow_sftp_echo: bool,
    seed: u8,
) -> (u16, thread::JoinHandle<ServerOutcome>) {
    spawn_single_shot_server_cap::<{ ssh_slim::DEFAULT_EXEC_OUT_CAP }>(
        authorized,
        calls,
        large_payload,
        banner,
        enable_mlkem,
        allow_sftp_echo,
        seed,
    )
}

fn spawn_single_shot_server_cap<const OUT_CAP: usize>(
    authorized: Vec<AuthorizedKey>,
    calls: Arc<AtomicUsize>,
    large_payload: Vec<u8>,
    banner: Option<Vec<u8>>,
    enable_mlkem: bool,
    allow_sftp_echo: bool,
    seed: u8,
) -> (u16, thread::JoinHandle<ServerOutcome>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind 127.0.0.1:0");
    let port = listener.local_addr().unwrap().port();

    let handle = thread::spawn(move || {
        listener
            .set_nonblocking(false)
            .expect("blocking accept");
        let (mut stream, _) = listener.accept().expect("accept client");
        stream
            .set_read_timeout(Some(Duration::from_millis(50)))
            .unwrap();
        stream.set_nodelay(true).unwrap();

        let mut sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[seed.wrapping_add(1); 64]));
        let mut x25519 = DalekX25519::new(seed.wrapping_add(2));
        let mut mlkem_dev = SwMlkem768;
        let host_sk = [
            0xC9, 0xAF, 0xA9, 0xD8, 0x45, 0xBA, 0x75, 0x16, 0x6B, 0x5C, 0x21, 0x57, 0x67, 0xB1,
            0xD6, 0x93, 0x4E, 0x50, 0xC3, 0xDB, 0x36, 0xE8, 0x9B, 0x12, 0x7B, 0x8A, 0x62, 0x2B,
            0x12, 0x0F, 0x67, 0x21,
        ];
        let mut signer = SwP256Signer::<4>::from_secret_bytes(&host_sk).expect("P-256 host key");
        let sub_closed = Arc::new(AtomicBool::new(false));
        let mut handler = TestHandler {
            calls,
            large_payload,
            allow_sftp_echo,
            sub_closed: sub_closed.clone(),
        };
        let mut session: SshSession<OUT_CAP> = SshSession::new();

        let deadline = Instant::now() + Duration::from_secs(10);
        let mut rx_tmp = [0u8; 2048];
        let mut tx_tmp = [0u8; 2048];
        let mut last_err = None;
        let mut was_auth = false;

        while Instant::now() < deadline {
            let poll_res = if enable_mlkem {
                session.poll_with_banner_and_mlkem(
                    &mut x25519,
                    &mut signer,
                    &mut sym,
                    Some(&mut mlkem_dev),
                    false,
                    &authorized,
                    banner.as_deref(),
                    &mut handler,
                )
            } else {
                session.poll_with_banner(
                    &mut x25519,
                    &mut signer,
                    &mut sym,
                    &authorized,
                    banner.as_deref(),
                    &mut handler,
                )
            };
            match poll_res {
                Ok(SshPollStatus::Closed) => break,
                Ok(_) => {}
                Err(e) => {
                    last_err = Some(e);
                }
            }
            if session.is_authenticated() {
                was_auth = true;
            }

            // Flush all queued TX bytes
            loop {
                let n = session.take_tx(&mut tx_tmp);
                if n == 0 {
                    break;
                }
                if stream.write_all(&tx_tmp[..n]).is_err() {
                    break;
                }
            }

            if session.is_closed() || (session.is_closing() && session.tx_pending() == 0) {
                break;
            }

            // If we're still pumping exec/subsystem output without waiting for peer RX, keep polling!
            if session.tx_pending() > 0 {
                continue;
            }

            let free = session.rx_free();
            if free > 0 {
                let to_read = free.min(rx_tmp.len());
                match stream.read(&mut rx_tmp[..to_read]) {
                    Ok(0) => break,
                    Ok(n) => {
                        let fed = session.feed_rx(&rx_tmp[..n]);
                        assert_eq!(fed, n);
                    }
                    Err(e)
                        if e.kind() == std::io::ErrorKind::WouldBlock
                            || e.kind() == std::io::ErrorKind::TimedOut => {}
                    Err(_) => break,
                }
            }
        }

        let strict_kex = session.strict_kex_negotiated();
        let kex_alg = session.negotiated_kex_alg();
        session.close_active_subsystem(&mut handler);
        session.cancel_pending(&mut x25519, &mut signer);
        ServerOutcome {
            strict_kex,
            kex_alg,
            authenticated: was_auth,
            sub_closed: sub_closed.load(Ordering::SeqCst),
            last_err,
        }
    });

    (port, handle)
}

fn run_openssh(priv_key: &PathBuf, port: u16, extra_args: &[&str]) -> std::process::Output {
    let mut cmd = Command::new("/usr/bin/ssh");
    cmd.args([
        "-F",
        "/dev/null",
        "-vv",
        "-i",
        priv_key.to_str().unwrap(),
        "-p",
        &port.to_string(),
        "-o",
        "StrictHostKeyChecking=no",
        "-o",
        "UserKnownHostsFile=/dev/null",
        "-o",
        "GlobalKnownHostsFile=/dev/null",
        "-o",
        "IdentitiesOnly=yes",
        "-o",
        "BatchMode=yes",
        "-o",
        "ControlMaster=no",
        "-o",
        "ConnectTimeout=5",
    ]);
    cmd.args(extra_args);
    cmd.output().expect("execute /usr/bin/ssh")
}

#[test]
fn test_1_openssh_authorized_ed25519_exec_status() {
    let key = TempEd25519Key::generate("auth_ok");
    let calls = Arc::new(AtomicUsize::new(0));
    let (port, srv) = spawn_single_shot_server(
        vec![AuthorizedKey::Ed25519(key.pubkey)],
        calls.clone(),
        Vec::new(),
        0x11,
    );

    let out = run_openssh(&key.priv_path, port, &["bao@127.0.0.1", "status"]);
    let outcome = srv.join().expect("server thread panicked");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);

    assert!(
        out.status.success(),
        "ssh failed (code={:?}):\nstdout={stdout}\nstderr={stderr}\nsrv_err={:?}",
        out.status.code(),
        outcome.last_err
    );
    assert_eq!(stdout, "bao-httpd ok user=bao\n");
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert!(outcome.authenticated);
    assert!(outcome.strict_kex, "strict-kex should be negotiated");
    assert!(
        stderr.contains("kex: algorithm: curve25519-sha256"),
        "expected curve25519-sha256 in stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("kex: host key algorithm: ecdsa-sha2-nistp256"),
        "expected ecdsa-sha2-nistp256 in stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("aes128-gcm@openssh.com"),
        "expected aes128-gcm@openssh.com in stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("kex-strict"),
        "expected kex-strict negotiation trace in stderr:\n{stderr}"
    );
}

#[test]
fn test_2_openssh_unauthorized_ed25519_rejected() {
    let allowed_key = TempEd25519Key::generate("allowed");
    let rogue_key = TempEd25519Key::generate("rogue");
    let calls = Arc::new(AtomicUsize::new(0));
    let (port, srv) = spawn_single_shot_server(
        vec![AuthorizedKey::Ed25519(allowed_key.pubkey)],
        calls.clone(),
        Vec::new(),
        0x22,
    );

    let out = run_openssh(&rogue_key.priv_path, port, &["bao@127.0.0.1", "status"]);
    let outcome = srv.join().expect("server thread panicked");

    assert!(!out.status.success(), "unauthorized key MUST be rejected");
    assert_eq!(calls.load(Ordering::SeqCst), 0, "handler MUST NEVER be called");
    assert!(!outcome.authenticated);
}

#[test]
fn test_3_openssh_unknown_command_nonzero_exit() {
    let key = TempEd25519Key::generate("unknown_cmd");
    let calls = Arc::new(AtomicUsize::new(0));
    let (port, srv) = spawn_single_shot_server(
        vec![AuthorizedKey::Ed25519(key.pubkey)],
        calls.clone(),
        Vec::new(),
        0x33,
    );

    let out = run_openssh(&key.priv_path, port, &["bao@127.0.0.1", "nonexistent"]);
    let outcome = srv.join().expect("server thread panicked");
    let stdout = String::from_utf8_lossy(&out.stdout);

    assert_eq!(out.status.code(), Some(127));
    assert_eq!(stdout, "unknown command: nonexistent\n");
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert!(outcome.authenticated);
}

#[test]
fn test_4_openssh_interactive_shell_rejected() {
    let key = TempEd25519Key::generate("shell_reject");
    let calls = Arc::new(AtomicUsize::new(0));
    let (port, srv) = spawn_single_shot_server(
        vec![AuthorizedKey::Ed25519(key.pubkey)],
        calls.clone(),
        Vec::new(),
        0x44,
    );

    // `-T` disables pty allocation and requests `"shell"` without an exec command.
    let out = run_openssh(&key.priv_path, port, &["-T", "bao@127.0.0.1"]);
    let outcome = srv.join().expect("server thread panicked");
    let stderr = String::from_utf8_lossy(&out.stderr);

    assert!(
        !out.status.success(),
        "interactive shell MUST be rejected cleanly"
    );
    assert_eq!(calls.load(Ordering::SeqCst), 0);
    assert!(outcome.authenticated);
    assert!(
        stderr.contains("shell request failed"),
        "expected shell request failure in stderr:\n{stderr}"
    );
}

#[test]
fn test_5_terrapin_strict_kex_ignore_injection_disconnects() {
    // Subtest A: SSH_MSG_IGNORE injected BEFORE KEXINIT
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let (port, srv) = spawn_single_shot_server(Vec::new(), calls.clone(), Vec::new(), 0x55);
        let mut client = TcpStream::connect(("127.0.0.1", port)).expect("connect");
        client
            .set_read_timeout(Some(Duration::from_secs(2)))
            .unwrap();

        // Send valid client banner followed immediately by an injected SSH_MSG_IGNORE
        client.write_all(b"SSH-2.0-TerrapinProbe\r\n").unwrap();
        let mut sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x99u8; 64]));
        let mut pkt = [0u8; 64];
        let payload = [SSH_MSG_IGNORE, 0, 0, 0, 0];
        let n = encode_packet(&payload, None, &mut sym, &mut pkt).unwrap();
        client.write_all(&pkt[..n]).unwrap();

        // Read until server closes; verify SSH_MSG_DISCONNECT arrives after banner + KEXINIT
        let mut received = Vec::new();
        let _ = client.read_to_end(&mut received);
        let outcome = srv.join().expect("server thread");
        assert_eq!(outcome.last_err, Some(SshError::StrictKexViolation));
        assert!(received.windows(1).any(|_| true));
        // Skip banner line and server KEXINIT, confirm DISCONNECT payload byte appears in stream
        let nl = received.iter().position(|&b| b == b'\n').expect("server banner");
        let after_banner = &received[nl + 1..];
        let kex_pkt_len = u32::from_be_bytes([
            after_banner[0],
            after_banner[1],
            after_banner[2],
            after_banner[3],
        ]) as usize;
        assert_eq!(after_banner[5], SSH_MSG_KEXINIT);
        let after_kex = &after_banner[4 + kex_pkt_len..];
        assert!(after_kex.len() >= 16, "expected SSH_MSG_DISCONNECT packet");
        assert_eq!(after_kex[5], SSH_MSG_DISCONNECT);
    }

    // Subtest B: SSH_MSG_IGNORE injected AFTER strict-kex KEXINIT (before KEX_ECDH_INIT)
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let (port, srv) = spawn_single_shot_server(Vec::new(), calls.clone(), Vec::new(), 0x56);
        let mut client = TcpStream::connect(("127.0.0.1", port)).expect("connect");
        client
            .set_read_timeout(Some(Duration::from_secs(2)))
            .unwrap();
        client.write_all(b"SSH-2.0-TerrapinProbe2\r\n").unwrap();

        let mut sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0xAAu8; 64]));
        let mut kex_payload = [0u8; 256];
        let klen = {
            let mut w = ssh_slim::wire::Writer::new(&mut kex_payload);
            w.write_u8(SSH_MSG_KEXINIT).unwrap();
            w.write_raw(&[0x11u8; 16]).unwrap();
            w.write_string(b"curve25519-sha256,kex-strict-c-v00@openssh.com")
                .unwrap();
            w.write_string(b"ecdsa-sha2-nistp256").unwrap();
            w.write_string(b"aes128-gcm@openssh.com").unwrap();
            w.write_string(b"aes128-gcm@openssh.com").unwrap();
            w.write_string(b"hmac-sha2-256").unwrap();
            w.write_string(b"hmac-sha2-256").unwrap();
            w.write_string(b"none").unwrap();
            w.write_string(b"none").unwrap();
            w.write_string(b"").unwrap();
            w.write_string(b"").unwrap();
            w.write_bool(false).unwrap();
            w.write_u32(0).unwrap();
            w.len()
        };
        let mut wire = [0u8; 320];
        let n1 = encode_packet(&kex_payload[..klen], None, &mut sym, &mut wire).unwrap();
        client.write_all(&wire[..n1]).unwrap();

        let ign_payload = [SSH_MSG_IGNORE, 0, 0, 0, 2, b'h', b'i'];
        let n2 = encode_packet(&ign_payload, None, &mut sym, &mut wire).unwrap();
        client.write_all(&wire[..n2]).unwrap();

        let mut received = Vec::new();
        let _ = client.read_to_end(&mut received);
        let outcome = srv.join().expect("server thread");
        assert!(outcome.strict_kex);
        assert_eq!(outcome.last_err, Some(SshError::StrictKexViolation));
    }
}

#[test]
fn test_6_openssh_large_output_chunked_over_4kib() {
    let key = TempEd25519Key::generate("large_out");
    let calls = Arc::new(AtomicUsize::new(0));
    // 6,500 bytes (> 4 KiB, spans 7 distinct 1,024-byte CHANNEL_DATA packets!)
    let mut expected = Vec::with_capacity(6_500);
    for i in 0..260u32 {
        expected.extend_from_slice(format!("line-{i:04}-0123456789abcdef\n").as_bytes());
    }
    assert!(expected.len() > 6_000);

    let (port, srv) = spawn_single_shot_server_cap::<8_192>(
        vec![AuthorizedKey::Ed25519(key.pubkey)],
        calls.clone(),
        expected.clone(),
        None,
        false,
        false,
        0x66,
    );

    let out = run_openssh(&key.priv_path, port, &["bao@127.0.0.1", "large"]);
    let outcome = srv.join().expect("server thread panicked");

    assert!(
        out.status.success(),
        "large output ssh failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, expected);
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert!(outcome.authenticated);
}

#[test]
fn test_7_empty_authorized_keys_fails_closed() {
    let key = TempEd25519Key::generate("empty_allowlist");
    let calls = Arc::new(AtomicUsize::new(0));
    let (port, srv) = spawn_single_shot_server(Vec::new(), calls.clone(), Vec::new(), 0x77);

    let out = run_openssh(&key.priv_path, port, &["bao@127.0.0.1", "status"]);
    let outcome = srv.join().expect("server thread panicked");

    assert!(!out.status.success());
    assert_eq!(calls.load(Ordering::SeqCst), 0);
    assert!(!outcome.authenticated);
    assert_eq!(outcome.last_err, Some(SshError::NoAuthorizedKeys));
}

#[test]
fn test_8_openssh_userauth_banner_unauthorized_and_authorized() {
    let banner = b"=== Baochip-1x SSH Server ===\nStatus: ONLINE (RV32IMAC)\n";

    // Case A: Unauthorized client MUST receive exact banner on stderr and exit non-zero,
    // with handler NEVER invoked.
    {
        let allowed = TempEd25519Key::generate("banner_allowed");
        let rogue = TempEd25519Key::generate("banner_rogue");
        let calls = Arc::new(AtomicUsize::new(0));
        let (port, srv) = spawn_single_shot_server_with_banner(
            vec![AuthorizedKey::Ed25519(allowed.pubkey)],
            calls.clone(),
            Vec::new(),
            Some(banner.to_vec()),
            0x81,
        );
        let out = run_openssh(&rogue.priv_path, port, &["bao@127.0.0.1", "status"]);
        let outcome = srv.join().expect("server thread");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "unauthorized client must exit non-zero");
        assert_eq!(calls.load(Ordering::SeqCst), 0, "handler must not be called");
        assert!(!outcome.authenticated);
        assert!(
            stderr.contains("=== Baochip-1x SSH Server ===\nStatus: ONLINE (RV32IMAC)\n"),
            "expected exact banner in stderr:\n{stderr}"
        );
    }

    // Case B: Authorized client receives banner on stderr AND succeeds cleanly with exact stdout.
    {
        let key = TempEd25519Key::generate("banner_auth_ok");
        let calls = Arc::new(AtomicUsize::new(0));
        let (port, srv) = spawn_single_shot_server_with_banner(
            vec![AuthorizedKey::Ed25519(key.pubkey)],
            calls.clone(),
            Vec::new(),
            Some(banner.to_vec()),
            0x82,
        );
        let out = run_openssh(&key.priv_path, port, &["bao@127.0.0.1", "status"]);
        let outcome = srv.join().expect("server thread");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "authorized client with banner must succeed: stderr={stderr}"
        );
        assert_eq!(stdout, "bao-httpd ok user=bao\n");
        assert!(
            stderr.contains("=== Baochip-1x SSH Server ===\nStatus: ONLINE (RV32IMAC)\n"),
            "expected exact banner in stderr:\n{stderr}"
        );
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        assert!(outcome.authenticated);
    }
}

#[test]
fn test_9_session_struct_size_report() {
    let sz = core::mem::size_of::<SshSession>();
    let sz_4k = core::mem::size_of::<SshSession<4096>>();
    eprintln!("size_of::<SshSession>()       = {sz} bytes");
    eprintln!("size_of::<SshSession<4096>>() = {sz_4k} bytes");
    assert!(sz <= 10_240, "SshSession exceeded 10 KiB cap: {sz}");
}

#[test]
fn test_10_openssh_mldsa44_ed25519_auth_exec_and_reject_rogue() {
    let allowed = TempMldsa44Ed25519Key::generate("pq_allowed");
    let rogue = TempMldsa44Ed25519Key::generate("pq_rogue");

    // Case A: Authorized `ssh-mldsa44-ed25519` key authenticates and executes `status`.
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let (port, srv) = spawn_single_shot_server_full(
            vec![allowed.authorized_key()],
            calls.clone(),
            Vec::new(),
            None,
            false,
            false,
            0xA1,
        );
        let out = run_openssh(&allowed.priv_path, port, &["bao@127.0.0.1", "status"]);
        let outcome = srv.join().expect("server thread panicked");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "`ssh-mldsa44-ed25519` auth failed:\nstdout={stdout}\nstderr={stderr}\nsrv_err={:?}",
            outcome.last_err
        );
        assert_eq!(stdout, "bao-httpd ok user=bao\n");
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        assert!(outcome.authenticated);
        assert!(
            stderr.contains("ssh-mldsa44-ed25519"),
            "expected `ssh-mldsa44-ed25519` in stderr:\n{stderr}"
        );
    }

    // Case B: Unauthorized `ssh-mldsa44-ed25519` key MUST be rejected.
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let (port, srv) = spawn_single_shot_server_full(
            vec![allowed.authorized_key()],
            calls.clone(),
            Vec::new(),
            None,
            false,
            false,
            0xA2,
        );
        let out = run_openssh(&rogue.priv_path, port, &["bao@127.0.0.1", "status"]);
        let outcome = srv.join().expect("server thread panicked");
        assert!(
            !out.status.success(),
            "unauthorized `ssh-mldsa44-ed25519` key MUST be rejected"
        );
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        assert!(!outcome.authenticated);
    }
}

#[test]
fn test_11_openssh_full_pq_mlkem768x25519_and_mldsa44_ed25519() {
    let key = TempMldsa44Ed25519Key::generate("full_pq");
    let calls = Arc::new(AtomicUsize::new(0));
    let (port, srv) = spawn_single_shot_server_full(
        vec![key.authorized_key()],
        calls.clone(),
        Vec::new(),
        None,
        true,
        false,
        0xB1,
    );

    let out = run_openssh(
        &key.priv_path,
        port,
        &[
            "-o",
            "KexAlgorithms=mlkem768x25519-sha256",
            "bao@127.0.0.1",
            "status",
        ],
    );
    let outcome = srv.join().expect("server thread panicked");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);

    assert!(
        out.status.success(),
        "full PQ ssh failed (code={:?}):\nstdout={stdout}\nstderr={stderr}\nsrv_err={:?}",
        out.status.code(),
        outcome.last_err
    );
    assert_eq!(stdout, "bao-httpd ok user=bao\n");
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert!(outcome.authenticated);
    assert!(outcome.strict_kex);
    assert_eq!(outcome.kex_alg, KexAlg::Mlkem768X25519Sha256);
    assert!(
        stderr.contains("kex: algorithm: mlkem768x25519-sha256"),
        "expected mlkem768x25519-sha256 in stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("ssh-mldsa44-ed25519"),
        "expected `ssh-mldsa44-ed25519` in stderr:\n{stderr}"
    );
}

#[test]
fn test_12_openssh_subsystem_sftp_echo_and_window_adjust() {
    let key = TempMldsa44Ed25519Key::generate("sftp_sub");

    // Case A: Bidirectional echo over `ssh -s bao@127.0.0.1 sftp` with > 24 KiB payload
    // (> LOCAL_INITIAL_WINDOW = 16,384 B, proving CHANNEL_WINDOW_ADJUST + backpressure work!).
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let (port, srv) = spawn_single_shot_server_full(
            vec![key.authorized_key()],
            calls.clone(),
            Vec::new(),
            None,
            true,
            true,
            0xC1,
        );

        let mut payload = Vec::with_capacity(28_000);
        for i in 0..28_000u32 {
            payload.push(((i.wrapping_mul(31) ^ (i >> 3)) & 0xFF) as u8);
        }

        let mut child = Command::new("/usr/bin/ssh")
            .args([
                "-F",
                "/dev/null",
                "-T",
                "-s",
                "-i",
                key.priv_path.to_str().unwrap(),
                "-p",
                &port.to_string(),
                "-o",
                "StrictHostKeyChecking=no",
                "-o",
                "UserKnownHostsFile=/dev/null",
                "-o",
                "GlobalKnownHostsFile=/dev/null",
                "-o",
                "IdentitiesOnly=yes",
                "-o",
                "BatchMode=yes",
                "-o",
                "ControlMaster=no",
                "-o",
                "ConnectTimeout=5",
                "-o",
                "KexAlgorithms=mlkem768x25519-sha256",
                "bao@127.0.0.1",
                "sftp",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn ssh -s sftp");

        let payload_tx = payload.clone();
        let mut stdin = child.stdin.take().unwrap();
        let writer = thread::spawn(move || {
            stdin.write_all(&payload_tx).expect("write stdin to ssh -s");
            // Drop stdin -> OpenSSH sends SSH_MSG_CHANNEL_EOF!
        });

        let out = child.wait_with_output().expect("wait ssh -s");
        writer.join().expect("stdin writer thread");
        let outcome = srv.join().expect("server thread");

        assert!(
            out.status.success(),
            "ssh -s sftp failed (code={:?}): stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout.len(), payload.len());
        assert_eq!(out.stdout, payload);
        assert!(outcome.authenticated);
        assert!(outcome.sub_closed, "close_subsystem() must be called on EOF/CLOSE");
        assert_eq!(outcome.kex_alg, KexAlg::Mlkem768X25519Sha256);
    }

    // Case B: Unsupported subsystem name is cleanly rejected with CHANNEL_FAILURE.
    {
        let calls = Arc::new(AtomicUsize::new(0));
        let (port, srv) = spawn_single_shot_server_full(
            vec![key.authorized_key()],
            calls.clone(),
            Vec::new(),
            None,
            true,
            true,
            0xC2,
        );
        let out = run_openssh(
            &key.priv_path,
            port,
            &["-T", "-s", "bao@127.0.0.1", "not-a-subsystem"],
        );
        let outcome = srv.join().expect("server thread");
        assert!(!out.status.success(), "unknown subsystem must fail");
        assert!(outcome.authenticated);
    }
}
