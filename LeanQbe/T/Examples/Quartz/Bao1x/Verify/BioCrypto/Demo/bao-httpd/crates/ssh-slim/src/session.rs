//! Non-blocking, zero-heap SSH-2 server state machine (`SshSession`).
//!
//! Protocol pipeline:
//! `Banner -> KEXINIT (kex-strict) -> KEX_ECDH (async X25519 + async P-256) -> NEWKEYS`
//! `-> ssh-userauth (Ed25519 publickey only) -> session channel -> exec -> chunked data -> exit/EOF/close`.

use bao_traits::sha256::Sha256;
use bao_traits::{
    AsyncP256Sign, AsyncX25519, CryptoError, CryptoPoll, JobId, MLKEM768_CT_LEN, MLKEM768_EK_LEN,
    MLKEM768_SS_LEN, Mlkem768Encaps, NoMlkem768, SymCrypto,
};
use subtle::ConstantTimeEq;
use zeroize::Zeroize;

use crate::ed25519::{
    AuthorizedKey, parse_openssh_ed25519_blob, parse_openssh_mldsa44_ed25519_blob, verify_ed25519,
    verify_ed25519_slices,
};
use crate::kex::{
    HOST_KEY_BLOB_LEN, KexAlg, KexError, MAX_SERVER_KEXINIT_LEN, SERVER_BANNER, SERVER_VERSION,
    derive_ciphers_with_alg, hash_ssh_mpint, hash_ssh_string, parse_client_kexinit_with_hybrid,
    write_ecdsa_sig_blob, write_host_key_blob, write_server_kexinit_with_hybrid,
};
use crate::sha512::sha512_slices;
use crate::wire::{
    AesGcmCipher, MAX_BANNER_LEN, MAX_SSH_PACKET, Reader, SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
    SSH_DISCONNECT_MAC_ERROR, SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE,
    SSH_DISCONNECT_PROTOCOL_ERROR, SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED,
    SSH_DISCONNECT_SERVICE_NOT_AVAILABLE, SSH_MSG_CHANNEL_CLOSE, SSH_MSG_CHANNEL_DATA,
    SSH_MSG_CHANNEL_EOF, SSH_MSG_CHANNEL_EXTENDED_DATA, SSH_MSG_CHANNEL_FAILURE,
    SSH_MSG_CHANNEL_OPEN, SSH_MSG_CHANNEL_OPEN_CONFIRMATION, SSH_MSG_CHANNEL_OPEN_FAILURE,
    SSH_MSG_CHANNEL_REQUEST, SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_WINDOW_ADJUST,
    SSH_MSG_DEBUG, SSH_MSG_DISCONNECT, SSH_MSG_GLOBAL_REQUEST, SSH_MSG_IGNORE,
    SSH_MSG_KEX_ECDH_INIT, SSH_MSG_KEX_ECDH_REPLY, SSH_MSG_KEXINIT, SSH_MSG_NEWKEYS,
    SSH_MSG_REQUEST_FAILURE, SSH_MSG_SERVICE_ACCEPT, SSH_MSG_SERVICE_REQUEST,
    SSH_MSG_UNIMPLEMENTED, SSH_MSG_USERAUTH_BANNER, SSH_MSG_USERAUTH_FAILURE,
    SSH_MSG_USERAUTH_PK_OK, SSH_MSG_USERAUTH_REQUEST, SSH_MSG_USERAUTH_SUCCESS,
    SSH_OPEN_ADMINISTRATIVELY_PROHIBITED,
    SSH_OPEN_UNKNOWN_CHANNEL_TYPE, WireError, Writer, decode_packet_in_place, encode_packet,
    encoded_packet_len,
};

/// RX ring buffer capacity: holds `4 (len) + 4_608 (max packet) + 16 (GCM tag) = 4_628 B` + headroom.
pub const RX_BUF_CAP: usize = MAX_SSH_PACKET + 32;

/// TX ring buffer capacity: fits any server control packet (including Phase 2 `USERAUTH_PK_OK`)
/// and chunked `CHANNEL_DATA` frames.
pub const TX_BUF_CAP: usize = 2_048;

/// Default inline `exec` / subsystem output buffer size (2.5 KiB; exceeds `bao-sftp` 2 KiB read chunk + framing).
pub const DEFAULT_EXEC_OUT_CAP: usize = 2_560;

/// Maximum `CHANNEL_DATA` payload bytes per transmitted SSH packet.
const MAX_TX_DATA_CHUNK: usize = 1_024;

/// Advertised local channel window & max packet size in `CHANNEL_OPEN_CONFIRMATION`.
const LOCAL_INITIAL_WINDOW: u32 = 16_384;
const LOCAL_WINDOW_REFILL_THRESHOLD: u32 = LOCAL_INITIAL_WINDOW / 2;
const LOCAL_MAX_PACKET: u32 = 4_096;

/// Minimum peer `maximum_packet_size` accepted in `SSH_MSG_CHANNEL_OPEN` (RFC 4254 §5.1).
const MIN_PEER_MAX_PACKET: u32 = 256;

/// Maximum failed authentication attempts before immediate disconnect.
pub const MAX_AUTH_ATTEMPTS: u8 = 6;

/// Maximum total `SSH_MSG_USERAUTH_REQUEST` messages (including `"none"` and `PK_OK` probes)
/// accepted per session before immediate disconnect.
pub const MAX_TOTAL_AUTH_REQUESTS: u8 = MAX_AUTH_ATTEMPTS * 2;

/// Maximum accepted SSH username length in bytes.
pub const MAX_USERNAME_LEN: usize = 64;

/// Maximum RFC 4252 §5.4 `SSH_MSG_USERAUTH_BANNER` payload length in bytes.
pub const MAX_USERAUTH_BANNER_LEN: usize = 1_536;

/// Result returned by [`SshCommandHandler::exec_command`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SshExecResult {
    /// Written `len` bytes into `out` buffer with `exit_code` (`0` = success).
    Inline { len: usize, exit_code: u32 },
}

/// Application callback for authenticated SSH `exec` command and optional `subsystem` dispatch.
pub trait SshCommandHandler {
    /// Execute an authenticated `exec` command (e.g. `"status"`, `"stats"`, `"help"`).
    fn exec_command(&mut self, username: &str, command: &str, out: &mut [u8]) -> SshExecResult;

    /// Open a named SSH subsystem (e.g. `"sftp"`). Return `true` to accept and transition
    /// the session channel into bidirectional subsystem mode, or `false` to reject.
    fn open_subsystem(&mut self, _username: &str, _subsystem: &str) -> bool {
        false
    }

    /// Feed incoming `SSH_MSG_CHANNEL_DATA` bytes into an active subsystem, optionally writing
    /// response bytes into `out`.
    ///
    /// Returns `Ok((consumed_in, written_out))` on success, or `Err(())` to close the subsystem.
    fn on_subsystem_data(&mut self, _data: &[u8], _out: &mut [u8]) -> Result<(usize, usize), ()> {
        Err(())
    }

    /// Poll an active subsystem for additional outgoing bytes (e.g., streaming SFTP read chunks).
    ///
    /// Returns `Ok(written_out)` (`0` if idle), or `Err(())` to close the subsystem cleanly.
    fn poll_subsystem_tx(&mut self, _out: &mut [u8]) -> Result<usize, ()> {
        Ok(0)
    }

    /// Called when the subsystem channel closes (on `CHANNEL_EOF`, `CHANNEL_CLOSE`,
    /// `SSH_MSG_DISCONNECT`, error, or [`SshSession::close_active_subsystem`]).
    fn close_subsystem(&mut self) {}
}

/// Non-blocking progress status returned by [`SshSession::poll`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SshPollStatus {
    /// No further progress possible until more RX bytes arrive or TX buffer is drained.
    Idle,
    /// State advanced and/or TX bytes were produced.
    Progress,
    /// Waiting for an asynchronous X25519/P-256 signing job or deferred ML-KEM-768 encapsulation.
    PendingCrypto,
    /// Session has closed cleanly (and all queued TX bytes have been drained).
    Closed,
}

/// Protocol and cryptographic errors returned by [`SshSession::poll`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SshError {
    BadBanner,
    Wire(WireError),
    Kex(KexError),
    StrictKexViolation,
    UnexpectedMessage,
    UnsupportedService,
    AuthFailedLimit,
    NoAuthorizedKeys,
    CryptoFault,
}

impl From<WireError> for SshError {
    #[inline]
    fn from(e: WireError) -> Self {
        Self::Wire(e)
    }
}

impl From<KexError> for SshError {
    #[inline]
    fn from(e: KexError) -> Self {
        Self::Kex(e)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum State {
    Init,
    WaitBanner,
    WaitKexInit,
    WaitKexEcdhInit,
    SubmitX25519,
    WaitX25519,
    SubmitP256Sign,
    WaitP256Sign,
    WaitClientNewKeys,
    WaitServiceRequest,
    UserAuth,
    Authenticated,
    Closing,
}

#[derive(Default)]
struct ChannelState {
    open: bool,
    peer_id: u32,
    peer_window: u32,
    peer_max_packet: u32,
    exec_started: bool,
    subsystem_active: bool,
    subsystem_closing: bool,
    pending_success: bool,
    out_len: usize,
    out_sent: usize,
    sub_rx_consumed: u32,
    sub_rx_offset: usize,
    sub_rx_end: usize,
    sub_rx_pkt_consumed: usize,
    exit_code: u32,
    exit_status_sent: bool,
    eof_sent: bool,
    local_closed: bool,
    peer_closed: bool,
}

/// Mutually exclusive per-phase scratch buffer (`mlkem_ct` during KEX, `exec_out` after auth).
///
/// Overlaid safely via a Rust `enum` (`#![forbid(unsafe_code)]`) so the 1,088-byte ML-KEM-768
/// ciphertext never adds to `size_of::<SshSession>()` alongside `exec_out`.
#[allow(clippy::large_enum_variant)]
enum PhaseScratch<const OUT_CAP: usize> {
    MlkemCt([u8; MLKEM768_CT_LEN]),
    ExecOut([u8; OUT_CAP]),
}

impl<const OUT_CAP: usize> PhaseScratch<OUT_CAP> {
    #[inline]
    fn zeroize(&mut self) {
        match self {
            Self::MlkemCt(b) => b.zeroize(),
            Self::ExecOut(b) => b.zeroize(),
        }
    }

    #[inline]
    fn mlkem_ct_mut(&mut self) -> &mut [u8; MLKEM768_CT_LEN] {
        if !matches!(self, Self::MlkemCt(_)) {
            self.zeroize();
            *self = Self::MlkemCt([0u8; MLKEM768_CT_LEN]);
        }
        match self {
            Self::MlkemCt(b) => b,
            Self::ExecOut(_) => unreachable!(),
        }
    }

    #[inline]
    fn mlkem_ct(&self) -> &[u8] {
        match self {
            Self::MlkemCt(b) => b,
            Self::ExecOut(_) => &[],
        }
    }

    #[inline]
    fn exec_out_mut(&mut self) -> &mut [u8; OUT_CAP] {
        if !matches!(self, Self::ExecOut(_)) {
            self.zeroize();
            *self = Self::ExecOut([0u8; OUT_CAP]);
        }
        match self {
            Self::ExecOut(b) => b,
            Self::MlkemCt(_) => unreachable!(),
        }
    }

    #[inline]
    fn exec_out(&self) -> &[u8] {
        match self {
            Self::ExecOut(b) => b,
            Self::MlkemCt(_) => &[],
        }
    }
}

/// Zero-heap, non-blocking SSH-2 server session (feed/poll/drain API).
///
/// Generic over inline `exec` / subsystem output buffer capacity `OUT_CAP` (default 2.5 KiB).
/// Unconditionally zeroizes all cryptographic keys, shared secrets, and buffers on `Drop`.
pub struct SshSession<const OUT_CAP: usize = DEFAULT_EXEC_OUT_CAP> {
    state: State,
    offer_hybrid_kex: bool,
    kex_alg: KexAlg,
    strict_kex: bool,
    skip_guessed_kex: bool,
    pending_userauth_banner: bool,
    none_probe_seen: bool,
    auth_failures: u8,
    total_auth_reqs: u8,
    rx_seq: u32,
    tx_seq: u32,

    // Async crypto job tracking
    x25519_job: Option<JobId>,
    p256_job: Option<JobId>,

    // KEX & session secrets (zeroized after KEX / on Drop)
    kex_hasher: Sha256,
    server_kex_cookie: [u8; 16],
    q_c: [u8; 32],
    q_s: [u8; 32],
    mlkem_ss: [u8; MLKEM768_SS_LEN],
    shared_k: [u8; 32],
    sig_digest: [u8; 32],
    session_id: [u8; 32],

    // Active / staged directional AEAD ciphers
    rx_cipher: Option<AesGcmCipher>,
    tx_cipher: Option<AesGcmCipher>,
    pending_rx_cipher: Option<AesGcmCipher>,

    // Authenticated username
    username: [u8; MAX_USERNAME_LEN],
    username_len: u8,

    // Single session channel state
    channel: ChannelState,

    // Transport RX/TX buffers + mutually exclusive KEX/exec scratch buffer
    rx_buf: [u8; RX_BUF_CAP],
    rx_len: usize,
    tx_buf: [u8; TX_BUF_CAP],
    tx_pos: usize,
    tx_len: usize,
    scratch: PhaseScratch<OUT_CAP>,
}

const _: () = assert!(core::mem::size_of::<SshSession>() <= 10_240);

impl<const OUT_CAP: usize> Default for SshSession<OUT_CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const OUT_CAP: usize> Drop for SshSession<OUT_CAP> {
    fn drop(&mut self) {
        self.kex_hasher.zeroize();
        self.server_kex_cookie.zeroize();
        self.q_c.zeroize();
        self.q_s.zeroize();
        self.mlkem_ss.zeroize();
        self.shared_k.zeroize();
        self.sig_digest.zeroize();
        self.session_id.zeroize();
        self.rx_cipher = None;
        self.tx_cipher = None;
        self.pending_rx_cipher = None;
        self.username.zeroize();
        self.rx_buf.zeroize();
        self.tx_buf.zeroize();
        self.scratch.zeroize();
    }
}

impl<const OUT_CAP: usize> SshSession<OUT_CAP> {
    /// Construct a fresh SSH-2 server session ready to emit its banner on the first `poll()`.
    pub fn new() -> Self {
        Self {
            state: State::Init,
            offer_hybrid_kex: false,
            kex_alg: KexAlg::Curve25519Sha256,
            strict_kex: false,
            skip_guessed_kex: false,
            pending_userauth_banner: false,
            none_probe_seen: false,
            auth_failures: 0,
            total_auth_reqs: 0,
            rx_seq: 0,
            tx_seq: 0,
            x25519_job: None,
            p256_job: None,
            kex_hasher: Sha256::new(),
            server_kex_cookie: [0u8; 16],
            q_c: [0u8; 32],
            q_s: [0u8; 32],
            mlkem_ss: [0u8; MLKEM768_SS_LEN],
            shared_k: [0u8; 32],
            sig_digest: [0u8; 32],
            session_id: [0u8; 32],
            rx_cipher: None,
            tx_cipher: None,
            pending_rx_cipher: None,
            username: [0u8; MAX_USERNAME_LEN],
            username_len: 0,
            channel: ChannelState::default(),
            rx_buf: [0u8; RX_BUF_CAP],
            rx_len: 0,
            tx_buf: [0u8; TX_BUF_CAP],
            tx_pos: 0,
            tx_len: 0,
            scratch: PhaseScratch::ExecOut([0u8; OUT_CAP]),
        }
    }

    /// Notify `handler.close_subsystem()` if a subsystem is currently active (e.g. before
    /// dropping an abruptly terminated TCP connection).
    pub fn close_active_subsystem<H: SshCommandHandler + ?Sized>(&mut self, handler: &mut H) {
        if self.channel.subsystem_active {
            self.channel.subsystem_active = false;
            handler.close_subsystem();
        }
    }

    /// Cancel any in-flight hardware crypto jobs before dropping or resetting the session.
    pub fn cancel_pending<X, S>(&mut self, x25519: &mut X, signer: &mut S)
    where
        X: AsyncX25519 + ?Sized,
        S: AsyncP256Sign + ?Sized,
    {
        if let Some(id) = self.x25519_job.take() {
            x25519.cancel_x25519(id);
        }
        if let Some(id) = self.p256_job.take() {
            signer.cancel_p256_sign(id);
        }
    }

    /// Free byte capacity remaining in the RX buffer.
    #[inline]
    pub const fn rx_free(&self) -> usize {
        RX_BUF_CAP - self.rx_len
    }

    /// Number of queued TX bytes waiting to be drained via [`Self::take_tx`].
    #[inline]
    pub const fn tx_pending(&self) -> usize {
        self.tx_len - self.tx_pos
    }

    /// Free byte capacity in the TX buffer (after compacting if empty).
    #[inline]
    fn tx_free(&self) -> usize {
        if self.tx_pos == self.tx_len {
            TX_BUF_CAP
        } else {
            TX_BUF_CAP - self.tx_len
        }
    }

    /// Feed raw bytes received from TCP into the session RX buffer.
    ///
    /// Returns the number of bytes accepted (`<= data.len()`).
    pub fn feed_rx(&mut self, data: &[u8]) -> usize {
        if self.state == State::Closing {
            return 0;
        }
        let n = data.len().min(RX_BUF_CAP - self.rx_len);
        if n > 0 {
            self.rx_buf[self.rx_len..self.rx_len + n].copy_from_slice(&data[..n]);
            self.rx_len += n;
        }
        n
    }

    /// Drain queued TX wire bytes into `dst`, returning bytes copied.
    pub fn take_tx(&mut self, dst: &mut [u8]) -> usize {
        let avail = self.tx_len - self.tx_pos;
        let n = avail.min(dst.len());
        if n > 0 {
            dst[..n].copy_from_slice(&self.tx_buf[self.tx_pos..self.tx_pos + n]);
            self.tx_pos += n;
            if self.tx_pos == self.tx_len {
                self.tx_pos = 0;
                self.tx_len = 0;
            }
        }
        n
    }

    /// Returns `true` once the session is closing AND all queued TX bytes have been drained.
    #[inline]
    pub const fn is_closed(&self) -> bool {
        matches!(self.state, State::Closing) && self.tx_pos == self.tx_len
    }

    /// Returns `true` as soon as session teardown has begun (even if a final `DISCONNECT`
    /// or `CHANNEL_CLOSE` packet is still waiting in TX).
    #[inline]
    pub const fn is_closing(&self) -> bool {
        matches!(self.state, State::Closing)
    }

    /// Returns `true` once the client has completed Ed25519 public-key authentication.
    #[inline]
    pub const fn is_authenticated(&self) -> bool {
        matches!(self.state, State::Authenticated)
    }

    /// Returns `true` if `kex-strict` (Terrapin defense) was negotiated with the peer.
    #[inline]
    pub const fn strict_kex_negotiated(&self) -> bool {
        self.strict_kex
    }

    /// Returns the negotiated key-exchange algorithm (`Curve25519Sha256` or `Mlkem768X25519Sha256`).
    #[inline]
    pub const fn negotiated_kex_alg(&self) -> KexAlg {
        self.kex_alg
    }

    /// Returns `true` when this session has negotiated `mlkem768x25519-sha256` and has buffered
    /// `SSH_MSG_KEX_HYBRID_INIT` waiting for BIO Cores `0..2`.
    #[inline]
    pub const fn is_waiting_mlkem(&self) -> bool {
        matches!(self.state, State::WaitKexEcdhInit)
            && matches!(self.kex_alg, KexAlg::Mlkem768X25519Sha256)
            && self.rx_len > 0
    }

    /// Returns the authenticated username, if authenticated.
    pub fn authenticated_user(&self) -> Option<&str> {
        if self.is_authenticated() {
            core::str::from_utf8(&self.username[..self.username_len as usize]).ok()
        } else {
            None
        }
    }

    /// Compact `tx_buf` if read cursor is non-zero.
    fn compact_tx(&mut self) {
        if self.tx_pos > 0 {
            let rem = self.tx_len - self.tx_pos;
            if rem > 0 {
                self.tx_buf.copy_within(self.tx_pos..self.tx_len, 0);
            }
            self.tx_pos = 0;
            self.tx_len = rem;
        }
    }

    /// Append raw bytes (used for version banner) to `tx_buf`.
    fn push_tx_raw(&mut self, data: &[u8]) -> Result<(), WireError> {
        self.compact_tx();
        if TX_BUF_CAP - self.tx_len < data.len() {
            return Err(WireError::BufferTooSmall);
        }
        self.tx_buf[self.tx_len..self.tx_len + data.len()].copy_from_slice(data);
        self.tx_len += data.len();
        Ok(())
    }

    /// Frame, optionally encrypt, and enqueue an SSH packet into `tx_buf`.
    #[inline(never)]
    fn send_packet<C: SymCrypto + ?Sized>(
        &mut self,
        payload: &[u8],
        sym: &mut C,
    ) -> Result<(), WireError> {
        self.compact_tx();
        let written = encode_packet(
            payload,
            self.tx_cipher.as_mut(),
            sym,
            &mut self.tx_buf[self.tx_len..],
        )?;
        self.tx_len += written;
        self.tx_seq = self.tx_seq.wrapping_add(1);
        Ok(())
    }

    /// Send a 5-byte SSH packet consisting of `(opcode: u8, val: u32)`.
    #[inline(never)]
    fn send_u32_packet<C: SymCrypto + ?Sized>(
        &mut self,
        opcode: u8,
        val: u32,
        sym: &mut C,
    ) -> Result<(), SshError> {
        let [b0, b1, b2, b3] = val.to_be_bytes();
        self.send_packet(&[opcode, b0, b1, b2, b3], sym)?;
        Ok(())
    }

    /// Send a 5-byte channel packet `(opcode, peer_id)` if `tx_buf` has enough space.
    fn try_send_channel_u32<C: SymCrypto + ?Sized>(
        &mut self,
        opcode: u8,
        sym: &mut C,
    ) -> Result<bool, SshError> {
        self.compact_tx();
        if self.tx_free() < encoded_packet_len(5, true) {
            return Ok(false);
        }
        self.send_u32_packet(opcode, self.channel.peer_id, sym)?;
        Ok(true)
    }

    /// Send an `SSH_MSG_CHANNEL_OPEN_FAILURE` packet with empty description and language tag.
    fn send_channel_open_failure<C: SymCrypto + ?Sized>(
        &mut self,
        sender_ch: u32,
        reason: u32,
        sym: &mut C,
    ) -> Result<(), SshError> {
        let mut out = [0u8; 20];
        let len = {
            let mut w = Writer::new(&mut out);
            w.write_u8(SSH_MSG_CHANNEL_OPEN_FAILURE)?;
            w.write_u32(sender_ch)?;
            w.write_u32(reason)?;
            w.write_string(b"")?;
            w.write_string(b"")?;
            w.len()
        };
        self.send_packet(&out[..len], sym)?;
        Ok(())
    }

    /// Reset pending subsystem RX cursors and optionally consume the retained packet from `rx_buf`.
    fn clear_pending_sub_rx(&mut self, consume: bool) {
        let pkt_consumed = self.channel.sub_rx_pkt_consumed;
        self.channel.sub_rx_offset = 0;
        self.channel.sub_rx_end = 0;
        self.channel.sub_rx_pkt_consumed = 0;
        if consume && pkt_consumed > 0 {
            self.consume_rx(pkt_consumed);
        }
    }

    /// Immediately volatile-zeroize KEX & handshake secrets without waiting for `Drop`.
    fn scrub_ephemeral_secrets(&mut self) {
        self.shared_k.zeroize();
        self.mlkem_ss.zeroize();
        self.scratch.zeroize();
        self.sig_digest.zeroize();
        self.kex_hasher.zeroize();
        self.server_kex_cookie.zeroize();
        self.q_c.zeroize();
        self.q_s.zeroize();
        self.pending_rx_cipher = None;
    }

    /// Best-effort enqueue `SSH_MSG_DISCONNECT`, enter `State::Closing`, and immediately scrub
    /// ephemeral secrets and active cipher keys.
    #[inline(never)]
    fn disconnect<C: SymCrypto + ?Sized>(&mut self, reason: u32, desc: &[u8], sym: &mut C) {
        if !matches!(self.state, State::Init | State::WaitBanner | State::Closing) {
            let mut payload = [0u8; 96];
            let mut w = Writer::new(&mut payload);
            if w.write_u8(SSH_MSG_DISCONNECT).is_ok()
                && w.write_u32(reason).is_ok()
                && w.write_string(desc).is_ok()
                && w.write_string(b"").is_ok()
            {
                let len = w.len();
                let _ = self.send_packet(&payload[..len], sym);
            }
        }
        self.state = State::Closing;
        self.scrub_ephemeral_secrets();
        self.rx_cipher = None;
        self.tx_cipher = None;
    }

    /// Consume `n` bytes from the front of `rx_buf`.
    fn consume_rx(&mut self, n: usize) {
        if n >= self.rx_len {
            self.rx_len = 0;
        } else {
            self.rx_buf.copy_within(n..self.rx_len, 0);
            self.rx_len -= n;
        }
    }

    /// Drive the SSH-2 session state machine forward without blocking (no userauth banner).
    #[inline]
    pub fn poll<X, S, C, H>(
        &mut self,
        x25519: &mut X,
        signer: &mut S,
        sym: &mut C,
        authorized_keys: &[AuthorizedKey],
        handler: &mut H,
    ) -> Result<SshPollStatus, SshError>
    where
        X: AsyncX25519 + ?Sized,
        S: AsyncP256Sign + ?Sized,
        C: SymCrypto + ?Sized,
        H: SshCommandHandler + ?Sized,
    {
        self.poll_with_banner(x25519, signer, sym, authorized_keys, None, handler)
    }

    /// Drive the SSH-2 session state machine forward without blocking, optionally emitting
    /// one encrypted RFC 4252 §5.4 `SSH_MSG_USERAUTH_BANNER` (opcode 53) immediately after
    /// `SSH_MSG_SERVICE_ACCEPT("ssh-userauth")` and before authentication completes.
    #[inline]
    pub fn poll_with_banner<X, S, C, H>(
        &mut self,
        x25519: &mut X,
        signer: &mut S,
        sym: &mut C,
        authorized_keys: &[AuthorizedKey],
        userauth_banner: Option<&[u8]>,
        handler: &mut H,
    ) -> Result<SshPollStatus, SshError>
    where
        X: AsyncX25519 + ?Sized,
        S: AsyncP256Sign + ?Sized,
        C: SymCrypto + ?Sized,
        H: SshCommandHandler + ?Sized,
    {
        self.poll_with_banner_and_mlkem(
            x25519,
            signer,
            sym,
            None::<&mut NoMlkem768>,
            false,
            authorized_keys,
            userauth_banner,
            handler,
        )
    }

    /// Drive the SSH-2 session state machine forward without blocking, optionally enabling
    /// hybrid post-quantum `mlkem768x25519-sha256` KEX when `mlkem` is `Some` and reports
    /// `is_available() == true`, and optionally emitting an encrypted `SSH_MSG_USERAUTH_BANNER`.
    ///
    /// When `mlkem_busy` is `true` (e.g. while BIO Cores `0..2` are executing an in-flight
    /// P-256 signature), `mlkem768x25519-sha256` is still advertised during `Init`/`WaitKexInit`,
    /// while any buffered `SSH_MSG_KEX_HYBRID_INIT` in `WaitKexEcdhInit` is deferred cleanly
    /// (returning `Ok(SshPollStatus::PendingCrypto)` without decoding or consuming it) until
    /// `mlkem_busy` clears.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub fn poll_with_banner_and_mlkem<X, S, C, M, H>(
        &mut self,
        x25519: &mut X,
        signer: &mut S,
        sym: &mut C,
        mut mlkem: Option<&mut M>,
        mlkem_busy: bool,
        authorized_keys: &[AuthorizedKey],
        userauth_banner: Option<&[u8]>,
        handler: &mut H,
    ) -> Result<SshPollStatus, SshError>
    where
        X: AsyncX25519 + ?Sized,
        S: AsyncP256Sign + ?Sized,
        C: SymCrypto + ?Sized,
        M: Mlkem768Encaps + ?Sized,
        H: SshCommandHandler + ?Sized,
    {
        let mut made_progress = false;

        loop {
            match self.state {
                State::Closing => {
                    return Ok(if self.tx_pending() == 0 {
                        SshPollStatus::Closed
                    } else if made_progress {
                        SshPollStatus::Progress
                    } else {
                        SshPollStatus::Idle
                    });
                }

                State::Init => {
                    self.offer_hybrid_kex = mlkem
                        .as_deref()
                        .is_some_and(Mlkem768Encaps::is_available);
                    if let Err(e) = self.send_init_kexinit(sym) {
                        self.disconnect(SSH_DISCONNECT_PROTOCOL_ERROR, b"init error", sym);
                        return Err(e);
                    }
                    self.state = State::WaitBanner;
                    made_progress = true;
                }

                State::WaitBanner => {
                    let scan_len = self.rx_len.min(MAX_BANNER_LEN);
                    if let Some(nl) = self.rx_buf[..scan_len].iter().position(|&b| b == b'\n') {
                        let line_end = if nl > 0 && self.rx_buf[nl - 1] == b'\r' {
                            nl - 1
                        } else {
                            nl
                        };
                        let v_c = &self.rx_buf[..line_end];
                        // Strict RFC 4253 §4.2 + strict-kex: client MUST start with "SSH-2.0-"
                        // with a non-empty softwareversion and no pre-banner lines, NUL, or CR.
                        if !v_c.starts_with(b"SSH-2.0-")
                            || v_c.len() <= 8
                            || v_c.contains(&0)
                            || v_c.contains(&b'\r')
                        {
                            self.disconnect(
                                SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED,
                                b"unsupported protocol version",
                                sym,
                            );
                            return Err(SshError::BadBanner);
                        }
                        hash_ssh_string(&mut self.kex_hasher, v_c);
                        hash_ssh_string(&mut self.kex_hasher, SERVER_VERSION);
                        self.consume_rx(nl + 1);
                        self.state = State::WaitKexInit;
                        made_progress = true;
                    } else if self.rx_len >= MAX_BANNER_LEN {
                        self.disconnect(
                            SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED,
                            b"banner too long",
                            sym,
                        );
                        return Err(SshError::BadBanner);
                    } else {
                        break;
                    }
                }

                State::SubmitX25519 => {
                    match self.try_submit_x25519(x25519) {
                        Ok(true) => {
                            self.state = State::WaitX25519;
                            made_progress = true;
                        }
                        Ok(false) => return Ok(SshPollStatus::PendingCrypto),
                        Err(e) => {
                            self.disconnect(
                                SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                                b"kex crypto error",
                                sym,
                            );
                            return Err(e);
                        }
                    }
                }

                State::WaitX25519 => {
                    let Some(job_id) = self.x25519_job else {
                        self.disconnect(SSH_DISCONNECT_KEY_EXCHANGE_FAILED, b"missing job", sym);
                        return Err(SshError::CryptoFault);
                    };
                    match x25519.poll_x25519(job_id) {
                        CryptoPoll::Pending => return Ok(SshPollStatus::PendingCrypto),
                        CryptoPoll::Ready(Err(_)) => {
                            self.x25519_job = None;
                            self.disconnect(
                                SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                                b"x25519 failed",
                                sym,
                            );
                            return Err(SshError::CryptoFault);
                        }
                        CryptoPoll::Ready(Ok(mut x25519_ss)) => {
                            self.x25519_job = None;
                            // Reject all-zero X25519 shared secret (RFC 8731 §3.1).
                            if bool::from(x25519_ss.ct_eq(&[0u8; 32])) {
                                x25519_ss.zeroize();
                                self.disconnect(
                                    SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                                    b"low-order key",
                                    sym,
                                );
                                return Err(SshError::Kex(KexError::LowOrderSharedSecret));
                            }

                            let finish_res = self.finish_x25519(&x25519_ss, sym);
                            x25519_ss.zeroize();
                            if let Err(e) = finish_res {
                                if !self.is_closing() {
                                    self.disconnect(
                                        SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                                        b"kex hash error",
                                        sym,
                                    );
                                }
                                return Err(e);
                            }
                            self.state = State::SubmitP256Sign;
                            made_progress = true;
                        }
                    }
                }

                State::SubmitP256Sign => match signer.submit_p256_sign(&self.sig_digest) {
                    Ok(job_id) => {
                        self.p256_job = Some(job_id);
                        self.sig_digest.zeroize();
                        self.state = State::WaitP256Sign;
                        made_progress = true;
                    }
                    Err(CryptoError::QueueFull) => return Ok(SshPollStatus::PendingCrypto),
                    Err(_) => {
                        self.sig_digest.zeroize();
                        self.disconnect(
                            SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                            b"host sign failed",
                            sym,
                        );
                        return Err(SshError::CryptoFault);
                    }
                },

                State::WaitP256Sign => {
                    // Ensure TX buffer has headroom for KEX_*_REPLY + NEWKEYS.
                    let need_tx = match self.kex_alg {
                        KexAlg::Curve25519Sha256 => 400,
                        KexAlg::Mlkem768X25519Sha256 => 1_500,
                    };
                    self.compact_tx();
                    if self.tx_free() < need_tx {
                        break;
                    }
                    let Some(job_id) = self.p256_job else {
                        self.disconnect(SSH_DISCONNECT_KEY_EXCHANGE_FAILED, b"missing job", sym);
                        return Err(SshError::CryptoFault);
                    };
                    match signer.poll_p256_sign(job_id) {
                        CryptoPoll::Pending => return Ok(SshPollStatus::PendingCrypto),
                        CryptoPoll::Ready(Err(_)) => {
                            self.p256_job = None;
                            self.disconnect(
                                SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                                b"host sign failed",
                                sym,
                            );
                            return Err(SshError::CryptoFault);
                        }
                        CryptoPoll::Ready(Ok(raw_sig_64)) => {
                            self.p256_job = None;
                            if let Err(e) = self.finish_p256_sign(&raw_sig_64, signer, sym) {
                                if !self.is_closing() {
                                    self.disconnect(
                                        SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                                        b"kex reply error",
                                        sym,
                                    );
                                }
                                return Err(e);
                            }
                            self.state = State::WaitClientNewKeys;
                            made_progress = true;
                        }
                    }
                }

                State::WaitKexInit
                | State::WaitKexEcdhInit
                | State::WaitClientNewKeys
                | State::WaitServiceRequest
                | State::UserAuth
                | State::Authenticated => {
                    // Emit RFC 4252 §5.4 SSH_MSG_USERAUTH_BANNER once right after SERVICE_ACCEPT,
                    // before processing any USERAUTH_REQUEST (encrypted, post-NEWKEYS).
                    if self.state == State::UserAuth && self.pending_userauth_banner {
                        if let Some(banner) = userauth_banner.filter(|b| !b.is_empty()) {
                            match self.try_send_userauth_banner(banner, sym) {
                                Ok(true) => made_progress = true,
                                Ok(false) => break,
                                Err(e) => {
                                    if !self.is_closing() {
                                        self.disconnect(
                                            SSH_DISCONNECT_PROTOCOL_ERROR,
                                            b"banner error",
                                            sym,
                                        );
                                    }
                                    return Err(e);
                                }
                            }
                        } else {
                            self.pending_userauth_banner = false;
                        }
                    }

                    // First, pump any pending chunked exec or bidirectional subsystem stream.
                    if self.state == State::Authenticated {
                        if self.channel.subsystem_active || self.channel.subsystem_closing {
                            let sub_rx_prog = self.pump_pending_subsystem_rx(handler);
                            if sub_rx_prog {
                                made_progress = true;
                            }
                            match self.pump_subsystem_tx(sym, handler, true) {
                                Ok(true) => made_progress = true,
                                Ok(false) => {}
                                Err(e) => {
                                    self.close_active_subsystem(handler);
                                    if !self.is_closing() {
                                        self.disconnect(
                                            SSH_DISCONNECT_PROTOCOL_ERROR,
                                            b"subsystem tx error",
                                            sym,
                                        );
                                    }
                                    return Err(e);
                                }
                            }
                            // If a decrypted CHANNEL_DATA packet still has unconsumed bytes in
                            // rx_buf, do not decode the next packet until the subsystem drains it.
                            if self.channel.sub_rx_offset < self.channel.sub_rx_end {
                                if sub_rx_prog {
                                    continue;
                                }
                                break;
                            }
                        } else if self.channel.exec_started {
                            match self.pump_exec_tx(sym) {
                                Ok(true) => made_progress = true,
                                Ok(false) => {}
                                Err(e) => {
                                    if !self.is_closing() {
                                        self.disconnect(
                                            SSH_DISCONNECT_PROTOCOL_ERROR,
                                            b"exec tx error",
                                            sym,
                                        );
                                    }
                                    return Err(e);
                                }
                            }
                        }
                    }

                    // Defer hybrid ML-KEM-768 encapsulation while BIO Cores 0..2 are busy with
                    // an in-flight P-256 job, without decoding, consuming, or failing the
                    // buffered `SSH_MSG_KEX_HYBRID_INIT` packet.
                    if self.state == State::WaitKexEcdhInit
                        && self.kex_alg == KexAlg::Mlkem768X25519Sha256
                        && mlkem_busy
                    {
                        return Ok(SshPollStatus::PendingCrypto);
                    }

                    // Apply TX backpressure before consuming the next RX packet so replies never drop.
                    let min_tx = match self.state {
                        State::UserAuth => 1_536, // fits even Phase 2 USERAUTH_PK_OK
                        State::WaitClientNewKeys
                        | State::WaitServiceRequest
                        | State::Authenticated => 128,
                        _ => 64,
                    };
                    self.compact_tx();
                    if self.tx_free() < min_tx {
                        break;
                    }

                    let decoded = match decode_packet_in_place(
                        &mut self.rx_buf,
                        self.rx_len,
                        self.rx_cipher.as_mut(),
                        sym,
                    ) {
                        Ok(Some(pkt)) => pkt,
                        Ok(None) => break,
                        Err(e) => {
                            self.close_active_subsystem(handler);
                            let reason = match e {
                                WireError::BadMac => SSH_DISCONNECT_MAC_ERROR,
                                _ => SSH_DISCONNECT_PROTOCOL_ERROR,
                            };
                            self.disconnect(reason, b"packet framing error", sym);
                            return Err(SshError::Wire(e));
                        }
                    };

                    let msg_seq = self.rx_seq;
                    self.rx_seq = self.rx_seq.wrapping_add(1);
                    let res = self.dispatch_packet(
                        decoded.payload_start,
                        decoded.payload_end,
                        decoded.consumed,
                        msg_seq,
                        signer,
                        sym,
                        mlkem.as_deref_mut(),
                        authorized_keys,
                        handler,
                    );
                    if self.channel.sub_rx_pkt_consumed == 0 {
                        self.consume_rx(decoded.consumed);
                    }
                    if let Err(e) = res {
                        self.close_active_subsystem(handler);
                        if !self.is_closing() {
                            self.disconnect(
                                SSH_DISCONNECT_PROTOCOL_ERROR,
                                b"malformed packet",
                                sym,
                            );
                        }
                        return Err(e);
                    }
                    made_progress = true;
                }
            }
        }

        Ok(if made_progress {
            SshPollStatus::Progress
        } else {
            SshPollStatus::Idle
        })
    }

    /// Outlined initial banner + server `SSH_MSG_KEXINIT` emission (keeps 256 B scratch off `poll_with_banner_and_mlkem`).
    #[inline(never)]
    fn send_init_kexinit<C: SymCrypto + ?Sized>(&mut self, sym: &mut C) -> Result<(), SshError> {
        self.push_tx_raw(SERVER_BANNER)?;
        sym.fill_random(&mut self.server_kex_cookie)
            .map_err(|_| SshError::CryptoFault)?;
        let mut kex_buf = [0u8; MAX_SERVER_KEXINIT_LEN];
        let kex_len = write_server_kexinit_with_hybrid(
            &self.server_kex_cookie,
            self.offer_hybrid_kex,
            &mut kex_buf,
        )?;
        self.send_packet(&kex_buf[..kex_len], sym)?;
        Ok(())
    }

    /// Outlined helper: hashes `str(K_S) || str(Q_C)` into `kex_hasher` directly from `rx_buf`
    /// so hybrid 1,216 B `Q_C` never needs to be stored in `SshSession` and `ks` stays off `dispatch_packet`.
    #[inline(never)]
    fn hash_host_key_and_qc<S: AsyncP256Sign + ?Sized>(
        &mut self,
        signer: &S,
        qc_start: usize,
        qc_end: usize,
    ) -> Result<(), SshError> {
        let pub_sec1 = signer.public_key_sec1();
        let mut ks = [0u8; HOST_KEY_BLOB_LEN];
        let ks_len = write_host_key_blob(&pub_sec1, &mut ks)?;
        hash_ssh_string(&mut self.kex_hasher, &ks[..ks_len]);
        hash_ssh_string(&mut self.kex_hasher, &self.rx_buf[qc_start..qc_end]);
        Ok(())
    }

    /// Outlined ML-KEM-768 encapsulation helper so its stack frame stays off `dispatch_packet`.
    #[inline(never)]
    fn run_mlkem_encaps<C: SymCrypto + ?Sized, M: Mlkem768Encaps + ?Sized>(
        sym: &mut C,
        mlkem: &mut M,
        ek: &[u8; MLKEM768_EK_LEN],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), SshError> {
        let mut seed32 = [0u8; 32];
        if sym.fill_random(&mut seed32).is_err() {
            seed32.zeroize();
            return Err(SshError::CryptoFault);
        }
        let res = mlkem.encaps(ek, &seed32, ct_out, ss_out);
        seed32.zeroize();
        match res {
            Ok(()) => Ok(()),
            Err(CryptoError::InvalidInput) => Err(SshError::Kex(KexError::InvalidClientKey)),
            Err(_) => Err(SshError::CryptoFault),
        }
    }

    /// Outlined X25519 completion: combines hybrid shared secret if needed, hashes `Q_S || K`,
    /// finalizes `session_id` in place (zeroizing `kex_hasher`), and computes `SHA-256(H)` for P-256 signing.
    #[inline(never)]
    fn finish_x25519<C: SymCrypto + ?Sized>(
        &mut self,
        x25519_ss: &[u8; 32],
        sym: &C,
    ) -> Result<(), SshError> {
        match self.kex_alg {
            KexAlg::Curve25519Sha256 => {
                self.shared_k = *x25519_ss;
                hash_ssh_string(&mut self.kex_hasher, &self.q_s);
                hash_ssh_mpint(&mut self.kex_hasher, &self.shared_k);
            }
            KexAlg::Mlkem768X25519Sha256 => {
                // K_raw = SHA-256(mlkem_ss[32] || x25519_ss[32])
                self.shared_k = sym.sha256_slices(&[&self.mlkem_ss, x25519_ss]);
                self.mlkem_ss.zeroize();
                // Q_S = ct[1088] || x25519_pk_s[32] (1,120 B)
                let qs_len = (MLKEM768_CT_LEN + 32) as u32;
                self.kex_hasher.update(&qs_len.to_be_bytes());
                self.kex_hasher.update(self.scratch.mlkem_ct());
                self.kex_hasher.update(&self.q_s);
                // Hybrid KEX encodes K_raw as SSH `string` (NOT `mpint`!)
                hash_ssh_string(&mut self.kex_hasher, &self.shared_k);
            }
        }

        self.kex_hasher.finalize_into_in_place(&mut self.session_id);

        // RFC 5656 §3.1.2: `ecdsa-sha2-nistp256` signs SHA-256(H).
        self.sig_digest = sym.sha256_slices(&[&self.session_id]);
        Ok(())
    }

    /// Outlined `KEX_ECDH_REPLY` / `KEX_HYBRID_REPLY` + `NEWKEYS` serialization and traffic key derivation.
    #[inline(never)]
    fn finish_p256_sign<S: AsyncP256Sign + ?Sized, C: SymCrypto + ?Sized>(
        &mut self,
        raw_sig_64: &[u8; 64],
        signer: &S,
        sym: &mut C,
    ) -> Result<(), SshError> {
        let pub_sec1 = signer.public_key_sec1();
        let mut ks = [0u8; HOST_KEY_BLOB_LEN];
        let ks_len = write_host_key_blob(&pub_sec1, &mut ks)?;
        let mut sig_blob = [0u8; 128];
        let sig_len = write_ecdsa_sig_blob(raw_sig_64, &mut sig_blob)?;

        let mut reply = [0u8; 1_408];
        let reply_len = {
            let mut w = Writer::new(&mut reply);
            w.write_u8(SSH_MSG_KEX_ECDH_REPLY)?;
            w.write_string(&ks[..ks_len])?;
            match self.kex_alg {
                KexAlg::Curve25519Sha256 => {
                    w.write_string(&self.q_s)?;
                }
                KexAlg::Mlkem768X25519Sha256 => {
                    w.write_u32((MLKEM768_CT_LEN + 32) as u32)?;
                    w.write_raw(self.scratch.mlkem_ct())?;
                    w.write_raw(&self.q_s)?;
                }
            }
            w.write_string(&sig_blob[..sig_len])?;
            w.len()
        };
        self.send_packet(&reply[..reply_len], sym)?;

        let derived = derive_ciphers_with_alg(
            &self.shared_k,
            &self.session_id,
            &self.session_id,
            self.kex_alg,
            sym,
        );
        self.shared_k.zeroize();
        self.mlkem_ss.zeroize();
        self.scratch.zeroize();
        self.q_c.zeroize();
        self.q_s.zeroize();
        self.server_kex_cookie.zeroize();

        // Send server SSH_MSG_NEWKEYS in cleartext, then activate TX AEAD.
        self.send_packet(&[SSH_MSG_NEWKEYS], sym)?;
        self.tx_cipher = Some(derived.tx);
        self.pending_rx_cipher = Some(derived.rx);
        if self.strict_kex {
            self.tx_seq = 0;
        }
        Ok(())
    }

    /// Outlined RFC 4252 §5.4 `SSH_MSG_USERAUTH_BANNER` emission (keeps 1,545 B banner scratch
    /// strictly inside this leaf frame rather than `poll_with_banner`).
    #[inline(never)]
    fn try_send_userauth_banner<C: SymCrypto + ?Sized>(
        &mut self,
        banner: &[u8],
        sym: &mut C,
    ) -> Result<bool, SshError> {
        let blen = banner.len().min(MAX_USERAUTH_BANNER_LEN);
        let payload_len = 1 + 4 + blen + 4;
        let need_wire = encoded_packet_len(payload_len, true);
        self.compact_tx();
        if self.tx_free() < need_wire {
            return Ok(false);
        }
        let mut pkt = [0u8; 9 + MAX_USERAUTH_BANNER_LEN];
        let len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_USERAUTH_BANNER)?;
            w.write_string(&banner[..blen])?;
            w.write_string(b"")?; // RFC 4252 §5.4 language tag
            w.len()
        };
        self.send_packet(&pkt[..len], sym)?;
        self.pending_userauth_banner = false;
        Ok(true)
    }

    /// Outlined helper to hash `str(I_S)` into `kex_hasher` (keeps 256 B `i_s` off `dispatch_packet`).
    #[inline(never)]
    fn hash_server_kexinit(&mut self) -> Result<(), SshError> {
        let mut i_s = [0u8; MAX_SERVER_KEXINIT_LEN];
        let i_s_len = write_server_kexinit_with_hybrid(
            &self.server_kex_cookie,
            self.offer_hybrid_kex,
            &mut i_s,
        )?;
        hash_ssh_string(&mut self.kex_hasher, &i_s[..i_s_len]);
        Ok(())
    }

    fn try_submit_x25519<X: AsyncX25519 + ?Sized>(
        &mut self,
        x25519: &mut X,
    ) -> Result<bool, SshError> {
        let (mut sk_s, q_s) = match x25519.generate_ephemeral() {
            Ok(pair) => pair,
            Err(CryptoError::QueueFull) => return Ok(false),
            Err(_) => return Err(SshError::CryptoFault),
        };
        let submit = x25519.submit_x25519(&sk_s, &self.q_c);
        sk_s.zeroize();
        match submit {
            Ok(job_id) => {
                self.q_s = q_s;
                self.x25519_job = Some(job_id);
                Ok(true)
            }
            Err(CryptoError::QueueFull) => Ok(false),
            Err(_) => Err(SshError::CryptoFault),
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn dispatch_packet<S, C, M, H>(
        &mut self,
        p_start: usize,
        p_end: usize,
        pkt_consumed: usize,
        msg_seq: u32,
        signer: &S,
        sym: &mut C,
        mlkem: Option<&mut M>,
        authorized_keys: &[AuthorizedKey],
        handler: &mut H,
    ) -> Result<(), SshError>
    where
        S: AsyncP256Sign + ?Sized,
        C: SymCrypto + ?Sized,
        M: Mlkem768Encaps + ?Sized,
        H: SshCommandHandler + ?Sized,
    {
        let msg_type = self.rx_buf[p_start];

        // Global peer disconnect handling.
        if msg_type == SSH_MSG_DISCONNECT {
            self.close_active_subsystem(handler);
            self.state = State::Closing;
            self.scrub_ephemeral_secrets();
            self.rx_cipher = None;
            self.tx_cipher = None;
            return Ok(());
        }

        // Strict-KEX (Terrapin CVE-2023-48795) enforcement during initial KEX:
        // Reject IGNORE / DEBUG / UNIMPLEMENTED before NEWKEYS completes!
        let in_initial_kex = matches!(
            self.state,
            State::WaitKexInit | State::WaitKexEcdhInit | State::WaitClientNewKeys
        );
        if in_initial_kex {
            if matches!(
                msg_type,
                SSH_MSG_IGNORE | SSH_MSG_DEBUG | SSH_MSG_UNIMPLEMENTED
            ) {
                self.disconnect(
                    SSH_DISCONNECT_PROTOCOL_ERROR,
                    b"strict-kex violation",
                    sym,
                );
                return Err(SshError::StrictKexViolation);
            }
        } else if matches!(
            msg_type,
            SSH_MSG_IGNORE | SSH_MSG_DEBUG | SSH_MSG_UNIMPLEMENTED
        ) {
            return Ok(());
        }

        match self.state {
            State::WaitKexInit => {
                if msg_type != SSH_MSG_KEXINIT {
                    self.disconnect(SSH_DISCONNECT_PROTOCOL_ERROR, b"expected KEXINIT", sym);
                    return Err(SshError::UnexpectedMessage);
                }
                let neg = match parse_client_kexinit_with_hybrid(
                    &self.rx_buf[p_start..p_end],
                    self.offer_hybrid_kex,
                ) {
                    Ok(n) => n,
                    Err(e) => {
                        self.disconnect(
                            SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                            b"kex negotiation failed",
                            sym,
                        );
                        return Err(SshError::Kex(e));
                    }
                };
                if neg.strict_kex && msg_seq != 0 {
                    self.disconnect(
                        SSH_DISCONNECT_PROTOCOL_ERROR,
                        b"strict-kex KEXINIT not first packet",
                        sym,
                    );
                    return Err(SshError::StrictKexViolation);
                }

                // Hash str(I_C) || str(I_S) into streaming KEX hasher.
                hash_ssh_string(&mut self.kex_hasher, &self.rx_buf[p_start..p_end]);
                self.hash_server_kexinit()?;

                self.kex_alg = neg.alg;
                self.strict_kex = neg.strict_kex;
                self.skip_guessed_kex = neg.skip_guessed_kex_packet;
                self.state = State::WaitKexEcdhInit;
                Ok(())
            }

            State::WaitKexEcdhInit => {
                if self.skip_guessed_kex {
                    self.skip_guessed_kex = false;
                    if (30..=49).contains(&msg_type) {
                        return Ok(());
                    }
                    self.disconnect(
                        SSH_DISCONNECT_PROTOCOL_ERROR,
                        b"invalid guessed kex packet",
                        sym,
                    );
                    return Err(SshError::UnexpectedMessage);
                }
                if msg_type != SSH_MSG_KEX_ECDH_INIT {
                    self.disconnect(
                        SSH_DISCONNECT_PROTOCOL_ERROR,
                        b"expected KEX_ECDH_INIT",
                        sym,
                    );
                    return Err(SshError::UnexpectedMessage);
                }
                let expected_len = match self.kex_alg {
                    KexAlg::Curve25519Sha256 => 32,
                    KexAlg::Mlkem768X25519Sha256 => MLKEM768_EK_LEN + 32,
                };
                let (qc_start, qc_end) = {
                    let mut r = Reader::new(&self.rx_buf[p_start + 1..p_end]);
                    let s = match r.read_string().and_then(|s| {
                        r.expect_eof()?;
                        Ok(s)
                    }) {
                        Ok(s) if s.len() == expected_len => s,
                        _ => {
                            self.disconnect(
                                SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                                b"invalid client kex key",
                                sym,
                            );
                            return Err(SshError::Kex(KexError::InvalidClientKey));
                        }
                    };
                    let end = p_start + 1 + r.pos();
                    (end - s.len(), end)
                };

                if self.kex_alg == KexAlg::Mlkem768X25519Sha256 {
                    let Some(m) = mlkem.filter(|m| m.is_available()) else {
                        self.disconnect(
                            SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                            b"mlkem unavailable",
                            sym,
                        );
                        return Err(SshError::CryptoFault);
                    };
                    let ek: &[u8; MLKEM768_EK_LEN] = self.rx_buf
                        [qc_start..qc_start + MLKEM768_EK_LEN]
                        .try_into()
                        .map_err(|_| SshError::Kex(KexError::InvalidClientKey))?;
                    if let Err(e) = Self::run_mlkem_encaps(
                        sym,
                        m,
                        ek,
                        self.scratch.mlkem_ct_mut(),
                        &mut self.mlkem_ss,
                    ) {
                        self.disconnect(
                            SSH_DISCONNECT_KEY_EXCHANGE_FAILED,
                            b"invalid client mlkem key",
                            sym,
                        );
                        return Err(e);
                    }
                    self.q_c
                        .copy_from_slice(&self.rx_buf[qc_start + MLKEM768_EK_LEN..qc_end]);
                } else {
                    self.q_c.copy_from_slice(&self.rx_buf[qc_start..qc_end]);
                }

                // Hash str(K_S) || str(Q_C) now while Q_C is in rx_buf.
                self.hash_host_key_and_qc(signer, qc_start, qc_end)?;

                self.state = State::SubmitX25519;
                Ok(())
            }

            State::WaitClientNewKeys => {
                if msg_type != SSH_MSG_NEWKEYS || (p_end - p_start) != 1 {
                    self.disconnect(SSH_DISCONNECT_PROTOCOL_ERROR, b"expected NEWKEYS", sym);
                    return Err(SshError::UnexpectedMessage);
                }
                self.rx_cipher = self.pending_rx_cipher.take();
                if self.strict_kex {
                    self.rx_seq = 0;
                }
                self.state = State::WaitServiceRequest;
                Ok(())
            }

            State::WaitServiceRequest => {
                if msg_type != SSH_MSG_SERVICE_REQUEST {
                    self.disconnect(
                        SSH_DISCONNECT_PROTOCOL_ERROR,
                        b"expected SERVICE_REQUEST",
                        sym,
                    );
                    return Err(SshError::UnexpectedMessage);
                }
                let mut r = Reader::new(&self.rx_buf[p_start + 1..p_end]);
                let svc = r.read_string()?;
                r.expect_eof()?;
                if svc != b"ssh-userauth" {
                    self.disconnect(
                        SSH_DISCONNECT_SERVICE_NOT_AVAILABLE,
                        b"service not available",
                        sym,
                    );
                    return Err(SshError::UnsupportedService);
                }
                let mut out = [0u8; 32];
                let len = {
                    let mut w = Writer::new(&mut out);
                    w.write_u8(SSH_MSG_SERVICE_ACCEPT)?;
                    w.write_string(b"ssh-userauth")?;
                    w.len()
                };
                self.send_packet(&out[..len], sym)?;
                self.pending_userauth_banner = true;
                self.state = State::UserAuth;
                Ok(())
            }

            State::UserAuth => {
                if msg_type != SSH_MSG_USERAUTH_REQUEST {
                    self.disconnect(
                        SSH_DISCONNECT_PROTOCOL_ERROR,
                        b"expected USERAUTH_REQUEST",
                        sym,
                    );
                    return Err(SshError::UnexpectedMessage);
                }
                self.handle_userauth(p_start, p_end, sym, authorized_keys)
            }

            State::Authenticated => {
                self.handle_connection_msg(p_start, p_end, pkt_consumed, msg_seq, sym, handler)
            }

            _ => Err(SshError::UnexpectedMessage),
        }
    }

    #[inline(never)]
    fn handle_userauth<C: SymCrypto + ?Sized>(
        &mut self,
        p_start: usize,
        p_end: usize,
        sym: &mut C,
        authorized_keys: &[AuthorizedKey],
    ) -> Result<(), SshError> {
        // Fail closed if no authorized keys are configured!
        if authorized_keys.is_empty() {
            self.disconnect(
                SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE,
                b"no authorized keys",
                sym,
            );
            return Err(SshError::NoAuthorizedKeys);
        }

        // MED-01: cap total USERAUTH_REQUEST messages (including "none" and PK_OK probes).
        self.total_auth_reqs = self.total_auth_reqs.saturating_add(1);
        if self.total_auth_reqs > MAX_TOTAL_AUTH_REQUESTS {
            self.disconnect(
                SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE,
                b"too many auth requests",
                sym,
            );
            return Err(SshError::AuthFailedLimit);
        }

        let payload = &self.rx_buf[p_start..p_end];
        let mut r = Reader::new(&payload[1..]);
        let username = r.read_string()?;
        let service = r.read_string()?;
        let method = r.read_string()?;

        if service != b"ssh-connection" {
            self.disconnect(
                SSH_DISCONNECT_SERVICE_NOT_AVAILABLE,
                b"unsupported service",
                sym,
            );
            return Err(SshError::UnsupportedService);
        }

        if method == b"none" {
            r.expect_eof()?;
            if !self.none_probe_seen {
                self.none_probe_seen = true;
                return self.send_userauth_failure(sym);
            }
            return self.record_auth_failure(sym);
        }

        let valid_user = !username.is_empty()
            && username.len() <= MAX_USERNAME_LEN
            && core::str::from_utf8(username).is_ok()
            && username.iter().all(|&b| b >= 0x20 && b != 0x7f);

        if method != b"publickey" || !valid_user {
            return self.record_auth_failure(sym);
        }

        let has_sig = r.read_bool()?;
        let alg = r.read_string()?;
        let alg_end = p_start + 1 + r.pos();
        let alg_start = alg_end - alg.len();
        let pk_blob = r.read_string()?;
        let blob_end = p_start + 1 + r.pos();
        let blob_start = blob_end - pk_blob.len();

        enum ParsedAuthKey<'a> {
            Ed25519([u8; 32]),
            Mldsa44Ed25519(&'a [u8; ssh_mldsa44::MLDSA44_PK_LEN], &'a [u8; 32]),
        }

        // Check Ed25519 or hybrid ML-DSA-44+Ed25519 key against allowlist in constant time
        // (scan ALL entries in `authorized_keys`).
        let parsed_pk = if alg == b"ssh-ed25519" {
            parse_openssh_ed25519_blob(pk_blob).map(ParsedAuthKey::Ed25519)
        } else if alg == b"ssh-mldsa44-ed25519" {
            parse_openssh_mldsa44_ed25519_blob(pk_blob)
                .map(|(ml, ed)| ParsedAuthKey::Mldsa44Ed25519(ml, ed))
        } else {
            None
        };
        let is_allowed = match parsed_pk {
            Some(ParsedAuthKey::Ed25519(ref pk)) => {
                let mut matched = subtle::Choice::from(0u8);
                for ak in authorized_keys {
                    matched |= ak.ct_eq_ed25519(pk);
                }
                bool::from(matched)
            }
            Some(ParsedAuthKey::Mldsa44Ed25519(ml_pk, ed_pk)) => {
                let mut matched = subtle::Choice::from(0u8);
                for ak in authorized_keys {
                    matched |= ak.ct_eq_mldsa44_ed25519(ml_pk, ed_pk);
                }
                bool::from(matched)
            }
            None => false,
        };

        if !has_sig {
            r.expect_eof()?;
            if is_allowed {
                return self.send_userauth_pk_ok(alg_start, alg_end, blob_start, blob_end, sym);
            }
            return self.record_auth_failure(sym);
        }

        // Signed authentication attempt (`has_sig == true`).
        let sig_blob = r.read_string()?;
        r.expect_eof()?;

        let sig_ok = if is_allowed {
            let mut sr = Reader::new(sig_blob);
            let parsed_sig = sr
                .read_string()
                .and_then(|sig_alg| {
                    let raw = sr.read_string()?;
                    sr.expect_eof()?;
                    Ok((sig_alg, raw))
                })
                .ok();
            if let Some((sig_alg, raw)) = parsed_sig {
                let sid_len = 32u32.to_be_bytes();
                let msg_byte = [SSH_MSG_USERAUTH_REQUEST];
                let user_len = (username.len() as u32).to_be_bytes();
                let svc_len = (service.len() as u32).to_be_bytes();
                let meth_len = 9u32.to_be_bytes();
                let true_byte = [1u8];
                let alg_len = (alg.len() as u32).to_be_bytes();
                let blob_len = (pk_blob.len() as u32).to_be_bytes();

                let parts: [&[u8]; 14] = [
                    &sid_len,
                    &self.session_id,
                    &msg_byte,
                    &user_len,
                    username,
                    &svc_len,
                    service,
                    &meth_len,
                    b"publickey",
                    &true_byte,
                    &alg_len,
                    alg,
                    &blob_len,
                    pk_blob,
                ];

                match parsed_pk {
                    Some(ParsedAuthKey::Ed25519(ref pk))
                        if sig_alg == b"ssh-ed25519" && raw.len() == 64 =>
                    {
                        let mut raw_64 = [0u8; 64];
                        raw_64.copy_from_slice(raw);
                        verify_ed25519_slices(pk, &parts, &raw_64).is_ok()
                    }
                    Some(ParsedAuthKey::Mldsa44Ed25519(ml_pk, ed_pk))
                        if sig_alg == b"ssh-mldsa44-ed25519"
                            && raw.len() == ssh_mldsa44::MLDSA44_SIG_LEN + 64 =>
                    {
                        Self::verify_mldsa44_ed25519_sig(ml_pk, ed_pk, &parts, raw)
                    }
                    _ => false,
                }
            } else {
                false
            }
        } else {
            false
        };

        if sig_ok {
            let ulen = username.len();
            let mut ucopy = [0u8; MAX_USERNAME_LEN];
            ucopy[..ulen].copy_from_slice(username);
            self.username = ucopy;
            self.username_len = ulen as u8;
            self.send_packet(&[SSH_MSG_USERAUTH_SUCCESS], sym)?;
            self.state = State::Authenticated;
            Ok(())
        } else {
            self.record_auth_failure(sym)
        }
    }

    /// Outlined OpenSSH 10.6 `ssh-mldsa44-ed25519` composite signature verifier.
    ///
    /// Computes `h = SHA-512(sig_data)`, builds `M' = build_composite_m_prime(&h)` (`127 B`),
    /// and verifies BOTH the Ed25519 half AND the ML-DSA-44 half (the latter in its own
    /// `#[inline(never)]` leaf frame so its ~8 KiB stack never overlaps banner/PK_OK/Ed25519).
    #[inline(never)]
    fn verify_mldsa44_ed25519_sig(
        mldsa44_pk: &[u8; ssh_mldsa44::MLDSA44_PK_LEN],
        ed25519_pk: &[u8; 32],
        sig_data_parts: &[&[u8]],
        raw_sig: &[u8],
    ) -> bool {
        let Ok(mldsa44_sig): Result<&[u8; ssh_mldsa44::MLDSA44_SIG_LEN], _> =
            raw_sig[..ssh_mldsa44::MLDSA44_SIG_LEN].try_into()
        else {
            return false;
        };
        let Ok(ed25519_sig): Result<&[u8; 64], _> =
            raw_sig[ssh_mldsa44::MLDSA44_SIG_LEN..].try_into()
        else {
            return false;
        };

        let h = sha512_slices(sig_data_parts);
        let m_prime = ssh_mldsa44::build_composite_m_prime(&h);
        if verify_ed25519(ed25519_pk, &m_prime, ed25519_sig).is_err() {
            return false;
        }
        Self::verify_mldsa44_half_outlined(mldsa44_pk, &m_prime, mldsa44_sig)
    }

    /// Separate `#[inline(never)]` leaf frame for FIPS 204 ML-DSA-44 verification (~8 KiB stack).
    #[inline(never)]
    fn verify_mldsa44_half_outlined(
        mldsa44_pk: &[u8; ssh_mldsa44::MLDSA44_PK_LEN],
        m_prime: &[u8; ssh_mldsa44::COMPOSITE_M_PRIME_LEN],
        mldsa44_sig: &[u8; ssh_mldsa44::MLDSA44_SIG_LEN],
    ) -> bool {
        ssh_mldsa44::verify_openssh_mldsa44_half(mldsa44_pk, m_prime, mldsa44_sig).is_ok()
    }

    /// Outlined `SSH_MSG_USERAUTH_PK_OK` reply so its 1,440 B scratch buffer (sized for Phase 2
    /// hybrid ML-DSA public keys) never lives on the `verify_ed25519_slices` stack path.
    #[inline(never)]
    fn send_userauth_pk_ok<C: SymCrypto + ?Sized>(
        &mut self,
        alg_start: usize,
        alg_end: usize,
        blob_start: usize,
        blob_end: usize,
        sym: &mut C,
    ) -> Result<(), SshError> {
        let mut pk_ok = [0u8; 1_440];
        let ok_len = {
            let alg = &self.rx_buf[alg_start..alg_end];
            let pk_blob = &self.rx_buf[blob_start..blob_end];
            let mut w = Writer::new(&mut pk_ok);
            w.write_u8(SSH_MSG_USERAUTH_PK_OK)?;
            w.write_string(alg)?;
            w.write_string(pk_blob)?;
            w.len()
        };
        self.send_packet(&pk_ok[..ok_len], sym)?;
        Ok(())
    }

    fn send_userauth_failure<C: SymCrypto + ?Sized>(&mut self, sym: &mut C) -> Result<(), SshError> {
        let mut out = [0u8; 32];
        let len = {
            let mut w = Writer::new(&mut out);
            w.write_u8(SSH_MSG_USERAUTH_FAILURE)?;
            w.write_string(b"publickey")?;
            w.write_bool(false)?;
            w.len()
        };
        self.send_packet(&out[..len], sym)?;
        Ok(())
    }

    fn record_auth_failure<C: SymCrypto + ?Sized>(&mut self, sym: &mut C) -> Result<(), SshError> {
        self.auth_failures = self.auth_failures.saturating_add(1);
        if self.auth_failures >= MAX_AUTH_ATTEMPTS {
            self.disconnect(
                SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE,
                b"too many authentication failures",
                sym,
            );
            return Err(SshError::AuthFailedLimit);
        }
        self.send_userauth_failure(sym)
    }

    #[inline(never)]
    fn handle_connection_msg<C, H>(
        &mut self,
        p_start: usize,
        p_end: usize,
        pkt_consumed: usize,
        msg_seq: u32,
        sym: &mut C,
        handler: &mut H,
    ) -> Result<(), SshError>
    where
        C: SymCrypto + ?Sized,
        H: SshCommandHandler + ?Sized,
    {
        let msg_type = self.rx_buf[p_start];
        let body = &self.rx_buf[p_start + 1..p_end];
        let mut r = Reader::new(body);

        match msg_type {
            SSH_MSG_GLOBAL_REQUEST => {
                let _req_name = r.read_string()?;
                let want_reply = r.read_bool()?;
                if want_reply {
                    self.send_packet(&[SSH_MSG_REQUEST_FAILURE], sym)?;
                }
                Ok(())
            }

            SSH_MSG_CHANNEL_OPEN => {
                let ch_type = r.read_string()?;
                let sender_ch = r.read_u32()?;
                let init_win = r.read_u32()?;
                let max_pkt = r.read_u32()?;

                if ch_type != b"session" {
                    return self.send_channel_open_failure(
                        sender_ch,
                        SSH_OPEN_UNKNOWN_CHANNEL_TYPE,
                        sym,
                    );
                }

                // RFC 4254 §6.1: "session" CHANNEL_OPEN carries no channel-specific trailing bytes.
                r.expect_eof()?;

                if self.channel.open || max_pkt < MIN_PEER_MAX_PACKET {
                    return self.send_channel_open_failure(
                        sender_ch,
                        SSH_OPEN_ADMINISTRATIVELY_PROHIBITED,
                        sym,
                    );
                }

                self.channel.open = true;
                self.channel.peer_id = sender_ch;
                self.channel.peer_window = init_win;
                self.channel.peer_max_packet = max_pkt;

                let mut out = [0u8; 32];
                let len = {
                    let mut w = Writer::new(&mut out);
                    w.write_u8(SSH_MSG_CHANNEL_OPEN_CONFIRMATION)?;
                    w.write_u32(sender_ch)?;
                    w.write_u32(0)?; // local channel id = 0
                    w.write_u32(LOCAL_INITIAL_WINDOW)?;
                    w.write_u32(LOCAL_MAX_PACKET)?;
                    w.len()
                };
                self.send_packet(&out[..len], sym)?;
                Ok(())
            }

            SSH_MSG_CHANNEL_REQUEST => {
                let recip = r.read_u32()?;
                let req_type = r.read_string()?;
                let want_reply = r.read_bool()?;

                if !self.channel.open || recip != 0 {
                    self.disconnect(SSH_DISCONNECT_PROTOCOL_ERROR, b"unknown channel", sym);
                    return Err(SshError::UnexpectedMessage);
                }

                if req_type == b"exec"
                    && !self.channel.exec_started
                    && !self.channel.subsystem_active
                    && !self.channel.subsystem_closing
                    && !self.channel.local_closed
                {
                    let cmd_bytes = r.read_string()?;
                    r.expect_eof()?;
                    if let Ok(cmd) = core::str::from_utf8(cmd_bytes) {
                        // Copy command slice out of rx_buf onto stack if short, or borrow cleanly
                        // via split borrows of self.rx_buf / self.username / self.exec_out.
                        let user = core::str::from_utf8(
                            &self.username[..self.username_len as usize],
                        )
                        .unwrap_or("");
                        let SshExecResult::Inline { len, exit_code } =
                            handler.exec_command(user, cmd, self.scratch.exec_out_mut());

                        self.channel.exec_started = true;
                        self.channel.pending_success = want_reply;
                        self.channel.out_len = len.min(OUT_CAP);
                        self.channel.out_sent = 0;
                        self.channel.exit_code = exit_code;
                        self.pump_exec_tx(sym)?;
                        return Ok(());
                    }
                } else if req_type == b"subsystem"
                    && !self.channel.exec_started
                    && !self.channel.subsystem_active
                    && !self.channel.subsystem_closing
                    && !self.channel.local_closed
                {
                    let sub_bytes = r.read_string()?;
                    r.expect_eof()?;
                    if let Ok(sub_name) = core::str::from_utf8(sub_bytes) {
                        let user = core::str::from_utf8(
                            &self.username[..self.username_len as usize],
                        )
                        .unwrap_or("");
                        if handler.open_subsystem(user, sub_name) {
                            self.channel.subsystem_active = true;
                            self.channel.subsystem_closing = false;
                            self.channel.pending_success = want_reply;
                            self.channel.out_len = 0;
                            self.channel.out_sent = 0;
                            self.channel.sub_rx_consumed = 0;
                            self.pump_subsystem_tx(sym, handler, false)?;
                            return Ok(());
                        }
                    }
                }

                // Reject shell, pty-req, unsupported subsystem, env, or duplicate exec cleanly.
                if want_reply {
                    self.send_u32_packet(SSH_MSG_CHANNEL_FAILURE, self.channel.peer_id, sym)?;
                }
                Ok(())
            }

            SSH_MSG_CHANNEL_WINDOW_ADJUST => {
                let recip = r.read_u32()?;
                let add = r.read_u32()?;
                r.expect_eof()?;
                if self.channel.open && recip == 0 {
                    self.channel.peer_window = self.channel.peer_window.saturating_add(add);
                    if self.channel.subsystem_active || self.channel.subsystem_closing {
                        self.pump_subsystem_tx(sym, handler, false)?;
                    } else {
                        self.pump_exec_tx(sym)?;
                    }
                }
                Ok(())
            }

            SSH_MSG_CHANNEL_DATA => {
                let recip = r.read_u32()?;
                let data = r.read_string()?;
                let data_end = p_start + 1 + r.pos();
                let data_start = data_end - data.len();
                r.expect_eof()?;
                if !self.channel.open || recip != 0 {
                    self.disconnect(SSH_DISCONNECT_PROTOCOL_ERROR, b"unknown channel", sym);
                    return Err(SshError::UnexpectedMessage);
                }
                if self.channel.subsystem_active && data_start < data_end {
                    self.compact_exec_out();
                    let free_start = self.channel.out_len;
                    match handler.on_subsystem_data(
                        &self.rx_buf[data_start..data_end],
                        &mut self.scratch.exec_out_mut()[free_start..],
                    ) {
                        Ok((consumed_in, written_out)) => {
                            let max_in = data_end - data_start;
                            let cin = consumed_in.min(max_in);
                            let wout = written_out.min(OUT_CAP - free_start);
                            self.channel.out_len += wout;
                            self.channel.sub_rx_consumed =
                                self.channel.sub_rx_consumed.saturating_add(cin as u32);
                            if cin < max_in {
                                // Retain unconsumed decrypted slice in rx_buf until subsystem drains it.
                                self.channel.sub_rx_offset = data_start + cin;
                                self.channel.sub_rx_end = data_end;
                                self.channel.sub_rx_pkt_consumed = pkt_consumed;
                            }
                            self.pump_subsystem_tx(sym, handler, false)?;
                        }
                        Err(()) => {
                            self.close_active_subsystem(handler);
                            self.channel.subsystem_closing = true;
                            self.pump_subsystem_tx(sym, handler, false)?;
                        }
                    }
                }
                Ok(())
            }

            SSH_MSG_CHANNEL_EXTENDED_DATA => {
                let recip = r.read_u32()?;
                let _data_type = r.read_u32()?;
                let _data = r.read_string()?;
                r.expect_eof()?;
                if !self.channel.open || recip != 0 {
                    self.disconnect(SSH_DISCONNECT_PROTOCOL_ERROR, b"unknown channel", sym);
                    return Err(SshError::UnexpectedMessage);
                }
                Ok(())
            }

            SSH_MSG_CHANNEL_EOF => {
                let recip = r.read_u32()?;
                r.expect_eof()?;
                if !self.channel.open || recip != 0 {
                    self.disconnect(SSH_DISCONNECT_PROTOCOL_ERROR, b"unknown channel", sym);
                    return Err(SshError::UnexpectedMessage);
                }
                if self.channel.subsystem_active {
                    self.close_active_subsystem(handler);
                    self.channel.subsystem_closing = true;
                    self.pump_subsystem_tx(sym, handler, false)?;
                }
                Ok(())
            }

            SSH_MSG_CHANNEL_CLOSE => {
                let recip = r.read_u32()?;
                r.expect_eof()?;
                if self.channel.open && recip == 0 {
                    self.close_active_subsystem(handler);
                    self.channel.subsystem_closing = false;
                    self.channel.peer_closed = true;
                    if !self.channel.local_closed {
                        self.send_u32_packet(SSH_MSG_CHANNEL_CLOSE, self.channel.peer_id, sym)?;
                        self.channel.local_closed = true;
                    }
                    if self.channel.local_closed && self.channel.peer_closed {
                        self.state = State::Closing;
                        self.scrub_ephemeral_secrets();
                        self.rx_cipher = None;
                        self.tx_cipher = None;
                    }
                }
                Ok(())
            }

            _ => self.send_u32_packet(SSH_MSG_UNIMPLEMENTED, msg_seq, sym),
        }
    }

    /// Drain buffered `exec_out` bytes into `SSH_MSG_CHANNEL_DATA` packets respecting
    /// `peer_window`, `peer_max_packet`, and `tx_buf` capacity.
    ///
    /// Returns `Ok(true)` if all buffered bytes were sent, or `Ok(false)` if stalled on
    /// peer window or TX buffer headroom.
    fn pump_channel_data_tx<C: SymCrypto + ?Sized>(
        &mut self,
        sym: &mut C,
        progressed: &mut bool,
    ) -> Result<bool, SshError> {
        while self.channel.out_sent < self.channel.out_len {
            if self.channel.peer_window == 0 {
                return Ok(false);
            }
            let max_peer_data = self.channel.peer_max_packet.saturating_sub(9).max(1) as usize;
            let remaining = self.channel.out_len - self.channel.out_sent;
            let chunk = remaining
                .min(MAX_TX_DATA_CHUNK)
                .min(self.channel.peer_window as usize)
                .min(max_peer_data);

            self.compact_tx();
            if self.tx_free() < encoded_packet_len(9 + chunk, true) {
                return Ok(false);
            }

            self.send_channel_data_chunk(chunk, sym)?;
            self.channel.out_sent += chunk;
            self.channel.peer_window -= chunk as u32;
            *progressed = true;
        }
        Ok(true)
    }

    /// Emit `exit-status`, `CHANNEL_EOF`, and `CHANNEL_CLOSE` as TX headroom allows,
    /// transitioning to `State::Closing` once both sides have closed.
    fn pump_channel_teardown<C: SymCrypto + ?Sized>(
        &mut self,
        exit_code: u32,
        sym: &mut C,
        progressed: &mut bool,
    ) -> Result<(), SshError> {
        if !self.channel.exit_status_sent {
            self.compact_tx();
            if self.tx_free() < encoded_packet_len(25, true) {
                return Ok(());
            }
            let mut out = [0u8; 32];
            let len = {
                let mut w = Writer::new(&mut out);
                w.write_u8(SSH_MSG_CHANNEL_REQUEST)?;
                w.write_u32(self.channel.peer_id)?;
                w.write_string(b"exit-status")?;
                w.write_bool(false)?;
                w.write_u32(exit_code)?;
                w.len()
            };
            self.send_packet(&out[..len], sym)?;
            self.channel.exit_status_sent = true;
            *progressed = true;
        }

        if !self.channel.eof_sent {
            if !self.try_send_channel_u32(SSH_MSG_CHANNEL_EOF, sym)? {
                return Ok(());
            }
            self.channel.eof_sent = true;
            *progressed = true;
        }

        if !self.channel.local_closed {
            if !self.try_send_channel_u32(SSH_MSG_CHANNEL_CLOSE, sym)? {
                return Ok(());
            }
            self.channel.local_closed = true;
            self.channel.subsystem_closing = false;
            *progressed = true;
        }

        if self.channel.local_closed && self.channel.peer_closed {
            self.state = State::Closing;
            self.scrub_ephemeral_secrets();
            self.rx_cipher = None;
            self.tx_cipher = None;
        }

        Ok(())
    }

    /// Stream queued `exec` response packets (`CHANNEL_SUCCESS`, chunked `CHANNEL_DATA`,
    /// `exit-status`, `CHANNEL_EOF`, `CHANNEL_CLOSE`) while respecting `tx_buf` and `peer_window`.
    #[inline(never)]
    fn pump_exec_tx<C: SymCrypto + ?Sized>(&mut self, sym: &mut C) -> Result<bool, SshError> {
        if !self.channel.exec_started {
            return Ok(false);
        }
        let mut progressed = false;

        if self.channel.pending_success {
            if !self.try_send_channel_u32(SSH_MSG_CHANNEL_SUCCESS, sym)? {
                return Ok(progressed);
            }
            self.channel.pending_success = false;
            progressed = true;
        }

        if !self.pump_channel_data_tx(sym, &mut progressed)? {
            return Ok(progressed);
        }

        self.pump_channel_teardown(self.channel.exit_code, sym, &mut progressed)?;
        Ok(progressed)
    }

    /// Compact `exec_out` so unsent bytes start at index 0.
    fn compact_exec_out(&mut self) {
        if self.channel.out_sent > 0 {
            let rem = self.channel.out_len.saturating_sub(self.channel.out_sent);
            if rem > 0 {
                self.scratch
                    .exec_out_mut()
                    .copy_within(self.channel.out_sent..self.channel.out_len, 0);
            }
            self.channel.out_sent = 0;
            self.channel.out_len = rem;
        }
    }

    /// Feed any buffered unconsumed `SSH_MSG_CHANNEL_DATA` slice in `rx_buf` into an active subsystem.
    fn pump_pending_subsystem_rx<H: SshCommandHandler + ?Sized>(&mut self, handler: &mut H) -> bool {
        if !self.channel.subsystem_active || self.channel.sub_rx_offset >= self.channel.sub_rx_end {
            return false;
        }
        self.compact_exec_out();
        let free_start = self.channel.out_len;
        let off = self.channel.sub_rx_offset;
        let end = self.channel.sub_rx_end;
        match handler.on_subsystem_data(
            &self.rx_buf[off..end],
            &mut self.scratch.exec_out_mut()[free_start..],
        ) {
            Ok((consumed_in, written_out)) => {
                let max_in = end - off;
                let cin = consumed_in.min(max_in);
                let wout = written_out.min(OUT_CAP - free_start);
                self.channel.out_len += wout;
                self.channel.sub_rx_offset += cin;
                self.channel.sub_rx_consumed =
                    self.channel.sub_rx_consumed.saturating_add(cin as u32);
                if self.channel.sub_rx_offset >= self.channel.sub_rx_end {
                    self.clear_pending_sub_rx(true);
                }
                cin > 0 || wout > 0
            }
            Err(()) => {
                self.clear_pending_sub_rx(true);
                self.close_active_subsystem(handler);
                self.channel.subsystem_closing = true;
                true
            }
        }
    }

    /// Stream bidirectional subsystem traffic (`CHANNEL_SUCCESS`, `CHANNEL_WINDOW_ADJUST` RX
    /// refill, chunked `CHANNEL_DATA`, `poll_subsystem_tx`, and clean `CHANNEL_EOF`/`CHANNEL_CLOSE`).
    #[inline(never)]
    fn pump_subsystem_tx<C: SymCrypto + ?Sized, H: SshCommandHandler + ?Sized>(
        &mut self,
        sym: &mut C,
        handler: &mut H,
        consume_pending_sub_rx: bool,
    ) -> Result<bool, SshError> {
        if !self.channel.subsystem_active && !self.channel.subsystem_closing {
            return Ok(false);
        }
        let mut progressed = false;

        if self.channel.pending_success {
            if !self.try_send_channel_u32(SSH_MSG_CHANNEL_SUCCESS, sym)? {
                return Ok(progressed);
            }
            self.channel.pending_success = false;
            progressed = true;
        }

        // Refill local receive window so large SFTP `put` uploads (> 64 KiB) never stall.
        if self.channel.subsystem_active
            && self.channel.sub_rx_consumed >= LOCAL_WINDOW_REFILL_THRESHOLD
        {
            self.compact_tx();
            if self.tx_free() >= encoded_packet_len(9, true) {
                let add = self.channel.sub_rx_consumed;
                let mut out = [0u8; 16];
                let len = {
                    let mut w = Writer::new(&mut out);
                    w.write_u8(SSH_MSG_CHANNEL_WINDOW_ADJUST)?;
                    w.write_u32(self.channel.peer_id)?;
                    w.write_u32(add)?;
                    w.len()
                };
                self.send_packet(&out[..len], sym)?;
                self.channel.sub_rx_consumed = 0;
                progressed = true;
            }
        }

        loop {
            if !self.pump_channel_data_tx(sym, &mut progressed)? {
                return Ok(progressed);
            }

            self.compact_exec_out();

            // Poll subsystem for additional outgoing data if still active and buffer has room.
            if self.channel.subsystem_active && self.channel.out_len < OUT_CAP {
                let free_start = self.channel.out_len;
                match handler.poll_subsystem_tx(&mut self.scratch.exec_out_mut()[free_start..]) {
                    Ok(0) => break,
                    Ok(n) => {
                        let written = n.min(OUT_CAP - free_start);
                        self.channel.out_len += written;
                        progressed = true;
                        continue;
                    }
                    Err(()) => {
                        self.clear_pending_sub_rx(consume_pending_sub_rx);
                        self.close_active_subsystem(handler);
                        self.channel.subsystem_closing = true;
                        progressed = true;
                        break;
                    }
                }
            }
            break;
        }

        if self.channel.subsystem_closing && self.channel.out_sent == self.channel.out_len {
            self.pump_channel_teardown(0, sym, &mut progressed)?;
        }

        Ok(progressed)
    }

    /// Outlined `SSH_MSG_CHANNEL_DATA` packet writer (keeps 1,033 B scratch off `pump_exec_tx`).
    #[inline(never)]
    fn send_channel_data_chunk<C: SymCrypto + ?Sized>(
        &mut self,
        chunk: usize,
        sym: &mut C,
    ) -> Result<(), SshError> {
        let mut pkt = [0u8; 9 + MAX_TX_DATA_CHUNK];
        let pkt_len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_CHANNEL_DATA)?;
            w.write_u32(self.channel.peer_id)?;
            w.write_string(&self.scratch.exec_out()[self.channel.out_sent..self.channel.out_sent + chunk])?;
            w.len()
        };
        self.send_packet(&pkt[..pkt_len], sym)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bao1x_rram_vault::SwP256Signer;
    use bao1x_zkne_sym::{Aes128CtrDrbg, ZkneSymCrypto};

    struct DummyX25519;
    impl AsyncX25519 for DummyX25519 {
        fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
            Ok(([0x22u8; 32], [0x33u8; 32]))
        }
        fn submit_x25519(&mut self, _sk: &[u8; 32], _peer: &[u8; 32]) -> Result<JobId, CryptoError> {
            Ok(JobId(1))
        }
        fn poll_x25519(&mut self, _id: JobId) -> CryptoPoll<[u8; 32]> {
            CryptoPoll::Ready(Ok([0x44u8; 32]))
        }
        fn cancel_x25519(&mut self, _id: JobId) {}
        fn queue_depth(&self) -> usize {
            0
        }
        fn queue_capacity(&self) -> usize {
            1
        }
    }

    struct DummyHandler;
    impl SshCommandHandler for DummyHandler {
        fn exec_command(&mut self, _u: &str, _c: &str, _out: &mut [u8]) -> SshExecResult {
            SshExecResult::Inline {
                len: 0,
                exit_code: 0,
            }
        }
    }

    fn test_sym() -> ZkneSymCrypto<Aes128CtrDrbg> {
        ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x5Au8; 64]))
    }

    fn test_signer() -> SwP256Signer<2> {
        let sk = [
            0xC9, 0xAF, 0xA9, 0xD8, 0x45, 0xBA, 0x75, 0x16, 0x6B, 0x5C, 0x21, 0x57, 0x67, 0xB1,
            0xD6, 0x93, 0x4E, 0x50, 0xC3, 0xDB, 0x36, 0xE8, 0x9B, 0x12, 0x7B, 0x8A, 0x62, 0x2B,
            0x12, 0x0F, 0x67, 0x21,
        ];
        SwP256Signer::from_secret_bytes(&sk).unwrap()
    }

    /// Put a session directly into `state` with cleartext framing for focused state-machine tests.
    fn session_in_state(state: State) -> SshSession<256> {
        let mut s = SshSession::<256>::new();
        s.state = state;
        s
    }

    fn feed_cleartext_pkt<const N: usize>(
        s: &mut SshSession<N>,
        payload: &[u8],
        sym: &mut ZkneSymCrypto<Aes128CtrDrbg>,
    ) {
        let mut wire = [0u8; 512];
        let n = encode_packet(payload, None, sym, &mut wire).unwrap();
        assert_eq!(s.feed_rx(&wire[..n]), n);
    }

    fn pop_cleartext_pkt<const N: usize>(
        s: &mut SshSession<N>,
        sym: &ZkneSymCrypto<Aes128CtrDrbg>,
    ) -> Option<(u8, [u8; 256], usize)> {
        let mut wire = [0u8; 512];
        let n = s.take_tx(&mut wire);
        if n == 0 {
            return None;
        }
        let dec = decode_packet_in_place(&mut wire, n, None, sym)
            .unwrap()
            .unwrap();
        let mut out = [0u8; 256];
        let plen = dec.payload_end - dec.payload_start;
        out[..plen].copy_from_slice(&wire[dec.payload_start..dec.payload_end]);
        Some((out[0], out, plen))
    }

    fn ed25519_pk_blob(pk: &[u8; 32]) -> [u8; 51] {
        let mut blob = [0u8; 51];
        let mut w = Writer::new(&mut blob);
        w.write_string(b"ssh-ed25519").unwrap();
        w.write_string(pk).unwrap();
        assert_eq!(w.len(), 51);
        blob
    }

    #[test]
    fn high01_malformed_userauth_and_service_req_enter_closing_and_queue_disconnect() {
        let mut sym = test_sym();
        let mut x25519 = DummyX25519;
        let mut signer = test_signer();
        let mut handler = DummyHandler;
        let keys = [AuthorizedKey::Ed25519([0x11u8; 32])];

        // Truncated USERAUTH_REQUEST (opcode 50 with truncated string length)
        let mut s = session_in_state(State::UserAuth);
        feed_cleartext_pkt(&mut s, &[SSH_MSG_USERAUTH_REQUEST, 0, 0, 0, 10, b'a'], &mut sym);
        let err = s
            .poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap_err();
        assert_eq!(err, SshError::Wire(WireError::Truncated));
        assert!(s.is_closing(), "HIGH-01: Err must enter State::Closing");
        let (opcode, body, plen) = pop_cleartext_pkt(&mut s, &sym).expect("must queue DISCONNECT");
        assert_eq!(opcode, SSH_MSG_DISCONNECT);
        let mut r = Reader::new(&body[1..plen]);
        assert_eq!(r.read_u32().unwrap(), SSH_DISCONNECT_PROTOCOL_ERROR);

        // Truncated SERVICE_REQUEST (opcode 5 with trailing garbage)
        let mut s2 = session_in_state(State::WaitServiceRequest);
        let mut p = [0u8; 32];
        let len = {
            let mut w = Writer::new(&mut p);
            w.write_u8(SSH_MSG_SERVICE_REQUEST).unwrap();
            w.write_string(b"ssh-userauth").unwrap();
            w.write_u8(0xFF).unwrap(); // trailing byte
            w.len()
        };
        feed_cleartext_pkt(&mut s2, &p[..len], &mut sym);
        let err = s2
            .poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap_err();
        assert_eq!(err, SshError::Wire(WireError::TrailingBytes));
        assert!(s2.is_closing());
        let (opcode, _, _) = pop_cleartext_pkt(&mut s2, &sym).expect("must queue DISCONNECT");
        assert_eq!(opcode, SSH_MSG_DISCONNECT);
    }

    #[test]
    fn med01_repeated_none_and_pk_ok_probes_terminate_session() {
        let mut sym = test_sym();
        let mut x25519 = DummyX25519;
        let mut signer = test_signer();
        let mut handler = DummyHandler;
        let pk = [0x22u8; 32];
        let keys = [AuthorizedKey::Ed25519(pk)];

        // Part A: Repeated "none" probes: 1st is free, next MAX_AUTH_ATTEMPTS trigger disconnect.
        let mut s = session_in_state(State::UserAuth);
        let mut none_pkt = [0u8; 64];
        let none_len = {
            let mut w = Writer::new(&mut none_pkt);
            w.write_u8(SSH_MSG_USERAUTH_REQUEST).unwrap();
            w.write_string(b"bao").unwrap();
            w.write_string(b"ssh-connection").unwrap();
            w.write_string(b"none").unwrap();
            w.len()
        };
        for i in 0..=MAX_AUTH_ATTEMPTS {
            feed_cleartext_pkt(&mut s, &none_pkt[..none_len], &mut sym);
            let res = s.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler);
            if i < MAX_AUTH_ATTEMPTS {
                assert!(res.is_ok(), "probe {i} should still return USERAUTH_FAILURE");
                let (op, _, _) = pop_cleartext_pkt(&mut s, &sym).unwrap();
                assert_eq!(op, SSH_MSG_USERAUTH_FAILURE);
            } else {
                assert_eq!(res, Err(SshError::AuthFailedLimit));
                assert!(s.is_closing());
                let (op, body, plen) = pop_cleartext_pkt(&mut s, &sym).unwrap();
                assert_eq!(op, SSH_MSG_DISCONNECT);
                let mut r = Reader::new(&body[1..plen]);
                assert_eq!(
                    r.read_u32().unwrap(),
                    SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE
                );
            }
        }

        // Part B: Repeated valid PK_OK probes (has_sig == false) hit MAX_TOTAL_AUTH_REQUESTS.
        let mut s2 = session_in_state(State::UserAuth);
        let blob = ed25519_pk_blob(&pk);
        let mut probe_pkt = [0u8; 128];
        let probe_len = {
            let mut w = Writer::new(&mut probe_pkt);
            w.write_u8(SSH_MSG_USERAUTH_REQUEST).unwrap();
            w.write_string(b"bao").unwrap();
            w.write_string(b"ssh-connection").unwrap();
            w.write_string(b"publickey").unwrap();
            w.write_bool(false).unwrap();
            w.write_string(b"ssh-ed25519").unwrap();
            w.write_string(&blob).unwrap();
            w.len()
        };
        for i in 1..=(MAX_TOTAL_AUTH_REQUESTS + 1) {
            feed_cleartext_pkt(&mut s2, &probe_pkt[..probe_len], &mut sym);
            let res = s2.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler);
            if i <= MAX_TOTAL_AUTH_REQUESTS {
                assert!(res.is_ok(), "PK_OK probe {i} should succeed");
                let (op, _, _) = pop_cleartext_pkt(&mut s2, &sym).unwrap();
                assert_eq!(op, SSH_MSG_USERAUTH_PK_OK);
            } else {
                assert_eq!(res, Err(SshError::AuthFailedLimit));
                assert!(s2.is_closing());
                let (op, body, plen) = pop_cleartext_pkt(&mut s2, &sym).unwrap();
                assert_eq!(op, SSH_MSG_DISCONNECT);
                let mut r = Reader::new(&body[1..plen]);
                assert_eq!(
                    r.read_u32().unwrap(),
                    SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE
                );
            }
        }
    }

    #[test]
    fn med02_disconnect_immediately_scrubs_secrets() {
        let mut sym = test_sym();
        let mut s = session_in_state(State::WaitP256Sign);
        s.shared_k = [0xABu8; 32];
        s.sig_digest = [0xCDu8; 32];
        s.server_kex_cookie = [0xEFu8; 16];
        s.disconnect(SSH_DISCONNECT_KEY_EXCHANGE_FAILED, b"abort", &mut sym);
        assert!(s.is_closing());
        assert_eq!(s.shared_k, [0u8; 32]);
        assert_eq!(s.sig_digest, [0u8; 32]);
        assert_eq!(s.server_kex_cookie, [0u8; 16]);
    }

    #[test]
    fn med03_and_info02_channel_open_and_recip_validation() {
        let mut sym = test_sym();
        let mut x25519 = DummyX25519;
        let mut signer = test_signer();
        let mut handler = DummyHandler;
        let keys = [AuthorizedKey::Ed25519([0x11u8; 32])];

        let mut s = session_in_state(State::Authenticated);

        // MED-03: max_pkt < MIN_PEER_MAX_PACKET (255) -> CHANNEL_OPEN_FAILURE(ADMIN_PROHIBITED)
        let mut pkt = [0u8; 64];
        let len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_CHANNEL_OPEN).unwrap();
            w.write_string(b"session").unwrap();
            w.write_u32(7).unwrap();
            w.write_u32(16384).unwrap();
            w.write_u32(MIN_PEER_MAX_PACKET - 1).unwrap();
            w.len()
        };
        feed_cleartext_pkt(&mut s, &pkt[..len], &mut sym);
        s.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap();
        assert!(!s.channel.open);
        let (op, body, plen) = pop_cleartext_pkt(&mut s, &sym).unwrap();
        assert_eq!(op, SSH_MSG_CHANNEL_OPEN_FAILURE);
        let mut r = Reader::new(&body[1..plen]);
        assert_eq!(r.read_u32().unwrap(), 7);
        assert_eq!(r.read_u32().unwrap(), SSH_OPEN_ADMINISTRATIVELY_PROHIBITED);

        // Valid max_pkt == MIN_PEER_MAX_PACKET succeeds
        let len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_CHANNEL_OPEN).unwrap();
            w.write_string(b"session").unwrap();
            w.write_u32(8).unwrap();
            w.write_u32(16384).unwrap();
            w.write_u32(MIN_PEER_MAX_PACKET).unwrap();
            w.len()
        };
        feed_cleartext_pkt(&mut s, &pkt[..len], &mut sym);
        s.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap();
        assert!(s.channel.open);
        let (op, _, _) = pop_cleartext_pkt(&mut s, &sym).unwrap();
        assert_eq!(op, SSH_MSG_CHANNEL_OPEN_CONFIRMATION);

        // INFO-02: CHANNEL_EOF with recip != 0 disconnects
        let len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_CHANNEL_EOF).unwrap();
            w.write_u32(99).unwrap();
            w.len()
        };
        feed_cleartext_pkt(&mut s, &pkt[..len], &mut sym);
        let err = s
            .poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap_err();
        assert_eq!(err, SshError::UnexpectedMessage);
        assert!(s.is_closing());

        // INFO-02: "session" CHANNEL_OPEN with trailing bytes -> TrailingBytes & Closing
        let mut s2 = session_in_state(State::Authenticated);
        let len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_CHANNEL_OPEN).unwrap();
            w.write_string(b"session").unwrap();
            w.write_u32(1).unwrap();
            w.write_u32(16384).unwrap();
            w.write_u32(4096).unwrap();
            w.write_u8(0xAA).unwrap(); // illegal trailing byte
            w.len()
        };
        feed_cleartext_pkt(&mut s2, &pkt[..len], &mut sym);
        let err = s2
            .poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap_err();
        assert_eq!(err, SshError::Wire(WireError::TrailingBytes));
        assert!(s2.is_closing());
    }

    #[test]
    fn low03_rejects_bad_banner_and_control_char_usernames() {
        let mut sym = test_sym();
        let mut x25519 = DummyX25519;
        let mut signer = test_signer();
        let mut handler = DummyHandler;
        let pk = [0x33u8; 32];
        let keys = [AuthorizedKey::Ed25519(pk)];

        // Empty softwareversion "SSH-2.0-\r\n"
        let mut s = session_in_state(State::WaitBanner);
        s.feed_rx(b"SSH-2.0-\r\n");
        assert_eq!(
            s.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler),
            Err(SshError::BadBanner)
        );
        assert!(s.is_closing());

        // Embedded CR "SSH-2.0-foo\rbar\r\n"
        let mut s2 = session_in_state(State::WaitBanner);
        s2.feed_rx(b"SSH-2.0-foo\rbar\r\n");
        assert_eq!(
            s2.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler),
            Err(SshError::BadBanner)
        );
        assert!(s2.is_closing());

        // Control chars in username (CR, LF, NUL, ESC, DEL) rejected even with valid key
        let blob = ed25519_pk_blob(&pk);
        for bad_user in [
            b"bao\r".as_slice(),
            b"bao\n".as_slice(),
            b"bao\0".as_slice(),
            b"bao\x1b".as_slice(),
            b"bao\x7f".as_slice(),
        ] {
            let mut s3 = session_in_state(State::UserAuth);
            let mut pkt = [0u8; 128];
            let len = {
                let mut w = Writer::new(&mut pkt);
                w.write_u8(SSH_MSG_USERAUTH_REQUEST).unwrap();
                w.write_string(bad_user).unwrap();
                w.write_string(b"ssh-connection").unwrap();
                w.write_string(b"publickey").unwrap();
                w.write_bool(false).unwrap();
                w.write_string(b"ssh-ed25519").unwrap();
                w.write_string(&blob).unwrap();
                w.len()
            };
            feed_cleartext_pkt(&mut s3, &pkt[..len], &mut sym);
            s3.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
                .unwrap();
            let (op, _, _) = pop_cleartext_pkt(&mut s3, &sym).unwrap();
            assert_eq!(
                op, SSH_MSG_USERAUTH_FAILURE,
                "control-char username must never receive PK_OK"
            );
        }
    }

    #[test]
    fn authorized_key_enum_stays_compact() {
        assert!(
            core::mem::size_of::<AuthorizedKey>() <= 48,
            "AuthorizedKey grew unexpectedly: {} bytes",
            core::mem::size_of::<AuthorizedKey>()
        );
    }

    #[test]
    fn subsystem_partial_consume_window_adjust_and_close() {
        struct PartialEchoSub {
            opened: bool,
            closed: bool,
            poll_extra: bool,
        }
        impl SshCommandHandler for PartialEchoSub {
            fn exec_command(&mut self, _u: &str, _c: &str, _out: &mut [u8]) -> SshExecResult {
                SshExecResult::Inline {
                    len: 0,
                    exit_code: 0,
                }
            }
            fn open_subsystem(&mut self, _username: &str, subsystem: &str) -> bool {
                if subsystem == "sftp" {
                    self.opened = true;
                    true
                } else {
                    false
                }
            }
            fn on_subsystem_data(
                &mut self,
                data: &[u8],
                out: &mut [u8],
            ) -> Result<(usize, usize), ()> {
                // Consume at most 4 bytes per call to exercise partial-consume backpressure!
                let n = data.len().min(4).min(out.len());
                out[..n].copy_from_slice(&data[..n]);
                Ok((n, n))
            }
            fn poll_subsystem_tx(&mut self, out: &mut [u8]) -> Result<usize, ()> {
                if self.poll_extra && out.len() >= 2 {
                    self.poll_extra = false;
                    out[0] = b'O';
                    out[1] = b'K';
                    Ok(2)
                } else {
                    Ok(0)
                }
            }
            fn close_subsystem(&mut self) {
                self.closed = true;
            }
        }

        let mut sym = test_sym();
        let mut x25519 = DummyX25519;
        let mut signer = test_signer();
        let mut handler = PartialEchoSub {
            opened: false,
            closed: false,
            poll_extra: true,
        };
        let keys = [AuthorizedKey::Ed25519([0x11u8; 32])];

        let mut s = session_in_state(State::Authenticated);
        s.channel.open = true;
        s.channel.peer_id = 42;
        s.channel.peer_window = 65_536;
        s.channel.peer_max_packet = 4_096;

        // Open subsystem("sftp")
        let mut pkt = [0u8; 64];
        let len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_CHANNEL_REQUEST).unwrap();
            w.write_u32(0).unwrap();
            w.write_string(b"subsystem").unwrap();
            w.write_bool(true).unwrap();
            w.write_string(b"sftp").unwrap();
            w.len()
        };
        feed_cleartext_pkt(&mut s, &pkt[..len], &mut sym);
        s.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap();
        assert!(handler.opened);
        assert!(s.channel.subsystem_active);

        // Drain CHANNEL_SUCCESS + poll_subsystem_tx ("OK")
        let mut saw_success = false;
        let mut echoed = [0u8; 64];
        let mut echoed_len = 0usize;
        let mut wire = [0u8; 2048];
        let n = s.take_tx(&mut wire);
        let mut off = 0;
        while off < n {
            let dec = decode_packet_in_place(&mut wire[off..n], n - off, None, &sym)
                .unwrap()
                .unwrap();
            let p = &wire[off + dec.payload_start..off + dec.payload_end];
            if p[0] == SSH_MSG_CHANNEL_SUCCESS {
                saw_success = true;
            } else if p[0] == SSH_MSG_CHANNEL_DATA {
                let mut r = Reader::new(&p[1..]);
                assert_eq!(r.read_u32().unwrap(), 42);
                let d = r.read_string().unwrap();
                echoed[echoed_len..echoed_len + d.len()].copy_from_slice(d);
                echoed_len += d.len();
            }
            off += dec.consumed;
        }
        assert!(saw_success);
        assert_eq!(&echoed[..echoed_len], b"OK");

        // Send 10 bytes of CHANNEL_DATA (requires 3 partial-consume calls: 4 + 4 + 2)
        let len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_CHANNEL_DATA).unwrap();
            w.write_u32(0).unwrap();
            w.write_string(b"0123456789").unwrap();
            w.len()
        };
        feed_cleartext_pkt(&mut s, &pkt[..len], &mut sym);
        s.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap();

        let mut data_out = [0u8; 64];
        let mut data_len = 0usize;
        let n = s.take_tx(&mut wire);
        let mut off = 0;
        while off < n {
            let dec = decode_packet_in_place(&mut wire[off..n], n - off, None, &sym)
                .unwrap()
                .unwrap();
            let p = &wire[off + dec.payload_start..off + dec.payload_end];
            assert_eq!(p[0], SSH_MSG_CHANNEL_DATA);
            let mut r = Reader::new(&p[1..]);
            assert_eq!(r.read_u32().unwrap(), 42);
            let d = r.read_string().unwrap();
            data_out[data_len..data_len + d.len()].copy_from_slice(d);
            data_len += d.len();
            off += dec.consumed;
        }
        assert_eq!(&data_out[..data_len], b"0123456789");

        // Send CHANNEL_EOF -> handler.close_subsystem() called, CHANNEL_EOF + CHANNEL_CLOSE sent
        let len = {
            let mut w = Writer::new(&mut pkt);
            w.write_u8(SSH_MSG_CHANNEL_EOF).unwrap();
            w.write_u32(0).unwrap();
            w.len()
        };
        feed_cleartext_pkt(&mut s, &pkt[..len], &mut sym);
        s.poll(&mut x25519, &mut signer, &mut sym, &keys, &mut handler)
            .unwrap();
        assert!(handler.closed);
        assert!(s.channel.eof_sent);
        assert!(s.channel.local_closed);
    }

    #[test]
    fn high2_mlkem_busy_defers_hybrid_kex_init_without_consuming_or_disconnecting() {
        struct CountingMlkem {
            encaps_calls: usize,
        }
        impl Mlkem768Encaps for CountingMlkem {
            fn encaps(
                &mut self,
                _ek: &[u8; MLKEM768_EK_LEN],
                _m: &[u8; 32],
                ct_out: &mut [u8; MLKEM768_CT_LEN],
                ss_out: &mut [u8; MLKEM768_SS_LEN],
            ) -> Result<(), CryptoError> {
                self.encaps_calls += 1;
                ct_out.fill(0x55);
                ss_out.fill(0x77);
                Ok(())
            }
        }

        let mut sym = test_sym();
        let mut x25519 = DummyX25519;
        let mut signer = test_signer();
        let mut mlkem = CountingMlkem { encaps_calls: 0 };
        let mut handler = DummyHandler;
        let keys = [AuthorizedKey::Ed25519([0x11u8; 32])];

        // 1. Even with mlkem_busy == true during Init, server still advertises mlkem768x25519-sha256.
        let mut s = SshSession::<256>::new();
        let res = s.poll_with_banner_and_mlkem(
            &mut x25519,
            &mut signer,
            &mut sym,
            Some(&mut mlkem),
            true,
            &keys,
            None,
            &mut handler,
        );
        assert_eq!(res, Ok(SshPollStatus::Progress));
        assert!(s.offer_hybrid_kex, "must advertise hybrid KEX when mlkem is available");
        assert_eq!(s.state, State::WaitBanner);
        let mut init_tx = [0u8; 512];
        let init_tx_len = s.take_tx(&mut init_tx);
        assert!(init_tx_len > SERVER_BANNER.len());
        assert!(
            init_tx[..init_tx_len]
                .windows(b"mlkem768x25519-sha256".len())
                .any(|w| w == b"mlkem768x25519-sha256"),
            "server KEXINIT must advertise mlkem768x25519-sha256 despite transient mlkem_busy"
        );

        // 2. Feed client banner + hybrid KEXINIT + SSH_MSG_KEX_HYBRID_INIT (opcode 30, 1216 B Q_C).
        assert_eq!(s.feed_rx(b"SSH-2.0-BusyDeferTest\r\n"), 23);

        let mut kex_payload = [0u8; 256];
        let kex_len = {
            let mut w = Writer::new(&mut kex_payload);
            w.write_u8(SSH_MSG_KEXINIT).unwrap();
            w.write_raw(&[0x12u8; 16]).unwrap();
            w.write_string(b"mlkem768x25519-sha256,kex-strict-c-v00@openssh.com")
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
        feed_cleartext_pkt(&mut s, &kex_payload[..kex_len], &mut sym);

        let mut hybrid_payload = [0u8; 1 + 4 + MLKEM768_EK_LEN + 32];
        let hybrid_plen = {
            let mut w = Writer::new(&mut hybrid_payload);
            w.write_u8(SSH_MSG_KEX_ECDH_INIT).unwrap();
            w.write_u32((MLKEM768_EK_LEN + 32) as u32).unwrap();
            w.write_raw(&[0x3Au8; MLKEM768_EK_LEN]).unwrap();
            w.write_raw(&[0x4Bu8; 32]).unwrap();
            w.len()
        };
        let mut hybrid_wire = [0u8; 1_536];
        let hybrid_wire_len =
            encode_packet(&hybrid_payload[..hybrid_plen], None, &mut sym, &mut hybrid_wire)
                .unwrap();
        assert_eq!(s.feed_rx(&hybrid_wire[..hybrid_wire_len]), hybrid_wire_len);

        // 3. Poll while mlkem_busy == true: banner + KEXINIT advance to WaitKexEcdhInit,
        //    then SSH_MSG_KEX_HYBRID_INIT is deferred with PendingCrypto (not consumed/failed).
        for attempt in 0..2 {
            let res = s.poll_with_banner_and_mlkem(
                &mut x25519,
                &mut signer,
                &mut sym,
                Some(&mut mlkem),
                true,
                &keys,
                None,
                &mut handler,
            );
            assert_eq!(
                res,
                Ok(SshPollStatus::PendingCrypto),
                "busy attempt {attempt} must return PendingCrypto"
            );
            assert!(!s.is_closing(), "must not disconnect while mlkem_busy");
            assert_eq!(s.state, State::WaitKexEcdhInit);
            assert_eq!(s.negotiated_kex_alg(), KexAlg::Mlkem768X25519Sha256);
            assert_eq!(mlkem.encaps_calls, 0, "must not call mlkem.encaps while busy");
            assert_eq!(
                s.rx_len, hybrid_wire_len,
                "buffered SSH_MSG_KEX_HYBRID_INIT must remain intact in rx_buf"
            );
            assert_eq!(s.rx_seq, 1, "deferred packet must not advance rx_seq");
            assert_eq!(s.tx_pending(), 0, "must not emit disconnect or reply while busy");
        }

        // 4. Poll again once mlkem_busy == false: PQ handshake completes cleanly!
        let res = s.poll_with_banner_and_mlkem(
            &mut x25519,
            &mut signer,
            &mut sym,
            Some(&mut mlkem),
            false,
            &keys,
            None,
            &mut handler,
        );
        assert_eq!(res, Ok(SshPollStatus::Progress));
        assert!(!s.is_closing());
        assert_eq!(mlkem.encaps_calls, 1, "mlkem.encaps must run exactly once");
        assert_eq!(s.rx_len, 0, "deferred packet must now be consumed");
        assert_eq!(s.state, State::WaitClientNewKeys);

        // Verify KEX_HYBRID_REPLY (opcode 31, 1,120 B Q_S) and server NEWKEYS (opcode 21).
        let mut tx_wire = [0u8; 2_048];
        let tx_n = s.take_tx(&mut tx_wire);
        let dec1 = decode_packet_in_place(&mut tx_wire[..tx_n], tx_n, None, &sym)
            .unwrap()
            .unwrap();
        let p1 = &tx_wire[dec1.payload_start..dec1.payload_end];
        assert_eq!(p1[0], SSH_MSG_KEX_ECDH_REPLY);
        let mut r1 = Reader::new(&p1[1..]);
        let _host_key = r1.read_string().unwrap();
        let qs = r1.read_string().unwrap();
        assert_eq!(qs.len(), MLKEM768_CT_LEN + 32);
        assert_eq!(&qs[..MLKEM768_CT_LEN], &[0x55u8; MLKEM768_CT_LEN]);
        let _sig = r1.read_string().unwrap();
        r1.expect_eof().unwrap();

        let rem = tx_n - dec1.consumed;
        let dec2 = decode_packet_in_place(&mut tx_wire[dec1.consumed..tx_n], rem, None, &sym)
            .unwrap()
            .unwrap();
        let p2 = &tx_wire[dec1.consumed + dec2.payload_start..dec1.consumed + dec2.payload_end];
        assert_eq!(p2, &[SSH_MSG_NEWKEYS]);

        // 5. Complete handshake with client NEWKEYS -> encrypted WaitServiceRequest.
        feed_cleartext_pkt(&mut s, &[SSH_MSG_NEWKEYS], &mut sym);
        let res = s.poll_with_banner_and_mlkem(
            &mut x25519,
            &mut signer,
            &mut sym,
            Some(&mut mlkem),
            false,
            &keys,
            None,
            &mut handler,
        );
        assert_eq!(res, Ok(SshPollStatus::Progress));
        assert_eq!(s.state, State::WaitServiceRequest);
        assert!(s.rx_cipher.is_some());
        assert!(s.tx_cipher.is_some());
    }
}
