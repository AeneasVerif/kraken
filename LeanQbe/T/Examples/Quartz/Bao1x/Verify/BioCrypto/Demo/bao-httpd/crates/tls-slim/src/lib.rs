#![no_std]
#![forbid(unsafe_code)]
//! Zero-alloc, native-async TLS 1.3-only server (RFC 8446) for Baochip-1x.
//!
//! - Single cipher suite: `TLS_AES_128_GCM_SHA256` (`0x1301`)
//! - Key exchange: `X25519` (`0x001d`) and optional hybrid post-quantum `X25519MLKEM768` (`0x11ec`),
//!   with `HelloRetryRequest` fallback
//! - Authentication: `ecdsa_secp256r1_sha256` (`0x0403`)
//! - Zero heap allocations: compact `EstablishedConn` (140 B) + transient `HandshakeSlot`
//!   + single shared 16.5 KiB `RecordScratch`.
//! - Native non-blocking offload via `bao_traits::{AsyncX25519, AsyncP256Sign, Mlkem768Encaps, SymCrypto}`.

pub mod handshake;
mod parse;
pub mod sha256;

use bao_traits::{CryptoError, SymCrypto};
use sha256::{Sha256, hkdf_expand_label_into, make_nonce, traffic_keys_into, zeroize};

pub use handshake::{DEFAULT_MAX_CH_FRAGMENTS, HandshakePoll, HandshakeSlot, MAX_HANDSHAKE_BUF};
pub use parse::{GROUP_X25519, GROUP_X25519MLKEM768};

/// Maximum RFC 8446 plaintext fragment length (16 KiB).
pub const MAX_TLS_PLAINTEXT: usize = 16_384;
/// Maximum RFC 8446 encrypted record payload length (`16384 + 256`).
pub const MAX_TLS_CIPHERTEXT: usize = 16_640;
/// 3-byte leading pad in [`RecordScratch`] so the 5-byte TLS record header at `buf[0..5]`
/// ends on a 4-byte boundary (`&buf[5]` is 4-byte aligned, `INFO-2`), enabling RV32IMAC
/// 32-bit word stores (`sw`) on Wave 5I fused TLS 1.3 record encryption without shifting
/// `buf[..]` indexing for callers.
pub const RECORD_SCRATCH_HEAD_PAD: usize = 3;
/// Shared 16.5 KiB scratch buffer payload length (`16_896 - 3 = 16_893` B, keeping
/// `size_of::<RecordScratch>() == 16_896` B while leaving 248 B headroom over `5 + MAX_TLS_CIPHERTEXT`).
pub const RECORD_SCRATCH_LEN: usize = 16_896 - RECORD_SCRATCH_HEAD_PAD;
/// Maximum consecutive peer-initiated TLS 1.3 `KeyUpdate` messages (BoringSSL `kMaxKeyUpdates = 32`).
/// Reset to 0 whenever non-empty `AppData` is received.
pub const MAX_PEER_KEY_UPDATES: u8 = 32;
/// Maximum consecutive empty encrypted records permitted (BoringSSL `kMaxEmptyRecords = 32`).
pub const MAX_EMPTY_RECORDS: u8 = 32;
/// Maximum consecutive TLS 1.3 `user_canceled` warning alerts discarded (BoringSSL `kMaxWarningAlerts = 4`).
pub const MAX_WARNING_ALERTS: u8 = 4;
/// Maximum RFC 8446 §4.6.1 session ticket lifetime (7 days = 604,800 seconds).
pub const MAX_TICKET_LIFETIME_SECS: u32 = 604_800;
/// Maximum stateless session tickets minted per ticket encryption key (strictly < 2^32 per NIST SP 800-38D §8.3).
pub const MAX_TICKETS_PER_KEY: u64 = 1 << 20;
/// Hard RFC 8446 §5.5 AES-128-GCM confidentiality limit per traffic key (`2^23 < 2^24.5` records).
pub const MAX_AES_GCM_RECORDS_PER_KEY: u64 = 1 << 23;
/// Soft threshold at which callers should proactively emit a server `KeyUpdate` before hitting the hard limit.
pub const KEY_UPDATE_SOFT_LIMIT: u64 = MAX_AES_GCM_RECORDS_PER_KEY - 1024;

pub const CT_CHANGE_CIPHER_SPEC: u8 = 20;
pub const CT_ALERT: u8 = 21;
pub const CT_HANDSHAKE: u8 = 22;
pub const CT_APPLICATION_DATA: u8 = 23;

/// Negotiated ALPN protocol.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum SelectedAlpn {
    None = 0,
    Http11 = 1,
    AcmeTls1 = 2,
}

impl SelectedAlpn {
    pub const fn as_bytes(self) -> &'static [u8] {
        match self {
            Self::None => b"",
            Self::Http11 => b"http/1.1",
            Self::AcmeTls1 => b"acme-tls/1",
        }
    }
}

/// TLS 1.3 server errors (zero-panic across all untrusted wire inputs).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TlsError {
    DecodeError,
    UnexpectedMessage,
    IllegalParameter,
    MissingExtension,
    UnsupportedExtension,
    UnrecognizedName,
    NoApplicationProtocol,
    ProtocolVersion,
    HandshakeFailure,
    MissingX25519Share,
    RecordOverflow,
    DecryptError,
    BadRecordMac,
    BufferTooSmall,
    SequenceOverflow,
    CryptoBusy,
    CryptoFault,
    PeerAlert(u8, u8),
}

impl TlsError {
    /// RFC 8446 alert description code corresponding to this error.
    pub const fn alert_description(self) -> u8 {
        match self {
            Self::UnexpectedMessage => 10,
            Self::BadRecordMac => 20,
            Self::RecordOverflow => 22,
            Self::HandshakeFailure | Self::MissingX25519Share => 40,
            Self::IllegalParameter => 47,
            Self::DecodeError => 50,
            Self::DecryptError => 51,
            Self::ProtocolVersion => 70,
            Self::MissingExtension => 109,
            Self::UnsupportedExtension => 110,
            Self::UnrecognizedName => 112,
            Self::NoApplicationProtocol => 120,
            _ => 80, // internal_error
        }
    }

    /// RFC 8446 §6.2 / BoringSSL `tls_record.cc:493`: returns `Some(alert)` when a fatal alert
    /// should be transmitted to the peer, or `None` for `PeerAlert`, `CryptoBusy`, and local `BufferTooSmall`.
    pub const fn alert_to_send(self) -> Option<u8> {
        match self {
            Self::PeerAlert(_, _) | Self::CryptoBusy | Self::BufferTooSmall => None,
            _ => Some(self.alert_description()),
        }
    }
}

impl From<CryptoError> for TlsError {
    fn from(e: CryptoError) -> Self {
        match e {
            CryptoError::QueueFull => Self::CryptoBusy,
            CryptoError::AuthFailed => Self::BadRecordMac,
            _ => Self::CryptoFault,
        }
    }
}

/// Stateless TLS 1.3 session ticket encryption key with 4-byte key identifier.
/// Intentionally NOT `Copy`; automatically zeroized on `Drop` (`BSSL-DIFF-4` DIFF-03 / `DIFF-5-07`).
#[derive(Clone)]
pub struct TicketKey {
    pub id: [u8; 4],
    pub key: [u8; 16],
}

impl TicketKey {
    /// Construct a ticket key with explicit 4-byte key identifier and 16-byte master key.
    pub const fn new(id: [u8; 4], key: [u8; 16]) -> Self {
        Self { id, key }
    }

    /// Construct a ticket key from a raw 16-byte key, deriving a deterministic 4-byte key ID
    /// via SHA-256 so rotated keys have distinct wire IDs without exposing raw key bytes.
    pub fn from_raw_key(key: [u8; 16]) -> Self {
        let mut h = Sha256::new();
        h.update(b"bao-tls13-tkt-id-v2");
        h.update(&key);
        let mut digest = h.finalize();
        let id = [digest[0], digest[1], digest[2], digest[3]];
        zeroize(&mut digest);
        Self { id, key }
    }
}

impl core::fmt::Debug for TicketKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TicketKey")
            .field("id", &self.id)
            .field("key", &"[REDACTED]")
            .finish()
    }
}

impl Drop for TicketKey {
    fn drop(&mut self) {
        zeroize(&mut self.key);
        zeroize(&mut self.id);
    }
}

/// Validated pre-serialized TLS 1.3 `Certificate` handshake message and its SHA-256 digest
/// (`XAUD-W3AB-M02`: opaque constructor enforces RFC 8446 §4.4.2 framing, headroom for
/// `EE || CertificateVerify || ServerFinished`, and atomic digest binding).
#[derive(Clone, Copy)]
pub struct PrebakedCertMsg<'a> {
    wire: &'a [u8],
    sha256: &'a [u8; 32],
}

impl<'a> PrebakedCertMsg<'a> {
    /// Maximum prebaked `Certificate` handshake message length leaving headroom inside
    /// `MAX_TLS_PLAINTEXT` for `EncryptedExtensions` (<=32 B), `CertificateVerify` (<=80 B),
    /// and `ServerFinished` (36 B).
    pub const MAX_WIRE_LEN: usize = MAX_TLS_PLAINTEXT - 148;

    /// Validate structural framing of `wire` as a non-empty RFC 8446 §4.4.2 `Certificate`
    /// handshake message and bind it with its precomputed SHA-256 digest.
    pub fn try_new(wire: &'a [u8], sha256: &'a [u8; 32]) -> Option<Self> {
        if wire.len() < 14 || wire.len() > Self::MAX_WIRE_LEN {
            return None;
        }
        if wire[0] != 0x0b || wire[4] != 0x00 {
            return None;
        }
        let body_len = ((wire[1] as usize) << 16) | ((wire[2] as usize) << 8) | (wire[3] as usize);
        if body_len != wire.len() - 4 || body_len < 10 {
            return None;
        }
        let entries_len =
            ((wire[5] as usize) << 16) | ((wire[6] as usize) << 8) | (wire[7] as usize);
        if entries_len != body_len - 4 || entries_len < 6 {
            return None;
        }
        // Walk certificate_list entries to verify exact framing and non-zero cert_data lengths.
        let mut p = 8usize;
        let end = wire.len();
        let mut count = 0usize;
        while p < end {
            if p + 3 > end {
                return None;
            }
            let clen =
                ((wire[p] as usize) << 16) | ((wire[p + 1] as usize) << 8) | (wire[p + 2] as usize);
            p += 3;
            if clen == 0 || p + clen + 2 > end {
                return None;
            }
            p += clen;
            let ext_len = ((wire[p] as usize) << 8) | (wire[p + 1] as usize);
            p += 2;
            if p + ext_len > end {
                return None;
            }
            p += ext_len;
            count += 1;
        }
        if count == 0 || p != end {
            return None;
        }
        // `LOW-01`: bind `sha256` cryptographically to `wire` once at construction time.
        if !sha256::ct_eq(&bao_traits::sha256::sha256(wire), sha256) {
            return None;
        }
        Some(Self { wire, sha256 })
    }

    #[inline]
    pub const fn wire(&self) -> &'a [u8] {
        self.wire
    }

    #[inline]
    pub const fn sha256(&self) -> &'a [u8; 32] {
        self.sha256
    }
}

/// Owned, pre-validated TLS 1.3 `Certificate` handshake message and SHA-256 digest
/// (`Helium #8 INFO-5`).
///
/// Validates RFC 8446 §4.4.2 framing ONCE on construction via [`PrebakedCertMsg::try_new`]
/// so servers can borrow [`Self::as_msg`] in O(1) on every `poll()` tick without
/// re-parsing DER framing. Generic over any byte container `B: AsRef<[u8]>` so
/// `tls-slim` remains strictly zero-`alloc` and `#![forbid(unsafe_code)]`.
#[derive(Debug, Clone)]
pub struct ValidatedPrebakedCert<B> {
    wire: B,
    sha256: [u8; 32],
}

impl<B: AsRef<[u8]>> ValidatedPrebakedCert<B> {
    /// Validate `wire` once and bind it atomically with its precomputed SHA-256 digest.
    pub fn try_new(wire: B, sha256: [u8; 32]) -> Option<Self> {
        PrebakedCertMsg::try_new(wire.as_ref(), &sha256)?;
        Some(Self { wire, sha256 })
    }

    /// Borrow as a validated [`PrebakedCertMsg`] in O(1) with zero re-parsing.
    #[inline]
    pub fn as_msg(&self) -> PrebakedCertMsg<'_> {
        PrebakedCertMsg {
            wire: self.wire.as_ref(),
            sha256: &self.sha256,
        }
    }

    #[inline]
    pub const fn sha256(&self) -> &[u8; 32] {
        &self.sha256
    }
}

/// Borrowed immutable server TLS configuration (zero secret copies; NOT `Copy`).
#[derive(Clone)]
pub struct ServerConfig<'a> {
    /// DER-encoded certificate chain (leaf first, optional intermediates next).
    pub cert_chain: &'a [&'a [u8]],
    /// Optional validated pre-serialized TLS 1.3 `Certificate` handshake message and SHA-256 digest
    /// (for non-ACME handshakes). Eliminates 2x full-chain SHA-256 hashes & copies per handshake
    /// while preserving mid-handshake cert-rotation detection (`OPT-3A` / `XAUD-W3AB-M02`).
    pub prebaked_cert_msg: Option<PrebakedCertMsg<'a>>,
    /// Optional ACME TLS-ALPN-01 validation certificate DER (`acme-tls/1`).
    pub acme_alpn_cert_der: Option<&'a [u8]>,
    /// Optional primary (current) ticket key for minting and opening stateless session tickets.
    pub ticket_key: Option<&'a TicketKey>,
    /// Optional previous ticket key accepted during rotation grace windows (open-only).
    pub prev_ticket_key: Option<&'a TicketKey>,
    /// Ticket validity window in seconds (default 3600, clamped to `<= 604_800` per RFC 8446 §4.6.1).
    pub ticket_lifetime_secs: u32,
    /// Number of tickets already minted under `ticket_key` (enforces `MAX_TICKETS_PER_KEY`).
    pub ticket_issued_count: u64,
    /// Current wall-clock Unix seconds (`0` = clock unsynced; refuses issuing and accepting tickets).
    pub now_unix_secs: u64,
}

impl<'a> ServerConfig<'a> {
    pub const fn new(cert_chain: &'a [&'a [u8]]) -> Self {
        Self {
            cert_chain,
            prebaked_cert_msg: None,
            acme_alpn_cert_der: None,
            ticket_key: None,
            prev_ticket_key: None,
            ticket_lifetime_secs: 3600,
            ticket_issued_count: 0,
            now_unix_secs: 0,
        }
    }
}

/// Single shared 16.5 KiB record encrypt/decrypt scratch buffer (one per server, NOT per conn!).
///
/// `#[repr(C, align(4))]` places `_align_pad` at byte offsets `0..3` and `buf` at offset `3`,
/// so `&mut buf[5..]` (the AES-128-GCM ciphertext destination in [`encrypt_record_with_key`]
/// and [`EstablishedConn::encrypt_app_data_in_scratch`]) starts at struct offset `8` (`& 3 == 0`),
/// giving 4× fewer stores (`sw` vs `sb`) on RV32IMAC while keeping `buf[..n]` indexing unchanged.
#[repr(C, align(4))]
pub struct RecordScratch {
    _align_pad: [u8; RECORD_SCRATCH_HEAD_PAD],
    pub buf: [u8; RECORD_SCRATCH_LEN],
}

impl RecordScratch {
    pub const fn new() -> Self {
        Self {
            _align_pad: [0u8; RECORD_SCRATCH_HEAD_PAD],
            buf: [0u8; RECORD_SCRATCH_LEN],
        }
    }
}

impl Default for RecordScratch {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for RecordScratch {
    fn drop(&mut self) {
        zeroize(&mut self._align_pad);
        zeroize(&mut self.buf);
    }
}

/// Result of decrypting one TLS 1.3 record from an established connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecryptEvent {
    /// Need at least `usize` bytes in `wire` before a full TLS record is present.
    NeedMoreData(usize),
    /// Decrypted application data sits in `scratch.buf[..len]`.
    AppData { consumed: usize, len: usize },
    /// Peer rotated its application traffic keys via `KeyUpdate`.
    KeyUpdated {
        consumed: usize,
        reply_requested: bool,
    },
    /// Peer sent `close_notify` alert.
    CloseNotify { consumed: usize },
    /// Record was validly authenticated and consumed without yielding application data
    /// (e.g., discarded `user_canceled` warning alert or partial fragmented `KeyUpdate`).
    Ignored { consumed: usize },
}

pub(crate) enum AlertAction {
    CloseNotify,
    DiscardWarning,
    Fatal(TlsError),
}

/// Shared TLS 1.3 alert classification matching BoringSSL `ssl/tls_record.cc:462-500`.
#[cold]
#[inline(never)]
pub(crate) fn classify_tls13_alert(level: u8, desc: u8, warning_count: &mut u8) -> AlertAction {
    match (level, desc) {
        (1, 0) => AlertAction::CloseNotify,
        (1, 90) => {
            // RFC 8446 §6.1 / BoringSSL `tls_record.cc:475-487`: discard up to 4 `user_canceled` warnings.
            *warning_count = warning_count.saturating_add(1);
            if *warning_count > MAX_WARNING_ALERTS {
                AlertAction::Fatal(TlsError::UnexpectedMessage)
            } else {
                AlertAction::DiscardWarning
            }
        }
        (1, _) => AlertAction::Fatal(TlsError::DecodeError),
        (2, d) => AlertAction::Fatal(TlsError::PeerAlert(2, d)),
        (_, _) => AlertAction::Fatal(TlsError::IllegalParameter),
    }
}

const FLAG_RESUMED: u8 = 0x01;
const FLAG_PEER_CLOSED: u8 = 0x02;
const FLAG_LOCAL_CLOSED: u8 = 0x04;
const FLAG_FATAL_READ: u8 = 0x08;
const FLAG_FATAL_WRITE: u8 = 0x10;
const FLAG_KEY_UPDATE_PENDING: u8 = 0x20;
const FLAG_PQ_X25519MLKEM768: u8 = 0x40;

/// Compact established TLS 1.3 connection state (140 bytes, zero heap allocations).
/// Supports full AES-128-GCM record protection, fragmented RFC 8446 KeyUpdate,
/// encrypted fatal alerts, fail-closed fatal poisoning, and CloseNotify.
pub struct EstablishedConn {
    client_key: [u8; 16],
    client_iv: [u8; 12],
    server_key: [u8; 16],
    server_iv: [u8; 12],
    client_app_secret: [u8; 32],
    server_app_secret: [u8; 32],
    /// RFC 8446 §5.5 enforces `MAX_AES_GCM_RECORDS_PER_KEY = 2^23`, which fits in `u32`
    /// with 512× headroom while shrinking `EstablishedConn` from 152 B to 140 B (4-byte aligned).
    client_seq: u32,
    server_seq: u32,
    alpn: SelectedAlpn,
    flags: u8,
    key_updates_rx: u8,
    empty_records_rx: u8,
    warning_alerts_rx: u8,
    ku_buf: [u8; 5],
    ku_len: u8,
}

const _: () = assert!(core::mem::size_of::<EstablishedConn>() <= 140);
const _: () = assert!(
    core::mem::size_of::<Option<EstablishedConn>>() == core::mem::size_of::<EstablishedConn>()
);

impl EstablishedConn {
    #[inline(never)]
    pub(crate) fn new(
        sym: &dyn SymCrypto,
        client_app_secret: &[u8; 32],
        server_app_secret: &[u8; 32],
        alpn: SelectedAlpn,
        resumed: bool,
        pq_hybrid: bool,
    ) -> Self {
        let mut flags = 0u8;
        if resumed {
            flags |= FLAG_RESUMED;
        }
        if pq_hybrid {
            flags |= FLAG_PQ_X25519MLKEM768;
        }
        let mut conn = Self {
            client_key: [0u8; 16],
            client_iv: [0u8; 12],
            server_key: [0u8; 16],
            server_iv: [0u8; 12],
            client_app_secret: *client_app_secret,
            server_app_secret: *server_app_secret,
            client_seq: 0,
            server_seq: 0,
            alpn,
            flags,
            key_updates_rx: 0,
            empty_records_rx: 0,
            warning_alerts_rx: 0,
            ku_buf: [0u8; 5],
            ku_len: 0,
        };
        // Populate traffic keys/IVs in-place (`Neon #34 Rank 2`: eliminates 56 B unzeroized stack copies).
        traffic_keys_into(
            sym,
            &conn.client_app_secret,
            &mut conn.client_key,
            &mut conn.client_iv,
        );
        traffic_keys_into(
            sym,
            &conn.server_app_secret,
            &mut conn.server_key,
            &mut conn.server_iv,
        );
        conn
    }

    pub const fn alpn(&self) -> SelectedAlpn {
        self.alpn
    }

    pub const fn is_resumed(&self) -> bool {
        (self.flags & FLAG_RESUMED) != 0
    }

    /// Returns `true` if this connection negotiated hybrid post-quantum `X25519MLKEM768` (`0x11EC`).
    pub const fn is_pq_hybrid(&self) -> bool {
        (self.flags & FLAG_PQ_X25519MLKEM768) != 0
    }

    /// Returns the negotiated TLS 1.3 `NamedGroup` (`GROUP_X25519MLKEM768` or `GROUP_X25519`).
    pub const fn negotiated_group(&self) -> u16 {
        if self.is_pq_hybrid() {
            GROUP_X25519MLKEM768
        } else {
            GROUP_X25519
        }
    }

    pub const fn is_peer_closed(&self) -> bool {
        (self.flags & FLAG_PEER_CLOSED) != 0
    }

    pub const fn is_local_closed(&self) -> bool {
        (self.flags & FLAG_LOCAL_CLOSED) != 0
    }

    pub const fn is_fatal(&self) -> bool {
        (self.flags & (FLAG_FATAL_READ | FLAG_FATAL_WRITE)) != 0
    }

    pub const fn client_seq(&self) -> u64 {
        self.client_seq as u64
    }

    pub const fn server_seq(&self) -> u64 {
        self.server_seq as u64
    }

    /// Returns `true` when `server_seq` is approaching RFC 8446 §5.5's AES-128-GCM
    /// confidentiality limit and the caller should emit a proactive `KeyUpdate`.
    pub const fn needs_server_key_update(&self) -> bool {
        (self.server_seq as u64) >= KEY_UPDATE_SOFT_LIMIT
    }

    #[cold]
    #[inline(never)]
    fn poison_read(&mut self) {
        self.flags |= FLAG_FATAL_READ;
        zeroize(&mut self.client_key);
        zeroize(&mut self.client_iv);
        zeroize(&mut self.client_app_secret);
    }

    #[cold]
    #[inline(never)]
    fn poison_all(&mut self) {
        self.poison_read();
        self.flags |= FLAG_FATAL_WRITE;
        zeroize(&mut self.server_key);
        zeroize(&mut self.server_iv);
        zeroize(&mut self.server_app_secret);
    }

    /// Decrypt one complete TLS 1.3 record from `wire` using the shared `RecordScratch`.
    /// On `DecryptEvent::AppData { len, .. }`, plaintext is in `scratch.buf[..len]`.
    pub fn decrypt_record(
        &mut self,
        wire: &[u8],
        scratch: &mut RecordScratch,
        sym: &dyn SymCrypto,
    ) -> Result<DecryptEvent, TlsError> {
        if (self.flags & FLAG_FATAL_READ) != 0 {
            return Err(TlsError::UnexpectedMessage);
        }
        // RFC 8446 §6.1 / BoringSSL `tls_record.cc:95`: ignore data after peer close_notify.
        if self.is_peer_closed() {
            return Ok(DecryptEvent::CloseNotify { consumed: 0 });
        }
        let res = self.decrypt_record_inner(wire, scratch, sym);
        match res {
            Ok(ev) => Ok(ev),
            Err(TlsError::CryptoBusy) => Err(TlsError::CryptoBusy),
            Err(TlsError::PeerAlert(2, d)) => {
                // Fatal peer alert: no alert will be sent back, destroy both directions immediately.
                self.poison_all();
                Err(TlsError::PeerAlert(2, d))
            }
            Err(e) => {
                // Poison read direction and zeroize RX keys; leave TX keys alive for one-shot
                // `encrypt_fatal_alert` (which will then poison and zeroize TX keys too).
                self.poison_read();
                Err(e)
            }
        }
    }

    fn decrypt_record_inner(
        &mut self,
        wire: &[u8],
        scratch: &mut RecordScratch,
        sym: &dyn SymCrypto,
    ) -> Result<DecryptEvent, TlsError> {
        if wire.len() < 5 {
            return Ok(DecryptEvent::NeedMoreData(5));
        }
        // RFC 8446 §5.2 / BoringSSL `tls_record.cc:123`: enforce legacy_record_version == 0x0303.
        if wire[1] != 0x03 || wire[2] != 0x03 {
            return Err(TlsError::ProtocolVersion);
        }
        let rec_type = wire[0];
        let rec_len = u16::from_be_bytes([wire[3], wire[4]]) as usize;
        if rec_len > MAX_TLS_CIPHERTEXT {
            return Err(TlsError::RecordOverflow);
        }
        let total = 5 + rec_len;
        if wire.len() < total {
            return Ok(DecryptEvent::NeedMoreData(total));
        }

        // `BSSL-DIFF-3` DIFF-R05 / DIFF-R06: run AEAD authentication FIRST for all outer record
        // types and for `rec_len == 16` (`ct_len == 0`). Records `< 16` bytes fail with `BadRecordMac`.
        if rec_len < 16 {
            return Err(TlsError::BadRecordMac);
        }
        if (self.client_seq as u64) >= MAX_AES_GCM_RECORDS_PER_KEY {
            return Err(TlsError::SequenceOverflow);
        }

        let ct_len = rec_len - 16;
        scratch.buf[..ct_len].copy_from_slice(&wire[5..5 + ct_len]);
        let Ok(tag) = <&[u8; 16]>::try_from(&wire[5 + ct_len..total]) else {
            return Err(TlsError::DecodeError);
        };

        aead_decrypt_in_place(
            sym,
            &self.client_key,
            &self.client_iv,
            self.client_seq as u64,
            &wire[..5],
            &mut scratch.buf[..ct_len],
            tag,
        )?;
        self.client_seq += 1;

        let res: Result<DecryptEvent, TlsError> = 'inner: {
            let (inner_type, pt_len) =
                match unwrap_tls13_inner_plaintext(rec_type, &scratch.buf[..ct_len]) {
                    Ok(v) => v,
                    Err(e) => break 'inner Err(e),
                };
            match inner_type {
                CT_APPLICATION_DATA => {
                    // RFC 8737 (`acme-tls/1`) and RFC 8446 §5.1 (no AppData mid-handshake fragment).
                    if self.alpn == SelectedAlpn::AcmeTls1 || self.ku_len > 0 {
                        break 'inner Err(TlsError::UnexpectedMessage);
                    }
                    if pt_len == 0 {
                        if self.empty_records_rx >= MAX_EMPTY_RECORDS {
                            break 'inner Err(TlsError::UnexpectedMessage);
                        }
                        self.empty_records_rx += 1;
                    } else {
                        self.empty_records_rx = 0;
                        self.warning_alerts_rx = 0;
                        self.key_updates_rx = 0;
                    }
                    Ok(DecryptEvent::AppData {
                        consumed: total,
                        len: pt_len,
                    })
                }
                CT_ALERT => self.handle_app_alert(pt_len, total, &scratch.buf[..pt_len]),
                CT_HANDSHAKE => {
                    self.handle_post_hs_handshake(pt_len, total, &scratch.buf[..pt_len], sym)
                }
                _ => Err(TlsError::UnexpectedMessage),
            }
        };

        // Single epilogue scrub on all non-AppData exits (`Neon #34 Rank 4`).
        if !matches!(res, Ok(DecryptEvent::AppData { .. })) {
            zeroize(&mut scratch.buf[..ct_len]);
        }
        res
    }

    #[cold]
    #[inline(never)]
    fn handle_app_alert(
        &mut self,
        pt_len: usize,
        total: usize,
        pt: &[u8],
    ) -> Result<DecryptEvent, TlsError> {
        // `DIFF-R08`: process alerts BEFORE resetting `empty_records_rx`; caller scrubs scratch.
        if pt_len != 2 {
            return Err(TlsError::DecodeError);
        }
        match classify_tls13_alert(pt[0], pt[1], &mut self.warning_alerts_rx) {
            AlertAction::CloseNotify => {
                self.flags |= FLAG_PEER_CLOSED;
                Ok(DecryptEvent::CloseNotify { consumed: total })
            }
            AlertAction::DiscardWarning => Ok(DecryptEvent::Ignored { consumed: total }),
            AlertAction::Fatal(e) => Err(e),
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_post_hs_handshake(
        &mut self,
        pt_len: usize,
        total: usize,
        pt: &[u8],
        sym: &dyn SymCrypto,
    ) -> Result<DecryptEvent, TlsError> {
        if self.alpn == SelectedAlpn::AcmeTls1 {
            return Err(TlsError::UnexpectedMessage);
        }
        // RFC 8446 §5.1 forbids zero-length handshake fragments.
        if pt_len == 0 {
            return Err(TlsError::UnexpectedMessage);
        }
        self.empty_records_rx = 0;
        self.warning_alerts_rx = 0;

        // First byte of the (possibly fragmented) post-handshake message MUST be KeyUpdate (0x18).
        let msg_type = if self.ku_len > 0 {
            self.ku_buf[0]
        } else {
            pt[0]
        };
        if msg_type != 0x18 {
            return Err(TlsError::UnexpectedMessage);
        }
        // `REMOVE-05`: enforce consecutive KeyUpdate cap BEFORE body decoding.
        if self.key_updates_rx >= MAX_PEER_KEY_UPDATES {
            return Err(TlsError::UnexpectedMessage);
        }

        let cur = self.ku_len as usize;
        if cur + pt_len > 5 {
            // Fill prefix to distinguish excess trailing data after a valid 5-byte KeyUpdate
            // (`UnexpectedMessage`, `DIFF-R07`) vs malformed KeyUpdate length (`DecodeError`).
            let need = 5 - cur;
            self.ku_buf[cur..5].copy_from_slice(&pt[..need]);
            if self.ku_buf[1] == 0 && self.ku_buf[2] == 0 && self.ku_buf[3] == 1 {
                return Err(TlsError::UnexpectedMessage);
            }
            return Err(TlsError::DecodeError);
        }

        self.ku_buf[cur..cur + pt_len].copy_from_slice(pt);
        self.ku_len = (cur + pt_len) as u8;
        // `W2B-05`: validate 3-byte handshake length immediately once 4 header bytes arrive
        // (matching BoringSSL `s3_both.cc:391-405` / `tls13_both.cc:719-725`), rejecting 4-byte
        // `body_len == 0` KeyUpdates with `DecodeError` (50) instead of stalling as `Ignored`.
        if self.ku_len >= 4 && (self.ku_buf[1] != 0 || self.ku_buf[2] != 0 || self.ku_buf[3] != 1) {
            self.ku_len = 0;
            return Err(TlsError::DecodeError);
        }
        if self.ku_len < 5 {
            return Ok(DecryptEvent::Ignored { consumed: total });
        }

        self.ku_len = 0;
        let req = self.ku_buf[4];
        if req > 1 {
            return Err(TlsError::IllegalParameter);
        }

        self.key_updates_rx = self.key_updates_rx.saturating_add(1);
        let reply_requested = (req == 1)
            && !self.is_local_closed()
            && (self.flags & FLAG_KEY_UPDATE_PENDING) == 0;
        if reply_requested {
            self.flags |= FLAG_KEY_UPDATE_PENDING;
        }

        rotate_traffic_keys(
            sym,
            &mut self.client_app_secret,
            &mut self.client_key,
            &mut self.client_iv,
            &mut self.client_seq,
        );

        Ok(DecryptEvent::KeyUpdated {
            consumed: total,
            reply_requested,
        })
    }

    /// Encrypt up to `MAX_TLS_PLAINTEXT` application data bytes directly into `tx_out`.
    pub fn encrypt_app_data(
        &mut self,
        plaintext: &[u8],
        tx_out: &mut [u8],
        sym: &dyn SymCrypto,
    ) -> Result<usize, TlsError> {
        self.encrypt_inner(CT_APPLICATION_DATA, plaintext, tx_out, sym, false)
    }

    /// Encrypt application data into the shared `RecordScratch` and return the ready wire slice.
    pub fn encrypt_app_data_in_scratch<'s>(
        &mut self,
        plaintext: &[u8],
        scratch: &'s mut RecordScratch,
        sym: &dyn SymCrypto,
    ) -> Result<&'s [u8], TlsError> {
        let n = self.encrypt_inner(CT_APPLICATION_DATA, plaintext, &mut scratch.buf, sym, false)?;
        Ok(&scratch.buf[..n])
    }

    /// Encrypt a `close_notify` alert record into `tx_out`.
    pub fn encrypt_close_notify(
        &mut self,
        tx_out: &mut [u8],
        sym: &dyn SymCrypto,
    ) -> Result<usize, TlsError> {
        // Only latch `FLAG_LOCAL_CLOSED` after encryption succeeds.
        let n = self.encrypt_inner(CT_ALERT, &[1, 0], tx_out, sym, true)?;
        self.flags |= FLAG_LOCAL_CLOSED;
        Ok(n)
    }

    /// Encrypt a single fatal TLS 1.3 alert (`[2, desc]`), then permanently poison the
    /// connection and zeroize all traffic keys (RFC 8446 §6.2 / `BSSL-DIFF-2` REMOVE-16).
    #[cold]
    #[inline(never)]
    pub fn encrypt_fatal_alert(
        &mut self,
        desc: u8,
        tx_out: &mut [u8],
        sym: &dyn SymCrypto,
    ) -> Result<usize, TlsError> {
        if (self.flags & (FLAG_FATAL_WRITE | FLAG_LOCAL_CLOSED)) != 0 {
            self.poison_all();
            return Err(TlsError::UnexpectedMessage);
        }
        if self.server_seq == u32::MAX {
            self.poison_all();
            return Err(TlsError::SequenceOverflow);
        }
        let res = encrypt_record_with_key(
            sym,
            &self.server_key,
            &self.server_iv,
            self.server_seq as u64,
            CT_ALERT,
            &[2, desc],
            tx_out,
        );
        match res {
            Ok(n) => {
                self.server_seq += 1;
                self.poison_all();
                Ok(n)
            }
            Err(TlsError::BufferTooSmall) => Err(TlsError::BufferTooSmall),
            Err(TlsError::CryptoBusy) => Err(TlsError::CryptoBusy),
            Err(e) => {
                self.poison_all();
                Err(e)
            }
        }
    }

    /// Encrypt a `KeyUpdate` handshake record under current keys and rotate server traffic keys.
    #[cold]
    #[inline(never)]
    pub fn encrypt_key_update(
        &mut self,
        request_peer_update: bool,
        tx_out: &mut [u8],
        sym: &dyn SymCrypto,
    ) -> Result<usize, TlsError> {
        if self.alpn == SelectedAlpn::AcmeTls1 {
            return Err(TlsError::UnexpectedMessage);
        }
        let msg = [0x18, 0x00, 0x00, 0x01, u8::from(request_peer_update)];
        let n = self.encrypt_inner(CT_HANDSHAKE, &msg, tx_out, sym, true)?;
        rotate_traffic_keys(
            sym,
            &mut self.server_app_secret,
            &mut self.server_key,
            &mut self.server_iv,
            &mut self.server_seq,
        );
        self.flags &= !FLAG_KEY_UPDATE_PENDING;
        Ok(n)
    }

    pub(crate) fn encrypt_inner(
        &mut self,
        inner_type: u8,
        plaintext: &[u8],
        tx_out: &mut [u8],
        sym: &dyn SymCrypto,
        allow_at_limit: bool,
    ) -> Result<usize, TlsError> {
        // Forbid transmitting non-alert records after fatal error or local close_notify.
        if (self.flags & (FLAG_FATAL_READ | FLAG_FATAL_WRITE | FLAG_LOCAL_CLOSED)) != 0 {
            return Err(TlsError::UnexpectedMessage);
        }
        if inner_type == CT_APPLICATION_DATA && self.alpn == SelectedAlpn::AcmeTls1 {
            return Err(TlsError::UnexpectedMessage);
        }
        if plaintext.len() > MAX_TLS_PLAINTEXT {
            return Err(TlsError::RecordOverflow);
        }
        let limit = if allow_at_limit {
            MAX_AES_GCM_RECORDS_PER_KEY + 1
        } else {
            MAX_AES_GCM_RECORDS_PER_KEY
        };
        if (self.server_seq as u64) >= limit {
            self.poison_all();
            return Err(TlsError::SequenceOverflow);
        }
        match encrypt_record_with_key(
            sym,
            &self.server_key,
            &self.server_iv,
            self.server_seq as u64,
            inner_type,
            plaintext,
            tx_out,
        ) {
            Ok(n) => {
                self.server_seq += 1;
                Ok(n)
            }
            Err(TlsError::BufferTooSmall) => Err(TlsError::BufferTooSmall),
            Err(TlsError::CryptoBusy) => Err(TlsError::CryptoBusy),
            Err(e) => {
                // `DIFF-R04`: poison connection & destroy keys on CryptoFault so nonce can never be reused.
                self.poison_all();
                Err(e)
            }
        }
    }
}

impl core::fmt::Debug for EstablishedConn {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("EstablishedConn")
            .field("alpn", &self.alpn)
            .field("resumed", &self.is_resumed())
            .field("pq_hybrid", &self.is_pq_hybrid())
            .field("client_seq", &self.client_seq)
            .field("server_seq", &self.server_seq)
            .field("fatal", &self.is_fatal())
            .finish_non_exhaustive()
    }
}

impl Drop for EstablishedConn {
    fn drop(&mut self) {
        self.poison_all();
    }
}

#[cold]
#[inline(never)]
fn rotate_traffic_keys(
    sym: &dyn SymCrypto,
    app_secret: &mut [u8; 32],
    key: &mut [u8; 16],
    iv: &mut [u8; 12],
    seq: &mut u32,
) {
    let mut next_secret = [0u8; 32];
    hkdf_expand_label_into(sym, app_secret, b"traffic upd", b"", &mut next_secret);
    zeroize(app_secret);
    zeroize(key);
    zeroize(iv);
    *app_secret = next_secret;
    zeroize(&mut next_secret);
    traffic_keys_into(sym, app_secret, key, iv);
    *seq = 0;
}

/// Shared out-of-line AES-128-GCM decrypt wrapper (`Neon #34 Rank 4`) constructing/zeroizing
/// the per-record nonce (when `seq == 0`, uses `iv` directly) and scrubbing `buf` on error.
#[inline(never)]
pub(crate) fn aead_decrypt_in_place(
    sym: &dyn SymCrypto,
    key: &[u8; 16],
    iv: &[u8; 12],
    seq: u64,
    aad: &[u8],
    buf: &mut [u8],
    tag: &[u8; 16],
) -> Result<(), CryptoError> {
    let mut nonce = make_nonce(iv, seq);
    let res = sym.aes128_gcm_decrypt_in_place(key, &nonce, aad, buf, tag);
    zeroize(&mut nonce);
    if res.is_err() {
        zeroize(buf);
    }
    res
}

/// Validate TLS 1.3 outer record type and decrypted `TLSInnerPlaintext` bounds, strip RFC 8446 §5.4
/// trailing zero padding, and return `(inner_content_type, pt_len)` (`Neon #34 Rank 4`).
#[inline(never)]
pub(crate) fn unwrap_tls13_inner_plaintext(
    rec_type: u8,
    decrypted: &[u8],
) -> Result<(u8, usize), TlsError> {
    // RFC 8446 §5.4 / BoringSSL `tls_record.cc:204`: full TLSInnerPlaintext MUST NOT exceed 16385 B.
    if decrypted.len() > MAX_TLS_PLAINTEXT + 1 {
        return Err(TlsError::RecordOverflow);
    }
    // `DIFF-R06`: authentic record with wrong outer content type -> DecodeError (BoringSSL `tls_record.cc:216`).
    if rec_type != CT_APPLICATION_DATA {
        return Err(TlsError::DecodeError);
    }
    let mut end = decrypted.len();
    while end > 0 && decrypted[end - 1] == 0 {
        end -= 1;
    }
    if end == 0 {
        return Err(TlsError::UnexpectedMessage);
    }
    let pt_len = end - 1;
    if pt_len > MAX_TLS_PLAINTEXT {
        return Err(TlsError::RecordOverflow);
    }
    Ok((decrypted[pt_len], pt_len))
}

/// Encrypt one TLS 1.3 inner record directly into `tx_out` (`5 + plaintext.len() + 1 + 16` bytes).
pub(crate) fn encrypt_record_with_key(
    sym: &dyn SymCrypto,
    key: &[u8; 16],
    iv: &[u8; 12],
    seq: u64,
    inner_type: u8,
    plaintext: &[u8],
    tx_out: &mut [u8],
) -> Result<usize, TlsError> {
    if plaintext.len() > MAX_TLS_PLAINTEXT {
        return Err(TlsError::RecordOverflow);
    }
    let inner_len = plaintext.len() + 1;
    let rec_len = inner_len + 16;
    let total = 5 + rec_len;
    if tx_out.len() < total {
        return Err(TlsError::BufferTooSmall);
    }
    let aad = [
        CT_APPLICATION_DATA,
        0x03,
        0x03,
        (rec_len >> 8) as u8,
        (rec_len & 0xff) as u8,
    ];
    tx_out[..5].copy_from_slice(&aad);

    let mut nonce = make_nonce(iv, seq);
    let enc_res = sym.aes128_gcm_encrypt_tls_record(
        key,
        &nonce,
        &aad,
        plaintext,
        inner_type,
        &mut tx_out[5..5 + inner_len],
    );
    zeroize(&mut nonce);
    let tag = match enc_res {
        Ok(t) => t,
        Err(e) => {
            // Never leave unencrypted plaintext or partial ciphertext in `tx_out` on AEAD failure.
            zeroize(&mut tx_out[5..5 + inner_len]);
            return Err(e.into());
        }
    };
    tx_out[5 + inner_len..total].copy_from_slice(&tag);
    Ok(total)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn record_scratch_ciphertext_is_4byte_aligned() {
        assert!(core::mem::align_of::<RecordScratch>() >= 4);
        assert_eq!(
            core::mem::size_of::<RecordScratch>() % 4,
            0,
            "RecordScratch stride must preserve 4-byte alignment in arrays"
        );
        let pair = [RecordScratch::new(), RecordScratch::new()];
        for (i, scratch) in pair.iter().enumerate() {
            let base = (scratch as *const RecordScratch) as usize;
            let ct_ptr = scratch.buf[5..].as_ptr() as usize;
            assert_eq!(base & 3, 0, "RecordScratch[{i}] base must be 4-byte aligned");
            assert_eq!(
                ct_ptr & 3,
                0,
                "RecordScratch[{i}].buf[5..] ciphertext destination must be 4-byte aligned (INFO-2)"
            );
            assert_eq!(ct_ptr - base, RECORD_SCRATCH_HEAD_PAD + 5);
        }
    }

    #[test]
    fn validated_prebaked_cert_validates_once_and_borrows_in_o1() {
        // Valid minimal 1-entry TLS 1.3 Certificate message:
        // [0x0b, 0, 0, 11, 0x00, 0, 0, 7, 0, 0, 2, 0xAA, 0xBB, 0, 0]
        let wire = [0x0bu8, 0, 0, 11, 0x00, 0, 0, 7, 0, 0, 2, 0xAA, 0xBB, 0, 0];
        let sha = bao_traits::sha256::sha256(&wire);
        // `LOW-01`: mismatched digest MUST be rejected!
        assert!(ValidatedPrebakedCert::try_new(wire, [0x42u8; 32]).is_none());
        let cached = ValidatedPrebakedCert::try_new(wire, sha).expect("valid cert msg");
        assert_eq!(cached.as_msg().wire(), &wire);
        assert_eq!(cached.as_msg().sha256(), &sha);
        // Invalid framing must be rejected once at construction.
        let mut bad = wire;
        bad[0] = 0x0c;
        let bad_sha = bao_traits::sha256::sha256(&bad);
        assert!(ValidatedPrebakedCert::try_new(bad, bad_sha).is_none());
    }
}
