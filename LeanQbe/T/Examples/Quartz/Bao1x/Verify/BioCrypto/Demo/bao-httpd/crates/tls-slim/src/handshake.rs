//! Native non-blocking TLS 1.3 handshake state machine (`HandshakeSlot`).
//!
//! Yields cleanly on `AsyncX25519` and `AsyncP256Sign` via `HandshakePoll`
//! so multiple BIO cores run in parallel with zero threads and zero heap allocations.
//! Supports `HelloRetryRequest` (X25519), fragmented/padded `ClientFinished`,
//! rejected 0-RTT early-data skipping, dual-key session ticket rotation, and
//! encrypted fatal alert emission.

use bao_traits::{
    AsyncP256Sign, AsyncX25519, CryptoError, CryptoPoll, JobId, MLKEM768_CT_LEN, MLKEM768_EK_LEN,
    MLKEM768_SS_LEN, Mlkem768Encaps, SymCrypto, ecdsa_raw64_to_der,
};
use subtle::ConstantTimeEq;

use crate::parse::{
    EXT_ALPN, EXT_KEY_SHARE, EXT_PRE_SHARED_KEY, EXT_SUPPORTED_VERSIONS, GROUP_X25519,
    GROUP_X25519MLKEM768, ParsedClientHello, SIG_ECDSA_SECP256R1_SHA256, TLS_AES_128_GCM_SHA256,
    TLS_VERSION_1_3, X25519MLKEM768_CLIENT_SHARE_LEN, X25519MLKEM768_SERVER_SHARE_LEN,
    parse_client_hello,
};
use crate::sha256::{
    EMPTY_SHA256, HkdfPrk, Sha256, ct_eq, hkdf_expand_label_into, hmac_sha256_slices_into,
    make_nonce, traffic_keys_into, zeroize,
};
#[cfg(test)]
use crate::sha256::{derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, traffic_keys};
use crate::{
    AlertAction, CT_ALERT, CT_APPLICATION_DATA, CT_CHANGE_CIPHER_SPEC, CT_HANDSHAKE,
    EstablishedConn, MAX_TICKET_LIFETIME_SECS, MAX_TICKETS_PER_KEY, MAX_TLS_CIPHERTEXT,
    MAX_TLS_PLAINTEXT, RecordScratch, SelectedAlpn, ServerConfig, TicketKey, TlsError,
    aead_decrypt_in_place, classify_tls13_alert, encrypt_record_with_key,
    unwrap_tls13_inner_plaintext,
};

/// Transient ClientHello reassembly buffer size in `HandshakeSlot` (4 KiB).
/// Comfortably holds ~2.5 KB PQ (`X25519MLKEM768`) ClientHellos + tickets + extensions.
pub const MAX_HANDSHAKE_BUF: usize = 4096;

/// Default cap on `ClientHello` TLS record fragments (blocks 1-byte fragment bombs, `DIFF-5-15`).
pub const DEFAULT_MAX_CH_FRAGMENTS: u16 = 32;

/// Maximum rejected 0-RTT early-data ciphertext bytes skipped per RFC 8446 §4.2.10 / BoringSSL `kMaxEarlyDataSkipped`.
const MAX_EARLY_DATA_SKIPPED: u16 = 16_384;

/// Maximum middlebox `ChangeCipherSpec` records tolerated per flight.
const MAX_FLIGHT_CCS: u8 = 1;

const TICKET_AAD_PREFIX: &[u8; 16] = b"bao-tls13-tkt-v2";
const TICKET_PT_LEN: usize = 48;
const TICKET_WIRE_LEN: usize = 4 + 12 + TICKET_PT_LEN + 16; // 80 bytes
const NST_MSG_LEN: usize = 4 + 4 + 4 + 1 + 8 + 2 + TICKET_WIRE_LEN + 2; // 105 bytes

/// Wire encoding of TLS 1.3 `ServerHello` `pre_shared_key` extension selecting identity index 0.
const SERVER_PSK_EXT_INDEX_0: [u8; 6] = [
    (EXT_PRE_SHARED_KEY >> 8) as u8,
    (EXT_PRE_SHARED_KEY & 0xff) as u8,
    0x00,
    0x02,
    0x00,
    0x00,
];

/// Pre-encoded RFC 8446 `EncryptedExtensions` messages for each [`SelectedAlpn`] variant (`Neon #34 Rank 6`).
const EE_NONE: [u8; 6] = [0x08, 0x00, 0x00, 0x02, 0x00, 0x00];
const EE_HTTP11: [u8; 21] = [
    0x08,
    0x00,
    0x00,
    0x11,
    0x00,
    0x0f,
    (EXT_ALPN >> 8) as u8,
    (EXT_ALPN & 0xff) as u8,
    0x00,
    0x0b,
    0x00,
    0x09,
    0x08,
    b'h',
    b't',
    b't',
    b'p',
    b'/',
    b'1',
    b'.',
    b'1',
];
const EE_ACME_TLS1: [u8; 23] = [
    0x08,
    0x00,
    0x00,
    0x13,
    0x00,
    0x11,
    (EXT_ALPN >> 8) as u8,
    (EXT_ALPN & 0xff) as u8,
    0x00,
    0x0d,
    0x00,
    0x0b,
    0x0a,
    b'a',
    b'c',
    b'm',
    b'e',
    b'-',
    b't',
    b'l',
    b's',
    b'/',
    b'1',
];

#[inline]
const fn encrypted_extensions_wire(alpn: SelectedAlpn) -> &'static [u8] {
    match alpn {
        SelectedAlpn::None => &EE_NONE,
        SelectedAlpn::Http11 => &EE_HTTP11,
        SelectedAlpn::AcmeTls1 => &EE_ACME_TLS1,
    }
}

/// RFC 8446 §4.1.3 SHA-256("HelloRetryRequest") magic `ServerHello.random`.
const HRR_RANDOM: [u8; 32] = [
    0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c,
];

/// RFC 8446 §7.1 / RFC 8448 §3 constant `Derive-Secret(Early Secret, "derived", Hash(""))` for
/// non-PSK full handshakes (saves 2 HMAC-SHA256 = 8 SHA-256 compressions per full handshake).
const FULL_DERIVED_EARLY_SECRET: [u8; 32] = [
    0x6f, 0x26, 0x15, 0xa1, 0x08, 0xc7, 0x02, 0xc5, 0x67, 0x8f, 0x54, 0xfc, 0x9d, 0xba, 0xb6, 0x97,
    0x16, 0xc0, 0x76, 0x18, 0x9c, 0x48, 0x25, 0x0c, 0xeb, 0xea, 0xc3, 0x57, 0x6c, 0x36, 0x11, 0xba,
];

/// NIST P-256 subgroup order `n` (big-endian) for ECDSA `(r, s)` range checks (`DIFF-5-09`).
const P256_ORDER: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xbc, 0xe6, 0xfa, 0xad, 0xa7, 0x17, 0x9e, 0x84, 0xf3, 0xb9, 0xca, 0xc2, 0xfc, 0x63, 0x25, 0x51,
];

/// All 7 Curve25519 small-order u-coordinates with bit 255 cleared (covers all 12 RFC 7748
/// low-order inputs once MSB bit 255 is masked).
const X25519_LOW_ORDER_POINTS: [[u8; 32]; 7] = [
    // 0
    [0x00; 32],
    // 1
    [
        0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00,
    ],
    // 325606250916557431795983626356110631294008115727848805560023387167927233504
    [
        0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4,
        0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16, 0x5f, 0x49,
        0xb8, 0x00,
    ],
    // 39382357235489614581723060781553021112529911719440698176882885853963445705823
    [
        0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24, 0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83, 0xef,
        0x5b, 0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86, 0xd8, 0x22, 0x4e, 0xdd, 0xd0, 0x9f,
        0x11, 0x57,
    ],
    // p - 1 = 2^255 - 20
    [
        0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
    // p = 2^255 - 19 (reduces to 0)
    [
        0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
    // p + 1 = 2^255 - 18 (reduces to 1)
    [
        0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
];

const HS_FLAG_PSK_RESUMED: u16 = 0x0001;
const HS_FLAG_CH_READY: u16 = 0x0002;
const HS_FLAG_CF_READY: u16 = 0x0004;
const HS_FLAG_ACCEPT_PSK_DHE: u16 = 0x0008;
const HS_FLAG_SKIP_EARLY_DATA: u16 = 0x0010;
const HS_FLAG_HRR_SENT: u16 = 0x0020;
const HS_FLAG_SERVER_APP_TX_ACTIVE: u16 = 0x0040;
const HS_FLAG_CAN_SEND_ALERT: u16 = 0x0080;
const HS_FLAG_CH_REC_VER_SET: u16 = 0x0100;
const HS_FLAG_TX_POISONED: u16 = 0x0200;
const HS_FLAG_EARLY_CERT_FLIGHT: u16 = 0x0400;
const HS_FLAG_EARLY_FLIGHT_SENT: u16 = 0x0800;
const HS_FLAG_PQ_MLKEM768: u16 = 0x1000;
const HS_FLAG_PQ_CT_IN_BUF: u16 = 0x2000;

/// Non-blocking handshake progress returned by [`HandshakeSlot::poll`].
#[derive(Debug)]
pub enum HandshakePoll {
    /// Waiting for more wire bytes from peer via [`HandshakeSlot::feed_wire`].
    NeedInput,
    /// Waiting on async BIO X25519 job — caller yields to other connections.
    PendingX25519(JobId),
    /// Waiting on async P-256 ECDSA sign job — caller yields to other connections.
    PendingP256Sign(JobId),
    /// Wrote `usize` TLS record bytes into `tx_out`; flush to peer and keep polling.
    WriteOutput(usize),
    /// Handshake complete! Release `HandshakeSlot` immediately and keep only `conn` (~152 B).
    /// If `written > 0`, flush `tx_out[..written]` (stateless `NewSessionTicket`).
    Complete {
        conn: EstablishedConn,
        written: usize,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HsState {
    AwaitClientHello,
    AwaitSecondClientHello,
    WaitingCrypto,
    AwaitClientFinished,
    Done,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum X25519Op {
    NotNeeded,
    InFlight(JobId),
    Ready,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum P256Op {
    NotNeeded,
    PendingSubmit,
    InFlight(JobId),
    Ready,
}

enum GroupDecision<'a> {
    ReadyX25519(&'a [u8; 32]),
    ReadyPq { ek_off: usize },
    NeedHrr,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ServerFlightPart {
    /// Classic single coalesced flight: `SH || [CCS] || Enc(seq=0, EE || [Cert || CV] || SF)`.
    Full,
    /// Split Part 1 (overlapping BIO P-256): `SH || [CCS] || Enc(seq=0, EE || Cert)`.
    EarlyCert,
    /// Split Part 2 (once BIO P-256 finishes): `Enc(seq=1, CV || SF)`.
    LateVerify,
}

/// Transient per-handshake state (released immediately upon `HandshakePoll::Complete`).
pub struct HandshakeSlot {
    buf: [u8; MAX_HANDSHAKE_BUF],
    transcript: Sha256,
    early_secret: [u8; 32],
    master_secret: [u8; 32],
    client_cf_key: [u8; 32],
    server_sf_key: [u8; 32],
    client_app_secret: [u8; 32],
    server_app_secret: [u8; 32],
    s_hs_key: [u8; 16],
    s_hs_iv: [u8; 12],
    c_hs_key: [u8; 16],
    c_hs_iv: [u8; 12],
    th_sh: [u8; 32],
    cert_hash: [u8; 32],
    server_pk: [u8; 32],
    pq_mlkem_ss: [u8; MLKEM768_SS_LEN],
    cv_digest: [u8; 32],
    p256_sig: [u8; 64],
    server_random: [u8; 32],
    legacy_session_id: [u8; 32],
    cf_buf: [u8; 36],
    state: HsState,
    x25519_op: X25519Op,
    p256_op: P256Op,
    rec_hdr: [u8; 5],
    ch_rec_ver: [u8; 2],
    client_hs_seq: u32,
    buf_len: u16,
    rec_rem: u16,
    early_data_skipped: u16,
    ch_fragments: u16,
    max_ch_fragments: u16,
    flags: u16,
    server_hs_seq: u8,
    legacy_session_id_len: u8,
    rec_hdr_len: u8,
    cf_len: u8,
    ccs_count: u8,
    warning_alerts_rx: u8,
    alpn: SelectedAlpn,
}

impl HandshakeSlot {
    pub const fn new() -> Self {
        Self {
            buf: [0u8; MAX_HANDSHAKE_BUF],
            transcript: Sha256::new(),
            early_secret: [0u8; 32],
            master_secret: [0u8; 32],
            client_cf_key: [0u8; 32],
            server_sf_key: [0u8; 32],
            client_app_secret: [0u8; 32],
            server_app_secret: [0u8; 32],
            s_hs_key: [0u8; 16],
            s_hs_iv: [0u8; 12],
            c_hs_key: [0u8; 16],
            c_hs_iv: [0u8; 12],
            th_sh: [0u8; 32],
            cert_hash: [0u8; 32],
            server_pk: [0u8; 32],
            pq_mlkem_ss: [0u8; MLKEM768_SS_LEN],
            cv_digest: [0u8; 32],
            p256_sig: [0u8; 64],
            server_random: [0u8; 32],
            legacy_session_id: [0u8; 32],
            cf_buf: [0u8; 36],
            state: HsState::AwaitClientHello,
            x25519_op: X25519Op::NotNeeded,
            p256_op: P256Op::NotNeeded,
            rec_hdr: [0u8; 5],
            ch_rec_ver: [0x03, 0x01],
            client_hs_seq: 0,
            buf_len: 0,
            rec_rem: 0,
            early_data_skipped: 0,
            ch_fragments: 0,
            max_ch_fragments: DEFAULT_MAX_CH_FRAGMENTS,
            flags: 0,
            server_hs_seq: 0,
            legacy_session_id_len: 0,
            rec_hdr_len: 0,
            cf_len: 0,
            ccs_count: 0,
            warning_alerts_rx: 0,
            alpn: SelectedAlpn::None,
        }
    }

    /// In-place reset avoiding a ~4.8 KiB stack temporary on RV32IMAC (`DIFF-5-13`).
    pub fn reset(&mut self) {
        self.clear_secrets();
        self.transcript = Sha256::new();
        self.server_pk.fill(0);
        self.server_random.fill(0);
        self.legacy_session_id.fill(0);
        self.state = HsState::AwaitClientHello;
        self.x25519_op = X25519Op::NotNeeded;
        self.p256_op = P256Op::NotNeeded;
        self.rec_hdr = [0u8; 5];
        self.ch_rec_ver = [0x03, 0x01];
        self.client_hs_seq = 0;
        self.buf_len = 0;
        self.rec_rem = 0;
        self.early_data_skipped = 0;
        self.ch_fragments = 0;
        self.max_ch_fragments = DEFAULT_MAX_CH_FRAGMENTS;
        self.flags = 0;
        self.server_hs_seq = 0;
        self.legacy_session_id_len = 0;
        self.rec_hdr_len = 0;
        self.cf_len = 0;
        self.ccs_count = 0;
        self.warning_alerts_rx = 0;
        self.alpn = SelectedAlpn::None;
    }

    /// Opt in to split TLS 1.3 server flight emission (RFC 8446 §4 / §5.1):
    ///
    /// As soon as X25519 completes while BIO P-256 signing is still in flight on a
    /// non-ACME, non-PSK full handshake, [`Self::poll`] emits Part 1
    /// (`ServerHello || [ChangeCipherSpec] || Enc(seq=0, EncryptedExtensions || Certificate)`)
    /// via [`HandshakePoll::WriteOutput`] so the ~2.4 KiB certificate chain streams over
    /// TCP/USB-HS in parallel with BIO P-256 signing. Once P-256 completes, the next
    /// [`Self::poll`] emits Part 2 (`Enc(seq=1, CertificateVerify || ServerFinished)`)
    /// and transitions to `AwaitClientFinished`.
    ///
    /// Callers that do not invoke this method retain the exact single-flight behavior.
    pub fn enable_early_cert_flight(&mut self) {
        self.flags |= HS_FLAG_EARLY_CERT_FLIGHT;
    }

    /// Returns `true` if split early certificate flight emission is enabled on this slot.
    pub const fn is_early_cert_flight_enabled(&self) -> bool {
        (self.flags & HS_FLAG_EARLY_CERT_FLIGHT) != 0
    }

    /// Returns `true` once Part 1 (`ServerHello + EncryptedExtensions + Certificate`) has been
    /// emitted while P-256 signing is still completing.
    pub const fn is_early_flight_sent(&self) -> bool {
        (self.flags & HS_FLAG_EARLY_FLIGHT_SENT) != 0
    }

    /// Returns `true` while the slot is waiting on async X25519 or P-256 crypto (including
    /// between early Part 1 emission and Part 2 completion).
    pub const fn is_waiting_crypto(&self) -> bool {
        matches!(self.state, HsState::WaitingCrypto)
    }

    /// Override maximum `ClientHello` record fragments permitted (default `32`).
    pub fn set_max_ch_fragments(&mut self, max: u16) {
        self.max_ch_fragments = max.max(1);
    }

    /// Returns `Some((record_version, client_hello_msg))` once the initial `ClientHello` has
    /// been completely defragmented (`HS_FLAG_CH_READY`) and before `poll()` executes any crypto
    /// (`DIFF-5-03` pre-crypto SNI/ALPN inspection hook).
    pub fn reassembled_client_hello(&self) -> Option<([u8; 2], &[u8])> {
        if self.state == HsState::AwaitClientHello && (self.flags & HS_FLAG_CH_READY) != 0 {
            Some((self.ch_rec_ver, &self.buf[..self.buf_len as usize]))
        } else {
            None
        }
    }

    /// Returns `Some(ch_len)` once EITHER initial `ClientHello` OR post-HRR `ClientHello2` is
    /// completely defragmented (`HS_FLAG_CH_READY`) and awaiting crypto dispatch (`NEON29-H01`).
    pub const fn ready_client_hello_len(&self) -> Option<usize> {
        if matches!(
            self.state,
            HsState::AwaitClientHello | HsState::AwaitSecondClientHello
        ) && (self.flags & HS_FLAG_CH_READY) != 0
        {
            Some(self.buf_len as usize)
        } else {
            None
        }
    }

    /// Returns `true` iff this slot currently has an in-flight P-256 BIO signing job (`NEON29`).
    pub const fn is_waiting_p256(&self) -> bool {
        matches!(self.p256_op, P256Op::InFlight(_))
    }

    /// Returns `true` when the server flight has been emitted and the slot is awaiting `ClientFinished`.
    pub const fn is_awaiting_client_finished(&self) -> bool {
        matches!(self.state, HsState::AwaitClientFinished)
    }

    /// Returns `true` if this handshake negotiated hybrid post-quantum `X25519MLKEM768` (`0x11EC`).
    pub const fn is_pq_hybrid(&self) -> bool {
        (self.flags & HS_FLAG_PQ_MLKEM768) != 0
    }

    /// Returns `true` iff this slot is already PQ (`0x11EC`, e.g., post-HRR CH2) OR holds a
    /// defragmented `ClientHello` offering a valid-length `X25519MLKEM768` (`0x11EC`, `1,216 B`)
    /// `key_share` alongside `0x11EC` in `supported_groups` (`Helium #95 LOW-03`).
    ///
    /// Unlike a raw `ch_len >= 1200` heuristic, this has zero false positives on padded classic
    /// X25519 `ClientHello`s and zero false positives on short HRR-only `ClientHello`s that do
    /// not touch BIO ML-KEM.
    pub fn is_likely_pq_client_hello(&self) -> bool {
        if self.is_pq_hybrid() {
            return true;
        }
        let Some(ch_len) = self.ready_client_hello_len() else {
            return false;
        };
        if ch_len < X25519MLKEM768_CLIENT_SHARE_LEN {
            return false;
        }
        match parse_client_hello(&self.buf[..ch_len]) {
            Ok(parsed) => {
                parsed.supports_x25519mlkem768
                    && parsed
                        .x25519mlkem768_share_range
                        .is_some_and(|(_, len)| len == X25519MLKEM768_CLIENT_SHARE_LEN)
            }
            Err(_) => false,
        }
    }

    /// Returns the negotiated TLS 1.3 `NamedGroup` (`GROUP_X25519MLKEM768 = 0x11EC` or
    /// `GROUP_X25519 = 0x001D`).
    pub const fn negotiated_group(&self) -> u16 {
        if self.is_pq_hybrid() {
            GROUP_X25519MLKEM768
        } else {
            GROUP_X25519
        }
    }

    /// Cancel any in-flight async crypto jobs (both X25519 and P-256 if running in parallel)
    /// when timing out, aborting, or shedding a handshake.
    pub fn cancel(&mut self, x25519: &mut dyn AsyncX25519, p256: &mut dyn AsyncP256Sign) {
        if let X25519Op::InFlight(job) = self.x25519_op {
            x25519.cancel_x25519(job);
        }
        if let P256Op::InFlight(job) = self.p256_op {
            p256.cancel_p256_sign(job);
        }
        self.x25519_op = X25519Op::NotNeeded;
        self.p256_op = P256Op::NotNeeded;
        self.state = HsState::Done;
        self.flags &= !HS_FLAG_CAN_SEND_ALERT;
        self.clear_secrets();
    }

    /// Emit a single fatal alert record after a handshake error (`BSSL-DIFF-3` DIFF-R12 / `DIFF-5-11`):
    /// - Before `ServerHello` flight: 7-byte plaintext alert (`[21, 0x03, 0x01/0x03, 0, 2, 2, desc]`).
    /// - After `ServerFinished` (`AwaitClientFinished`): 24-byte encrypted alert under
    ///   `server_app_secret` (`seq = 0`, per RFC 8446 §4.4.4 / BoringSSL `tls13_server.cc:1171`).
    /// Immediately scrubs all remaining secrets on completion.
    #[cold]
    #[inline(never)]
    pub fn encrypt_fatal_alert(
        &mut self,
        desc: u8,
        tx_out: &mut [u8],
        sym: &dyn SymCrypto,
    ) -> Result<usize, TlsError> {
        if (self.flags & HS_FLAG_CAN_SEND_ALERT) == 0 {
            self.clear_secrets();
            return Err(TlsError::UnexpectedMessage);
        }
        // `LOW-6`: validate output buffer capacity BEFORE clearing `HS_FLAG_CAN_SEND_ALERT` or
        // scrubbing secrets so callers can retry with a larger buffer on `BufferTooSmall`.
        let res = if (self.flags & HS_FLAG_SERVER_APP_TX_ACTIVE) != 0 {
            if tx_out.len() < 24 {
                return Err(TlsError::BufferTooSmall);
            }
            let mut s_key = [0u8; 16];
            let mut s_iv = [0u8; 12];
            traffic_keys_into(sym, &self.server_app_secret, &mut s_key, &mut s_iv);
            let enc = encrypt_record_with_key(sym, &s_key, &s_iv, 0, CT_ALERT, &[2, desc], tx_out);
            zeroize(&mut s_key);
            zeroize(&mut s_iv);
            enc
        } else {
            if tx_out.len() < 7 {
                return Err(TlsError::BufferTooSmall);
            }
            let ver_lo = if (self.flags & HS_FLAG_HRR_SENT) != 0 {
                0x03
            } else {
                0x01
            };
            tx_out[..7].copy_from_slice(&[CT_ALERT, 0x03, ver_lo, 0x00, 0x02, 0x02, desc]);
            Ok(7)
        };
        if matches!(res, Err(TlsError::BufferTooSmall | TlsError::CryptoBusy)) {
            return res;
        }
        self.flags &= !HS_FLAG_CAN_SEND_ALERT;
        self.clear_secrets();
        res
    }

    #[cold]
    #[inline(never)]
    fn poison_on_error(
        &mut self,
        err: TlsError,
        crypto: Option<(&mut dyn AsyncX25519, &mut dyn AsyncP256Sign)>,
    ) {
        if let Some((x25519, p256)) = crypto {
            if let X25519Op::InFlight(job) = self.x25519_op {
                x25519.cancel_x25519(job);
            }
            if let P256Op::InFlight(job) = self.p256_op {
                p256.cancel_p256_sign(job);
            }
        }
        self.x25519_op = X25519Op::NotNeeded;
        self.p256_op = P256Op::NotNeeded;
        self.state = HsState::Done;
        self.flags &= !(HS_FLAG_CH_READY | HS_FLAG_CF_READY);
        if err.alert_to_send().is_some() && (self.flags & HS_FLAG_TX_POISONED) == 0 {
            self.flags |= HS_FLAG_CAN_SEND_ALERT;
            self.clear_secrets_keep_alert_tx();
        } else {
            self.flags &= !HS_FLAG_CAN_SEND_ALERT;
            self.clear_secrets();
        }
    }

    /// Incrementally feed incoming TCP wire bytes into the handshake deframer.
    ///
    /// Handles arbitrary 1-byte TCP splits, multi-record fragmented `ClientHello`s,
    /// middlebox `ChangeCipherSpec`, plaintext pre-CH alerts, rejected 0-RTT records,
    /// and stops cleanly at record boundaries so pipelined HTTP stays untouched.
    #[inline(never)]
    pub fn feed_wire(&mut self, input: &[u8]) -> Result<usize, TlsError> {
        let res = self.feed_wire_inner(input);
        if let Err(e) = res {
            self.poison_on_error(e, None);
        }
        res
    }

    fn feed_wire_inner(&mut self, input: &[u8]) -> Result<usize, TlsError> {
        let mut off = 0usize;
        match self.state {
            HsState::AwaitClientHello | HsState::AwaitSecondClientHello => {
                let is_second = self.state == HsState::AwaitSecondClientHello;
                while off < input.len() && (self.flags & HS_FLAG_CH_READY) == 0 {
                    if self.rec_rem == 0 {
                        let need = 5 - self.rec_hdr_len as usize;
                        let take = (input.len() - off).min(need);
                        let start = self.rec_hdr_len as usize;
                        self.rec_hdr[start..start + take].copy_from_slice(&input[off..off + take]);
                        self.rec_hdr_len += take as u8;
                        off += take;
                        if self.rec_hdr_len < 5 {
                            break;
                        }
                        let rtype = self.rec_hdr[0];
                        let ver_hi = self.rec_hdr[1];
                        let ver_lo = self.rec_hdr[2];
                        let rlen = u16::from_be_bytes([self.rec_hdr[3], self.rec_hdr[4]]);

                        // Null-cipher record version: any `0x03xx` accepted before version lock
                        // (`tls_record.cc:121`); 0-RTT app-data requires `0x0303`.
                        if ver_hi != 0x03 {
                            return Err(TlsError::ProtocolVersion);
                        }
                        if rtype != CT_HANDSHAKE {
                            off += self.feed_wire_ch_special(is_second, &input[off..])?;
                            continue;
                        }
                        // Zero-length handshake record -> UnexpectedMessage (RFC 8446 §5.1).
                        if rlen == 0 {
                            return Err(TlsError::UnexpectedMessage);
                        }
                        if rlen > MAX_TLS_PLAINTEXT as u16 {
                            return Err(TlsError::RecordOverflow);
                        }
                        // `DIFF-5-15`: cap ClientHello record fragment count.
                        self.ch_fragments = self.ch_fragments.saturating_add(1);
                        if self.ch_fragments > self.max_ch_fragments {
                            return Err(TlsError::UnexpectedMessage);
                        }
                        if !is_second && (self.flags & HS_FLAG_CH_REC_VER_SET) == 0 {
                            self.ch_rec_ver = [ver_hi, ver_lo];
                            self.flags |= HS_FLAG_CH_REC_VER_SET;
                        }
                        self.rec_rem = rlen;
                    } else if self.rec_hdr[0] != CT_HANDSHAKE {
                        off += self.feed_wire_ch_special(is_second, &input[off..])?;
                        continue;
                    }

                    let take = (input.len() - off).min(self.rec_rem as usize);

                    // Handshake fragment (`CT_HANDSHAKE`).
                    let bl = self.buf_len as usize;
                    if bl >= 4 {
                        let ch_len = 4 + (((self.buf[1] as usize) << 16)
                            | ((self.buf[2] as usize) << 8)
                            | (self.buf[3] as usize));
                        if bl + take > ch_len {
                            return Err(TlsError::UnexpectedMessage);
                        }
                    }
                    if bl + take > MAX_HANDSHAKE_BUF {
                        // `BSSL-DIFF-1-16` / `DIFF-R07`: oversized handshake msg -> IllegalParameter (47).
                        return Err(TlsError::IllegalParameter);
                    }
                    self.buf[bl..bl + take].copy_from_slice(&input[off..off + take]);
                    self.buf_len = (bl + take) as u16;
                    self.rec_rem -= take as u16;
                    off += take;

                    if self.buf_len >= 1 && self.buf[0] != 0x01 {
                        return Err(TlsError::UnexpectedMessage);
                    }
                    if self.buf_len >= 4 {
                        let ch_len = 4 + (((self.buf[1] as usize) << 16)
                            | ((self.buf[2] as usize) << 8)
                            | (self.buf[3] as usize));
                        if ch_len > MAX_HANDSHAKE_BUF {
                            return Err(TlsError::IllegalParameter);
                        }
                        if ch_len < 42 {
                            return Err(TlsError::DecodeError);
                        }
                        if (self.buf_len as usize) > ch_len {
                            return Err(TlsError::UnexpectedMessage);
                        }
                        if (self.buf_len as usize) == ch_len && self.rec_rem == 0 {
                            self.rec_hdr_len = 0;
                            self.flags |= HS_FLAG_CH_READY;
                            break;
                        }
                    }
                    if self.rec_rem == 0 {
                        self.rec_hdr_len = 0;
                    }
                }
                Ok(off)
            }
            HsState::AwaitClientFinished => {
                while off < input.len() && (self.flags & HS_FLAG_CF_READY) == 0 {
                    if self.rec_rem == 0 {
                        let need = 5 - self.rec_hdr_len as usize;
                        let take = (input.len() - off).min(need);
                        let start = self.rec_hdr_len as usize;
                        self.rec_hdr[start..start + take].copy_from_slice(&input[off..off + take]);
                        self.rec_hdr_len += take as u8;
                        off += take;
                        if self.rec_hdr_len < 5 {
                            break;
                        }
                        // `REMOVE-01` / `REMOVE-12` / `DIFF-R09`: once encryption is active,
                        // enforce `0x0303` unconditionally on ALL records (including CCS).
                        if self.rec_hdr[1] != 0x03 || self.rec_hdr[2] != 0x03 {
                            return Err(TlsError::ProtocolVersion);
                        }
                        let rlen = u16::from_be_bytes([self.rec_hdr[3], self.rec_hdr[4]]);
                        if (rlen as usize) > MAX_TLS_CIPHERTEXT {
                            return Err(TlsError::RecordOverflow);
                        }
                        if (rlen as usize) > MAX_HANDSHAKE_BUF {
                            // Records > 4 KiB (padded up to 16401 B) can be processed directly via
                            // `process_client_finished_wire` using `RecordScratch`.
                            return Err(TlsError::RecordOverflow);
                        }
                        self.buf_len = 0;
                        if rlen == 0 {
                            // 0-byte record falls through to AEAD-first check (`BadRecordMac`).
                            self.rec_hdr_len = 0;
                            self.flags |= HS_FLAG_CF_READY;
                            break;
                        }
                        self.rec_rem = rlen;
                    }

                    let take = (input.len() - off).min(self.rec_rem as usize);
                    let bl = self.buf_len as usize;
                    if bl + take > MAX_HANDSHAKE_BUF {
                        return Err(TlsError::RecordOverflow);
                    }
                    self.buf[bl..bl + take].copy_from_slice(&input[off..off + take]);
                    self.buf_len = (bl + take) as u16;
                    self.rec_rem -= take as u16;
                    off += take;

                    if self.rec_rem == 0 {
                        let rtype = self.rec_hdr[0];
                        self.rec_hdr_len = 0;
                        // `REMOVE-01` / `DIFF-R01`: ONLY exact `{0x01}` middlebox CCS bypasses AEAD!
                        // Plaintext CT_ALERT and malformed CCS fall through to AEAD (`BadRecordMac`).
                        // `LOW-2`: RFC 8446 §5.1 forbids CCS interleaving inside a fragmented
                        // `ClientFinished` message (`self.cf_len > 0`).
                        if rtype == CT_CHANGE_CIPHER_SPEC && self.buf_len == 1 && self.buf[0] == 0x01
                        {
                            if self.cf_len > 0 || self.ccs_count >= MAX_FLIGHT_CCS {
                                return Err(TlsError::UnexpectedMessage);
                            }
                            self.ccs_count += 1;
                            self.buf[0] = 0;
                            self.buf_len = 0;
                            continue;
                        }
                        self.flags |= HS_FLAG_CF_READY;
                        break;
                    }
                }
                Ok(off)
            }
            HsState::WaitingCrypto => Ok(0),
            HsState::Done => Err(TlsError::UnexpectedMessage),
        }
    }

    /// Cold-split handler for non-`CT_HANDSHAKE` records arriving while awaiting
    /// `ClientHello` / `ClientHello2` (plaintext `CT_ALERT`, middlebox `CCS`, and
    /// rejected 0-RTT `CT_APPLICATION_DATA` skipping).
    #[cold]
    #[inline(never)]
    fn feed_wire_ch_special(
        &mut self,
        is_second: bool,
        input: &[u8],
    ) -> Result<usize, TlsError> {
        let rtype = self.rec_hdr[0];
        if self.rec_rem == 0 {
            let ver_lo = self.rec_hdr[2];
            let rlen = u16::from_be_bytes([self.rec_hdr[3], self.rec_hdr[4]]);
            if self.buf_len != 0 {
                return Err(TlsError::UnexpectedMessage);
            }
            if rtype == CT_ALERT {
                if rlen != 2 {
                    return Err(TlsError::DecodeError);
                }
                self.rec_rem = 2;
            } else if is_second && rtype == CT_CHANGE_CIPHER_SPEC {
                if self.ccs_count >= MAX_FLIGHT_CCS || rlen != 1 {
                    return Err(TlsError::UnexpectedMessage);
                }
                self.rec_rem = 1;
            } else if is_second
                && rtype == CT_APPLICATION_DATA
                && (self.flags & HS_FLAG_SKIP_EARLY_DATA) != 0
            {
                if ver_lo != 0x03 {
                    return Err(TlsError::ProtocolVersion);
                }
                if (rlen as usize) > MAX_TLS_CIPHERTEXT {
                    return Err(TlsError::RecordOverflow);
                }
                let added = (rlen as usize).saturating_add(5);
                let total_skip = (self.early_data_skipped as usize).saturating_add(added);
                if total_skip > MAX_EARLY_DATA_SKIPPED as usize {
                    return Err(TlsError::UnexpectedMessage);
                }
                self.early_data_skipped = total_skip as u16;
                // `W2A-02` / `W2B-02`: reset header framing immediately on 0-length
                // skipped early-data records so the loop never re-parses stale bytes.
                if rlen == 0 {
                    self.rec_hdr_len = 0;
                    return Ok(0);
                }
                self.rec_rem = rlen;
            } else {
                return Err(TlsError::UnexpectedMessage);
            }
        }

        let take = input.len().min(self.rec_rem as usize);
        if is_second && rtype == CT_APPLICATION_DATA {
            self.rec_rem -= take as u16;
            if self.rec_rem == 0 {
                self.rec_hdr_len = 0;
            }
            return Ok(take);
        }

        // Plaintext CT_ALERT (2 B) or middlebox CCS before CH2 (1 B).
        let expected_len = if rtype == CT_ALERT { 2usize } else { 1usize };
        let cur = expected_len - self.rec_rem as usize;
        self.cf_buf[cur..cur + take].copy_from_slice(&input[..take]);
        self.rec_rem -= take as u16;
        if self.rec_rem == 0 {
            self.rec_hdr_len = 0;
            if rtype == CT_ALERT {
                match classify_tls13_alert(
                    self.cf_buf[0],
                    self.cf_buf[1],
                    &mut self.warning_alerts_rx,
                ) {
                    AlertAction::CloseNotify => return Err(TlsError::PeerAlert(1, 0)),
                    AlertAction::DiscardWarning => {}
                    AlertAction::Fatal(e) => return Err(e),
                }
            } else {
                // `W2A-04`: malformed 1-byte plaintext CCS before CH2 -> UnexpectedMessage (10).
                if self.cf_buf[0] != 0x01 {
                    return Err(TlsError::UnexpectedMessage);
                }
                self.ccs_count += 1;
            }
        }
        Ok(take)
    }

    /// Process one complete wire record directly in `AwaitClientFinished` using `RecordScratch`,
    /// supporting RFC 8446 §5.4 padded records up to `MAX_TLS_CIPHERTEXT` (16,640 B / 16,401 B valid
    /// AES-128-GCM) without increasing `HandshakeSlot`'s 4 KiB buffer (`REMOVE-09` / `DIFF-R02`).
    ///
    /// Returns `Ok((consumed_wire_bytes, HandshakePoll))`.
    pub fn process_client_finished_wire(
        &mut self,
        wire: &[u8],
        config: &ServerConfig<'_>,
        sym: &mut dyn SymCrypto,
        scratch: &mut RecordScratch,
        tx_out: &mut [u8],
    ) -> Result<(usize, HandshakePoll), TlsError> {
        if self.state != HsState::AwaitClientFinished {
            return Err(TlsError::UnexpectedMessage);
        }
        // Only use direct wire path when `feed_wire` has not buffered a partial record.
        if self.rec_hdr_len > 0 || self.rec_rem > 0 || (self.flags & HS_FLAG_CF_READY) != 0 {
            return Err(TlsError::UnexpectedMessage);
        }
        if wire.len() < 5 {
            return Ok((0, HandshakePoll::NeedInput));
        }
        if wire[1] != 0x03 || wire[2] != 0x03 {
            self.poison_on_error(TlsError::ProtocolVersion, None);
            return Err(TlsError::ProtocolVersion);
        }
        let rtype = wire[0];
        let rlen = u16::from_be_bytes([wire[3], wire[4]]) as usize;
        if rlen > MAX_TLS_CIPHERTEXT {
            self.poison_on_error(TlsError::RecordOverflow, None);
            return Err(TlsError::RecordOverflow);
        }
        let total = 5 + rlen;
        if wire.len() < total {
            return Ok((0, HandshakePoll::NeedInput));
        }
        if rtype == CT_CHANGE_CIPHER_SPEC && rlen == 1 && wire[5] == 0x01 {
            // `LOW-2`: forbid middlebox CCS once a fragmented `ClientFinished` has started.
            if self.cf_len > 0 || self.ccs_count >= MAX_FLIGHT_CCS {
                self.poison_on_error(TlsError::UnexpectedMessage, None);
                return Err(TlsError::UnexpectedMessage);
            }
            self.ccs_count += 1;
            return Ok((total, HandshakePoll::NeedInput));
        }
        let hdr = [wire[0], wire[1], wire[2], wire[3], wire[4]];
        let body = &wire[5..total];
        let rec_len = body.len();
        let mut tag = [0u8; 16];
        if rec_len >= 16 {
            let ct_len = rec_len - 16;
            scratch.buf[..ct_len].copy_from_slice(&body[..ct_len]);
            tag.copy_from_slice(&body[ct_len..rec_len]);
        }
        match self.decrypt_and_handle_hs_record_in_scratch(
            &hdr, rec_len, &tag, config, sym, scratch, tx_out,
        ) {
            Ok(p) => Ok((total, p)),
            Err(e) => {
                self.poison_on_error(e, None);
                Err(e)
            }
        }
    }

    /// Drive the non-blocking TLS 1.3 handshake state machine forward (plain X25519 `0x001D`).
    pub fn poll(
        &mut self,
        config: &ServerConfig<'_>,
        x25519: &mut dyn AsyncX25519,
        p256: &mut dyn AsyncP256Sign,
        sym: &mut dyn SymCrypto,
        scratch: &mut RecordScratch,
        tx_out: &mut [u8],
    ) -> Result<HandshakePoll, TlsError> {
        self.poll_with_mlkem(config, x25519, p256, sym, scratch, tx_out, None)
    }

    /// Drive the non-blocking TLS 1.3 handshake state machine forward, optionally enabling
    /// hybrid post-quantum `X25519MLKEM768` (`0x11EC`, `draft-ietf-tls-ecdhe-mlkem`) when
    /// `mlkem` is `Some(m)` with `m.is_available() == true`.
    ///
    /// Plain X25519 (`0x001D`) handshakes (`mlkem` absent/unavailable or X25519-only clients)
    /// never invoke `mlkem` (0.0% overhead).
    #[allow(clippy::too_many_arguments)]
    pub fn poll_with_mlkem(
        &mut self,
        config: &ServerConfig<'_>,
        x25519: &mut dyn AsyncX25519,
        p256: &mut dyn AsyncP256Sign,
        sym: &mut dyn SymCrypto,
        scratch: &mut RecordScratch,
        tx_out: &mut [u8],
        mlkem: Option<&mut dyn Mlkem768Encaps>,
    ) -> Result<HandshakePoll, TlsError> {
        let res = match self.state {
            HsState::AwaitClientHello | HsState::AwaitSecondClientHello => {
                if (self.flags & HS_FLAG_CH_READY) == 0 {
                    return Ok(HandshakePoll::NeedInput);
                }
                self.process_client_hello(config, x25519, p256, sym, scratch, tx_out, mlkem)
            }
            HsState::WaitingCrypto => self.poll_waiting_crypto(config, x25519, p256, sym, tx_out),
            HsState::AwaitClientFinished => {
                if (self.flags & HS_FLAG_CF_READY) == 0 {
                    return Ok(HandshakePoll::NeedInput);
                }
                self.process_client_finished_buffered(config, sym, scratch, tx_out)
            }
            HsState::Done => Err(TlsError::UnexpectedMessage),
        };
        // Neon #15 TLS-15-01: Exempt both `AwaitClientHello` (HRR emission) and `WaitingCrypto`
        // (server flight emission) on `BufferTooSmall` so a short `tx_out` retry does not poison
        // the `HandshakeSlot`.
        if let Err(e) = res
            && !(matches!(self.state, HsState::AwaitClientHello | HsState::WaitingCrypto)
                && e == TlsError::BufferTooSmall)
        {
            self.poison_on_error(e, Some((x25519, p256)));
        }
        res
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn process_client_hello(
        &mut self,
        config: &ServerConfig<'_>,
        x25519: &mut dyn AsyncX25519,
        p256: &mut dyn AsyncP256Sign,
        sym: &mut dyn SymCrypto,
        scratch: &mut RecordScratch,
        tx_out: &mut [u8],
        mlkem: Option<&mut dyn Mlkem768Encaps>,
    ) -> Result<HandshakePoll, TlsError> {
        let is_hrr = self.state == HsState::AwaitSecondClientHello;
        // `Neon #19 MED-03`: treat `mlkem` as enabled iff `Some(m)` reports `is_available()`.
        // Callers passing `Some(&mut NoMlkem768)` behave identically to `None` (0.0% overhead,
        // never selecting `0x11EC` or emitting an `0x11EC` HelloRetryRequest).
        let mlkem = mlkem.filter(|m| m.is_available());
        let ch_len = (self.buf_len as usize).min(MAX_HANDSHAKE_BUF);
        let parsed = parse_client_hello(&self.buf[..ch_len])?;

        if !parsed.has_aes128_gcm_sha256 {
            return Err(TlsError::HandshakeFailure);
        }

        // Strict ALPN & RFC 8737 isolation (`BSSL-DIFF-1-03/05`, `REMOVE-07`, `DIFF-07`):
        // - No ALPN extension -> `SelectedAlpn::None`.
        // - `acme-tls/1` MUST be the SOLE offered ALPN and armed (`acme_alpn_cert_der.is_some()`).
        // - Otherwise `http/1.1` if offered; unmatched ALPN aborts with `NoApplicationProtocol` (120).
        let alpn = if !parsed.has_alpn {
            SelectedAlpn::None
        } else if parsed.alpn_acme_tls1 {
            if parsed.alpn_proto_count == 1 && config.acme_alpn_cert_der.is_some() {
                SelectedAlpn::AcmeTls1
            } else {
                return Err(TlsError::NoApplicationProtocol);
            }
        } else if parsed.alpn_http11 {
            SelectedAlpn::Http11
        } else {
            return Err(TlsError::NoApplicationProtocol);
        };

        let has_ecdsa_p256_sha256 = parsed.has_ecdsa_p256_sha256;
        let (decision, resumed_now) = if is_hrr {
            resolve_hrr_ch2(
                &self.buf[..ch_len],
                &parsed,
                alpn,
                mlkem.is_some(),
                &self.legacy_session_id[..(self.legacy_session_id_len as usize).min(32)],
                self.alpn,
                &mut self.flags,
                &self.transcript,
                &mut self.early_secret,
                &mut self.cert_hash,
                sym,
            )?
        } else {
            self.alpn = alpn;
            let sid_len = parsed.legacy_session_id.len().min(32);
            self.legacy_session_id_len = sid_len as u8;
            self.legacy_session_id[..sid_len]
                .copy_from_slice(&parsed.legacy_session_id[..sid_len]);

            // RFC 8446 §4.2.9: `pre_shared_key` requires `psk_key_exchange_modes`.
            if parsed.psk_offer_count > 0 && !parsed.has_psk_key_exchange_modes {
                return Err(TlsError::MissingExtension);
            }

            // RFC 8446 §4.2.9 / `BSSL-DIFF-1-07` / `BSSL-DIFF-4` DIFF-02: gate NST on `psk_dhe_ke`.
            if parsed.psk_dhe_ke {
                self.flags |= HS_FLAG_ACCEPT_PSK_DHE;
            } else {
                self.flags &= !HS_FLAG_ACCEPT_PSK_DHE;
            }

            // RFC 8446 §9.2 / `BSSL-DIFF-1-02/09`: PFS-only requires BOTH `supported_groups` and `key_share`.
            if !parsed.has_supported_groups || !parsed.has_key_share {
                return Err(TlsError::MissingExtension);
            }

            // Negotiate key exchange group (`X25519MLKEM768 = 0x11EC` when `mlkem` is available vs
            // plain `X25519 = 0x001D` with 0.0% overhead when `mlkem` is absent/unavailable).
            let decision = if mlkem.is_some() {
                if !parsed.supports_x25519mlkem768 && !parsed.has_supported_x25519 {
                    return Err(TlsError::HandshakeFailure);
                }
                if parsed.supports_x25519mlkem768
                    && let Some((off, len)) = parsed.x25519mlkem768_share_range
                {
                    let ek_off = validate_pq_share(off, len)?;
                    self.flags |= HS_FLAG_PQ_MLKEM768;
                    GroupDecision::ReadyPq { ek_off }
                } else if parsed.has_supported_x25519
                    && let Some(ks) = parsed.x25519_key_share
                {
                    let pk = extract_x25519_share(ks)?;
                    self.flags &= !HS_FLAG_PQ_MLKEM768;
                    GroupDecision::ReadyX25519(pk)
                } else if parsed.supports_x25519mlkem768 {
                    self.flags |= HS_FLAG_PQ_MLKEM768;
                    GroupDecision::NeedHrr
                } else {
                    self.flags &= !HS_FLAG_PQ_MLKEM768;
                    GroupDecision::NeedHrr
                }
            } else {
                if !parsed.has_supported_x25519 {
                    return Err(TlsError::HandshakeFailure);
                }
                self.flags &= !HS_FLAG_PQ_MLKEM768;
                if let Some(ks) = parsed.x25519_key_share {
                    GroupDecision::ReadyX25519(extract_x25519_share(ks)?)
                } else {
                    GroupDecision::NeedHrr
                }
            };

            // `MED-6`: never enable rejected 0-RTT record skipping on `acme-tls/1` (RFC 8737).
            if parsed.early_data_offered && self.alpn != SelectedAlpn::AcmeTls1 {
                self.flags |= HS_FLAG_SKIP_EARLY_DATA;
            }

            let has_selected_share = !matches!(decision, GroupDecision::NeedHrr);

            // Stateless PSK ticket resumption (PFS-only `psk_dhe_ke`, index 0 only per `DIFF-5-10`,
            // skipped for `acme-tls/1` per RFC 8737, refused when wall clock is unsynced).
            let resumed = if self.alpn != SelectedAlpn::AcmeTls1
                && parsed.psk_dhe_ke
                && config.now_unix_secs > 0
                && (config.ticket_key.is_some() || config.prev_ticket_key.is_some())
                && let Some(offer) = parsed.psk_offer_0
            {
                if try_resume_psk_ch1(
                    &self.buf[..ch_len],
                    self.alpn,
                    config,
                    offer,
                    parsed.psk_binders_offset,
                    has_selected_share,
                    &mut self.early_secret,
                    &mut self.cert_hash,
                    sym,
                )? {
                    self.flags |= HS_FLAG_PSK_RESUMED;
                    true
                } else {
                    false
                }
            } else {
                false
            };
            if !resumed {
                self.flags &= !HS_FLAG_PSK_RESUMED;
                zeroize(&mut self.cert_hash);
            }
            (decision, resumed)
        };

        // `BSSL-DIFF-1-19`: validate server certificate availability BEFORE HRR / ephemeral keygen.
        if !resumed_now {
            if !has_ecdsa_p256_sha256 {
                return Err(TlsError::HandshakeFailure);
            }
            self.validate_server_cert_config(config)?;
            self.early_secret = FULL_DERIVED_EARLY_SECRET;
        }

        // `BSSL-DIFF-1-01` / `REMOVE-06`: client supports our group in `supported_groups` but did
        // not predict a matching share in ClientHello1 -> emit `HelloRetryRequest(negotiated_group)`.
        let (client_pk, pq_ek_off): (&[u8; 32], Option<usize>) = match decision {
            GroupDecision::NeedHrr => {
                return self.emit_hello_retry_request(ch_len, sym, tx_out);
            }
            GroupDecision::ReadyX25519(pk) => (pk, None),
            GroupDecision::ReadyPq { ek_off } => {
                let share = self
                    .buf
                    .get(ek_off..ek_off + X25519MLKEM768_CLIENT_SHARE_LEN)
                    .ok_or(TlsError::IllegalParameter)?;
                let (ek_slice, pk_slice) = share.split_at(MLKEM768_EK_LEN);
                let ek: &[u8; MLKEM768_EK_LEN] =
                    ek_slice.try_into().map_err(|_| TlsError::IllegalParameter)?;
                let pk: &[u8; 32] = pk_slice.try_into().map_err(|_| TlsError::IllegalParameter)?;
                // `Neon #19 LOW-01`: validate FIPS 203 §7.2 ML-KEM-768 encapsulation key modulus
                // (`< 3329` for all 768 12-bit coefficients in `ek[..1152]`) in constant time
                // BEFORE `generate_ephemeral()`, `submit_x25519()`, CSPRNG, or `mlkem.encaps()`.
                if !is_valid_mlkem768_ek_ct(ek) {
                    return Err(TlsError::IllegalParameter);
                }
                (pk, Some(ek_off))
            }
        };

        // `DIFF-5-08`: reject all Curve25519 small-order points in constant time BEFORE
        // generating keys, running ML-KEM-768, or launching P-256 signing!
        if is_low_order_x25519_ct(client_pk) {
            return Err(TlsError::IllegalParameter);
        }

        if pq_ek_off.is_some() && mlkem.is_none() {
            return Err(TlsError::CryptoFault);
        }
        // Borrow ephemeral keypair in-place to avoid 64 B unaligned RV32 stack copy.
        let mut eph = x25519.generate_ephemeral()?;
        self.server_pk.copy_from_slice(&eph.1);

        // `Elegance #11` + `Neon #34 Rank 1/7`: Submit async hardware X25519 (SCE PKE) directly
        // from stack-local `(server_sk, client_pk)` BEFORE `fill_random(server_random)`,
        // ML-KEM-768 encaps, and transcript hashing so SHA-256 + TRNG overlap hardware PKE!
        let submit_res = x25519.submit_x25519(&eph.0, client_pk);
        zeroize(&mut eph.0);
        match submit_res {
            Ok(job) => self.x25519_op = X25519Op::InFlight(job),
            Err(CryptoError::InvalidInput) => return Err(TlsError::IllegalParameter),
            Err(e) => return Err(e.into()),
        }
        sym.fill_random(&mut self.server_random)?;

        if let Some(ek_off) = pq_ek_off {
            let Some(mlkem_provider) = mlkem else {
                return Err(TlsError::CryptoFault);
            };
            self.run_pq_mlkem_encaps(ch_len, ek_off, mlkem_provider, sym)?;
        } else {
            // Plain X25519: update transcript with complete ClientHello (if HRR already happened,
            // transcript holds `message_hash || HRR` and we append CH2; on CH1, `self.transcript`
            // is already freshly initialized by `new()` / `reset()`).
            self.transcript.update_with(&self.buf[..ch_len], sym);
            zeroize(&mut self.buf[..ch_len]);
            self.buf_len = 0;
        }
        self.flags &= !HS_FLAG_CH_READY;

        // Stream and hash ServerHello up front (0 large stack buffer) so X25519 || P-256 overlap!
        self.hash_server_hello_into_transcript(sym);
        self.th_sh = self.transcript.finalize_clone_with(sym);

        if pq_ek_off.is_some() {
            // `Neon #34 Rank 1` + `Neon #42 Rank 3`: issue one non-blocking poll right after
            // ML-KEM-768 encaps & `th_sh` via shared `poll_and_derive_x25519` (dropping the
            // 36 B `early_shared` stack buffer while still overlapping SCE PKE Phase 2 with
            // `EE+Cert+CV` hashing and BIO P-256 reload).
            self.poll_and_derive_x25519(x25519, sym)?;
        }

        // Hash pre-encoded EncryptedExtensions up front (zero stack buffer, `Neon #34 Rank 6`).
        self.transcript
            .update_with(encrypted_extensions_wire(self.alpn), sym);

        if !resumed_now {
            // Full handshake: pin `cert_hash` (`DIFF-5-05` / `REMOVE-03`) and feed the serialized
            // TLS `Certificate` message into the transcript hash. Fast path (`OPT-3A`): reuse
            // `config.prebaked_cert_msg` directly (0 copy, 0 extra SHA-256!).
            if self.alpn != SelectedAlpn::AcmeTls1
                && let Some(prebaked) = config.prebaked_cert_msg
            {
                self.cert_hash = *prebaked.sha256();
                self.transcript.update_with(prebaked.wire(), sym);
            } else {
                self.hash_live_certificate_message(config, sym, scratch)?;
            }
            let th_cert = self.transcript.finalize_clone_with(sym);

            const CV_PREFIX: [u8; 98] = {
                let mut buf = [0x20u8; 98];
                let label = b"TLS 1.3, server CertificateVerify";
                let mut i = 0;
                while i < label.len() {
                    buf[64 + i] = label[i];
                    i += 1;
                }
                buf[97] = 0x00;
                buf
            };
            self.cv_digest = sym.sha256_slices(&[&CV_PREFIX, &th_cert]);
            self.p256_op = P256Op::PendingSubmit;
        } else {
            self.p256_op = P256Op::NotNeeded;
        }

        self.state = HsState::WaitingCrypto;
        // Submit any pending X25519 and P-256 immediately in the same poll() call and poll once.
        self.poll_waiting_crypto(config, x25519, p256, sym, tx_out)
    }

    /// Hybrid PQ ML-KEM-768 encapsulation (`NEON29-M01`: `-1,120 B` stack!).
    ///
    /// Hashes `ClientHello` into `self.transcript`, stages `ek` into the upper region
    /// `self.buf[1088..2272]` (disjoint from `self.buf[0..1088]`, zero stack copy!), runs
    /// `mlkem.encaps(...)` writing `ct` DIRECTLY into `self.buf[..1088]` and `ss` DIRECTLY into
    /// `self.pq_mlkem_ss`, and scrubs all temporary/ClientHello bytes unconditionally (including
    /// `ct` & `ss` on error)!
    #[inline(never)]
    fn run_pq_mlkem_encaps(
        &mut self,
        ch_len: usize,
        ek_off: usize,
        mlkem: &mut dyn Mlkem768Encaps,
        sym: &mut dyn SymCrypto,
    ) -> Result<(), TlsError> {
        const {
            assert!(
                MAX_HANDSHAKE_BUF >= MLKEM768_CT_LEN + MLKEM768_EK_LEN,
                "MAX_HANDSHAKE_BUF must fit disjoint ct + ek"
            );
        }
        self.transcript.update_with(&self.buf[..ch_len], sym);

        let mut m = [0u8; 32];
        if let Err(e) = sym.fill_random(&mut m) {
            zeroize(&mut m);
            return Err(e.into());
        }

        // Move `ek` (`1,184 B`) out of `[0..1088]` into `[1088..2272]` so `ct` writes directly
        // into `self.buf[..1088]` with zero stack buffer (`NEON29-M01`, `#![forbid(unsafe_code)]`).
        self.buf
            .copy_within(ek_off..ek_off + MLKEM768_EK_LEN, MLKEM768_CT_LEN);
        let clear_rest_len = ch_len
            .max(MLKEM768_CT_LEN + MLKEM768_EK_LEN)
            .saturating_sub(MLKEM768_CT_LEN);

        let enc_res = {
            let (ct_slice, rest) = self.buf.split_at_mut(MLKEM768_CT_LEN);
            let ct_out: &mut [u8; MLKEM768_CT_LEN] =
                ct_slice.try_into().map_err(|_| TlsError::CryptoFault)?;
            let ek: &[u8; MLKEM768_EK_LEN] = rest[..MLKEM768_EK_LEN]
                .try_into()
                .map_err(|_| TlsError::IllegalParameter)?;
            let res = mlkem.encaps(ek, &m, ct_out, &mut self.pq_mlkem_ss);
            zeroize(&mut rest[..clear_rest_len]);
            res
        };
        zeroize(&mut m);

        if let Err(e) = enc_res {
            zeroize(&mut self.buf[..MLKEM768_CT_LEN]);
            zeroize(&mut self.pq_mlkem_ss);
            self.buf_len = 0;
            return Err(match e {
                CryptoError::InvalidInput => TlsError::IllegalParameter,
                other => other.into(),
            });
        }

        self.buf_len = 0;
        self.flags |= HS_FLAG_PQ_CT_IN_BUF;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn hash_live_certificate_message(
        &mut self,
        config: &ServerConfig<'_>,
        sym: &dyn SymCrypto,
        scratch: &mut RecordScratch,
    ) -> Result<(), TlsError> {
        let cert_len =
            self.write_certificate_message(config, &mut scratch.buf, MAX_TLS_PLAINTEXT)?;
        self.cert_hash = sym.sha256(&scratch.buf[..cert_len]);
        self.transcript.update_with(&scratch.buf[..cert_len], sym);
        zeroize(&mut scratch.buf[..cert_len]);
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn emit_hello_retry_request(
        &mut self,
        ch1_len: usize,
        sym: &dyn SymCrypto,
        tx_out: &mut [u8],
    ) -> Result<HandshakePoll, TlsError> {
        // RFC 8446 §4.4.1 synthetic `message_hash`.
        let mut hrr_buf = [0u8; 92];
        let hrr_len = self.encode_server_hello_header(true, &mut hrr_buf);
        let ccs_len = if self.legacy_session_id_len > 0 { 6 } else { 0 };
        if tx_out.len() < 5 + hrr_len + ccs_len {
            // `Neon #19 MED-02`: clear all transient CH1/PSK/HRR state before returning
            // `BufferTooSmall` so a retry (potentially after ticket expiry or config rotation)
            // cannot carry stale `HS_FLAG_PSK_RESUMED`, `cert_hash`, or `early_secret`.
            self.flags &= !(HS_FLAG_PSK_RESUMED
                | HS_FLAG_PQ_MLKEM768
                | HS_FLAG_SKIP_EARLY_DATA
                | HS_FLAG_ACCEPT_PSK_DHE);
            self.alpn = SelectedAlpn::None;
            self.legacy_session_id_len = 0;
            self.legacy_session_id.fill(0);
            zeroize(&mut self.early_secret);
            zeroize(&mut self.cert_hash);
            return Err(TlsError::BufferTooSmall);
        }
        let ch1_hash = sym.sha256(&self.buf[..ch1_len]);
        zeroize(&mut self.buf[..ch1_len]);
        self.transcript = Sha256::new();
        self.transcript.update_with(&[0xfe, 0x00, 0x00, 0x20], sym);
        self.transcript.update_with(&ch1_hash, sym);
        self.transcript.update_with(&hrr_buf[..hrr_len], sym);
        let mut tx_pos = 0usize;
        tx_out[..5].copy_from_slice(&[
            CT_HANDSHAKE,
            0x03,
            0x03,
            (hrr_len >> 8) as u8,
            (hrr_len & 0xff) as u8,
        ]);
        tx_pos += 5;
        tx_out[tx_pos..tx_pos + hrr_len].copy_from_slice(&hrr_buf[..hrr_len]);
        tx_pos += hrr_len;
        if ccs_len > 0 {
            tx_out[tx_pos..tx_pos + 6].copy_from_slice(&[
                CT_CHANGE_CIPHER_SPEC,
                0x03,
                0x03,
                0x00,
                0x01,
                0x01,
            ]);
            tx_pos += 6;
        }

        self.flags |= HS_FLAG_HRR_SENT;
        self.flags &= !HS_FLAG_CH_READY;
        self.buf_len = 0;
        self.rec_hdr_len = 0;
        self.rec_rem = 0;
        self.ch_fragments = 0;
        self.ccs_count = 0;
        self.state = HsState::AwaitSecondClientHello;
        Ok(HandshakePoll::WriteOutput(tx_pos))
    }

    #[inline(never)]
    fn validate_server_cert_config(&self, config: &ServerConfig<'_>) -> Result<(), TlsError> {
        if self.alpn == SelectedAlpn::AcmeTls1 {
            let Some(acme) = config.acme_alpn_cert_der else {
                return Err(TlsError::CryptoFault);
            };
            let _ = cert_chain_wire_len(&[acme])?;
            return Ok(());
        }
        let total_wire = cert_chain_wire_len(config.cert_chain)?;
        if total_wire > crate::PrebakedCertMsg::MAX_WIRE_LEN {
            return Err(TlsError::RecordOverflow);
        }
        if let Some(prebaked) = config.prebaked_cert_msg {
            // `XAUD-W3AB-M02`: verify prebaked message length matches live `cert_chain` framing.
            if prebaked.wire().len() != total_wire {
                return Err(TlsError::CryptoFault);
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn poll_and_derive_x25519(
        &mut self,
        x25519: &mut dyn AsyncX25519,
        sym: &dyn SymCrypto,
    ) -> Result<(), TlsError> {
        let X25519Op::InFlight(job) = self.x25519_op else {
            return Ok(());
        };
        let mut poll_res = x25519.poll_x25519(job);
        match &mut poll_res {
            CryptoPoll::Pending => Ok(()),
            CryptoPoll::Ready(Err(CryptoError::InvalidInput)) => {
                self.x25519_op = X25519Op::NotNeeded;
                Err(TlsError::IllegalParameter)
            }
            CryptoPoll::Ready(Err(e)) => {
                let err = (*e).into();
                self.x25519_op = X25519Op::NotNeeded;
                Err(err)
            }
            CryptoPoll::Ready(Ok(shared)) => {
                self.x25519_op = X25519Op::NotNeeded;
                // Defense-in-depth RFC 7748 §6.1 constant-time all-zero shared secret rejection.
                let is_zero = is_all_zero_ct(shared);
                if !is_zero {
                    self.derive_handshake_secrets(sym, shared);
                    self.x25519_op = X25519Op::Ready;
                }
                zeroize(shared);
                if is_zero {
                    Err(TlsError::IllegalParameter)
                } else {
                    Ok(())
                }
            }
        }
    }

    #[inline(never)]
    fn poll_waiting_crypto(
        &mut self,
        config: &ServerConfig<'_>,
        x25519: &mut dyn AsyncX25519,
        p256: &mut dyn AsyncP256Sign,
        sym: &mut dyn SymCrypto,
        tx_out: &mut [u8],
    ) -> Result<HandshakePoll, TlsError> {
        // 1. Submit any pending P-256 sign job in parallel (`DIFF-5-08`: propagate QueueFull;
        //    X25519 was already submitted in `process_client_hello` to overlap transcript hashing).
        if self.p256_op == P256Op::PendingSubmit {
            match p256.submit_p256_sign(&self.cv_digest) {
                Ok(job) => {
                    zeroize(&mut self.cv_digest);
                    self.p256_op = P256Op::InFlight(job);
                }
                Err(e) => {
                    return Err(e.into());
                }
            }
        }

        // 2. Poll in-flight X25519 job; derive handshake traffic/finished keys immediately
        //    so the raw ECDH shared secret never lingers in `HandshakeSlot` while P-256 runs.
        self.poll_and_derive_x25519(x25519, sym)?;

        // 3. Poll in-flight P-256 sign job (`DIFF-5-09`: validate `1 <= r < n && 1 <= s < n`).
        if let P256Op::InFlight(job) = self.p256_op {
            match p256.poll_p256_sign(job) {
                CryptoPoll::Pending => {}
                CryptoPoll::Ready(Err(e)) => {
                    self.p256_op = P256Op::NotNeeded;
                    return Err(e.into());
                }
                CryptoPoll::Ready(Ok(raw_sig)) => {
                    self.p256_op = P256Op::NotNeeded;
                    let r: &[u8; 32] = raw_sig[..32].try_into().unwrap();
                    let s: &[u8; 32] = raw_sig[32..64].try_into().unwrap();
                    if !is_valid_p256_scalar(r) || !is_valid_p256_scalar(s) {
                        return Err(TlsError::CryptoFault);
                    }
                    self.p256_sig = raw_sig;
                    self.p256_op = P256Op::Ready;
                }
            }
        }

        // 4. Yield if X25519 is still pending; or if P-256 is still pending, optionally emit
        //    early Part 1 (`ServerHello + [CCS] + Enc(seq=0, EE || Cert)`) overlapping BIO P-256!
        if let X25519Op::InFlight(job) = self.x25519_op {
            return Ok(HandshakePoll::PendingX25519(job));
        }
        if let P256Op::InFlight(job) = self.p256_op {
            if (self.flags
                & (HS_FLAG_EARLY_CERT_FLIGHT | HS_FLAG_EARLY_FLIGHT_SENT | HS_FLAG_PSK_RESUMED))
                == HS_FLAG_EARLY_CERT_FLIGHT
                && self.alpn != SelectedAlpn::AcmeTls1
            {
                let written = self.emit_server_flight_part(
                    ServerFlightPart::EarlyCert,
                    config,
                    sym,
                    tx_out,
                )?;
                return Ok(HandshakePoll::WriteOutput(written));
            }
            return Ok(HandshakePoll::PendingP256Sign(job));
        }

        // 5. Both crypto results are ready! Emit either Part 2 (`CV || SF`, seq=1) if Part 1 was
        //    already streamed early, or the classic single coalesced server flight (seq=0).
        let part = if (self.flags & HS_FLAG_EARLY_FLIGHT_SENT) != 0 {
            ServerFlightPart::LateVerify
        } else {
            ServerFlightPart::Full
        };
        let written = self.emit_server_flight_part(part, config, sym, tx_out)?;
        self.x25519_op = X25519Op::NotNeeded;
        self.p256_op = P256Op::NotNeeded;
        self.enter_await_client_finished();
        Ok(HandshakePoll::WriteOutput(written))
    }

    #[inline(never)]
    fn derive_handshake_secrets(&mut self, sym: &dyn SymCrypto, shared: &[u8; 32]) {
        // `self.early_secret` already holds `Derive-Secret(early_secret, "derived", Hash(""))`.
        // Unify PQ 2-slice (`mlkem_ss || x25519_ss`, RFC 10024) & Plain 1-slice (`x25519_ss`)
        // through a single `hmac_sha256_slices_into` call (`Neon #34 Rank 2`).
        let mut hs_secret = [0u8; 32];
        let pq = self.is_pq_hybrid();
        let ikm_parts: [&[u8]; 2] = [&self.pq_mlkem_ss, shared];
        let parts: &[&[u8]] = if pq { &ikm_parts } else { &ikm_parts[1..] };
        hmac_sha256_slices_into(sym, &self.early_secret, parts, &mut hs_secret);
        if pq {
            zeroize(&mut self.pq_mlkem_ss);
        }
        zeroize(&mut self.early_secret);
        let hs_prk = HkdfPrk::new(sym, &hs_secret);
        let mut hs_out = [[0u8; 32]; 3];
        hs_prk.derive_secrets_batch_into(
            sym,
            &[
                (b"c hs traffic", &self.th_sh),
                (b"s hs traffic", &self.th_sh),
                (b"derived", &EMPTY_SHA256),
            ],
            &mut hs_out,
        );
        drop(hs_prk);
        zeroize(&mut hs_secret);
        hmac_sha256_slices_into(sym, &hs_out[2], &[&[0u8; 32]], &mut self.master_secret);
        zeroize(&mut hs_out[2]);

        derive_hs_traffic_and_finished(
            sym,
            &hs_out[0],
            &mut self.c_hs_key,
            &mut self.c_hs_iv,
            &mut self.client_cf_key,
        );
        zeroize(&mut hs_out[0]);

        derive_hs_traffic_and_finished(
            sym,
            &hs_out[1],
            &mut self.s_hs_key,
            &mut self.s_hs_iv,
            &mut self.server_sf_key,
        );
        zeroize(&mut hs_out[1]);
    }

    fn enter_await_client_finished(&mut self) {
        self.buf_len = 0;
        self.rec_hdr_len = 0;
        self.rec_rem = 0;
        self.cf_len = 0;
        self.ccs_count = 0;
        self.client_hs_seq = 0;
        self.flags &= !(HS_FLAG_CF_READY | HS_FLAG_TX_POISONED);
        self.flags |= HS_FLAG_SERVER_APP_TX_ACTIVE;
        self.state = HsState::AwaitClientFinished;
    }

    #[inline]
    const fn needs_server_ccs(&self) -> bool {
        self.legacy_session_id_len > 0 && (self.flags & HS_FLAG_HRR_SENT) == 0
    }

    #[inline(never)]
    fn clear_pq_ct_in_buf(&mut self) {
        if (self.flags & HS_FLAG_PQ_CT_IN_BUF) != 0 {
            zeroize(&mut self.buf[..MLKEM768_CT_LEN]);
            self.flags &= !HS_FLAG_PQ_CT_IN_BUF;
        }
    }

    #[inline(never)]
    fn write_sh_and_ccs_prefix(&self, tx_out: &mut [u8]) -> usize {
        let sh_len = self.server_hello_wire_len();
        tx_out[..5].copy_from_slice(&[
            CT_HANDSHAKE,
            0x03,
            0x03,
            (sh_len >> 8) as u8,
            (sh_len & 0xff) as u8,
        ]);
        let mut tx_pos = 5;
        let mut hdr = [0u8; 92];
        let hdr_len = self.encode_server_hello_header(false, &mut hdr);
        tx_out[tx_pos..tx_pos + hdr_len].copy_from_slice(&hdr[..hdr_len]);
        tx_pos += hdr_len;
        if self.is_pq_hybrid() {
            tx_out[tx_pos..tx_pos + MLKEM768_CT_LEN]
                .copy_from_slice(&self.buf[..MLKEM768_CT_LEN]);
            tx_pos += MLKEM768_CT_LEN;
        }
        tx_out[tx_pos..tx_pos + 32].copy_from_slice(&self.server_pk);
        tx_pos += 32;
        if (self.flags & HS_FLAG_PSK_RESUMED) != 0 {
            tx_out[tx_pos..tx_pos + 6].copy_from_slice(&SERVER_PSK_EXT_INDEX_0);
            tx_pos += 6;
        }
        debug_assert_eq!(tx_pos, 5 + sh_len);
        if self.needs_server_ccs() {
            tx_out[tx_pos..tx_pos + 6].copy_from_slice(&[
                CT_CHANGE_CIPHER_SPEC,
                0x03,
                0x03,
                0x00,
                0x01,
                0x01,
            ]);
            tx_pos += 6;
        }
        tx_pos
    }

    fn cert_wire_len_checked(&self, config: &ServerConfig<'_>) -> Result<usize, TlsError> {
        if self.alpn != SelectedAlpn::AcmeTls1
            && let Some(prebaked) = config.prebaked_cert_msg
        {
            // `DIFF-5-05` / `REMOVE-03`: abort if cert chain rotated mid-handshake!
            if !ct_eq(prebaked.sha256(), &self.cert_hash) {
                return Err(TlsError::HandshakeFailure);
            }
            return Ok(prebaked.wire().len());
        }
        self.live_cert_wire_len(config)
    }

    #[cold]
    #[inline(never)]
    fn live_cert_wire_len(&self, config: &ServerConfig<'_>) -> Result<usize, TlsError> {
        let single_arr;
        let certs: &[&[u8]] = if self.alpn == SelectedAlpn::AcmeTls1 {
            let Some(acme) = config.acme_alpn_cert_der else {
                return Err(TlsError::HandshakeFailure);
            };
            single_arr = [acme];
            &single_arr
        } else {
            config.cert_chain
        };
        cert_chain_wire_len(certs)
    }

    fn write_ee_and_cert(
        &self,
        config: &ServerConfig<'_>,
        sym: &dyn SymCrypto,
        ee_buf: &[u8],
        include_cert: bool,
        out: &mut [u8],
        max_tls_len: usize,
    ) -> Result<usize, TlsError> {
        let ee_len = ee_buf.len();
        out[..ee_len].copy_from_slice(ee_buf);
        if !include_cert {
            return Ok(ee_len);
        }
        if self.alpn != SelectedAlpn::AcmeTls1
            && let Some(prebaked) = config.prebaked_cert_msg
        {
            let msg = prebaked.wire();
            out[ee_len..ee_len + msg.len()].copy_from_slice(msg);
            return Ok(ee_len + msg.len());
        }
        match self.emit_live_certificate_message(
            config,
            sym,
            &mut out[ee_len..],
            max_tls_len - ee_len,
        ) {
            Ok(cert_len) => Ok(ee_len + cert_len),
            Err(e) => {
                zeroize(&mut out[..ee_len]);
                Err(e)
            }
        }
    }

    #[inline(never)]
    fn write_cv_and_sf(
        &mut self,
        der: Option<&[u8]>,
        sym: &dyn SymCrypto,
        out: &mut [u8],
    ) -> usize {
        let mut pos = 0usize;
        if let Some(der_sig) = der {
            let der_len = der_sig.len();
            let cv_body_len = 4 + der_len;
            let cv_total = 4 + cv_body_len;
            out[0] = 0x0f; // CertificateVerify
            out[1] = 0;
            out[2] = (cv_body_len >> 8) as u8;
            out[3] = (cv_body_len & 0xff) as u8;
            out[4..6].copy_from_slice(&SIG_ECDSA_SECP256R1_SHA256.to_be_bytes());
            out[6..8].copy_from_slice(&(der_len as u16).to_be_bytes());
            out[8..8 + der_len].copy_from_slice(der_sig);
            self.transcript.update_with(&out[..cv_total], sym);
            pos = cv_total;
        }

        let th_cv = self.transcript.finalize_clone_with(sym);
        let mut verify_data = [0u8; 32];
        hmac_sha256_slices_into(sym, &self.server_sf_key, &[&th_cv], &mut verify_data);
        out[pos..pos + 4].copy_from_slice(&[0x14, 0x00, 0x00, 0x20]);
        out[pos + 4..pos + 36].copy_from_slice(&verify_data);
        zeroize(&mut verify_data);
        self.transcript.update_with(&out[pos..pos + 36], sym);
        pos += 36;

        // Derive application traffic secrets immediately from TranscriptHash(CH..SF) and cache
        // `th_sf` in `self.th_sh` (no longer needed after X25519 key derivation) for ClientFinished.
        let th_sf = self.transcript.finalize_clone_with(sym);
        self.th_sh = th_sf;
        self.derive_app_traffic_secrets(sym, &th_sf);
        pos
    }

    #[inline(never)]
    fn encrypt_server_hs_record(
        &mut self,
        sym: &dyn SymCrypto,
        tx_out: &mut [u8],
        tx_pos: usize,
        pt_len: usize,
    ) -> Result<usize, TlsError> {
        let pt_base = tx_pos + 5;
        let inner_len = pt_len + 1;
        let rec_len = inner_len + 16;
        let aad = [
            CT_APPLICATION_DATA,
            0x03,
            0x03,
            (rec_len >> 8) as u8,
            (rec_len & 0xff) as u8,
        ];
        tx_out[tx_pos..pt_base].copy_from_slice(&aad);
        tx_out[pt_base + pt_len] = CT_HANDSHAKE;

        // Guard against partial-TX nonce reuse / wrong-epoch alert emission before touching AEAD.
        self.flags |= HS_FLAG_TX_POISONED;
        let mut nonce = make_nonce(&self.s_hs_iv, self.server_hs_seq as u64);
        let enc_res = sym.aes128_gcm_encrypt_in_place(
            &self.s_hs_key,
            &nonce,
            &aad,
            &mut tx_out[pt_base..pt_base + inner_len],
        );
        zeroize(&mut nonce);
        match enc_res {
            Ok(tag) => {
                tx_out[pt_base + inner_len..pt_base + rec_len].copy_from_slice(&tag);
                self.server_hs_seq = self.server_hs_seq.saturating_add(1);
                Ok(pt_base + rec_len)
            }
            Err(e) => {
                // `DIFF-R10` / `DIFF-5-07`: never leave unencrypted plaintext in `tx_out` on error!
                zeroize(&mut tx_out[pt_base..pt_base + inner_len]);
                Err(e.into())
            }
        }
    }

    #[inline(never)]
    fn clear_server_hs_tx_secrets(&mut self) {
        let secrets: [&mut [u8]; 5] = [
            &mut self.s_hs_key,
            &mut self.s_hs_iv,
            &mut self.server_sf_key,
            &mut self.p256_sig,
            &mut self.cv_digest,
        ];
        for s in secrets {
            zeroize(s);
        }
    }

    /// Unified server flight emitter covering classic coalesced flights (`Full`),
    /// split Part 1 overlapping BIO P-256 (`EarlyCert`), and split Part 2 (`LateVerify`).
    #[inline(never)]
    fn emit_server_flight_part(
        &mut self,
        part: ServerFlightPart,
        config: &ServerConfig<'_>,
        sym: &dyn SymCrypto,
        tx_out: &mut [u8],
    ) -> Result<usize, TlsError> {
        let has_prefix = part != ServerFlightPart::LateVerify;
        let has_finish = part != ServerFlightPart::EarlyCert;
        let expected_seq = u8::from(!has_prefix);
        if self.server_hs_seq != expected_seq
            || (part == ServerFlightPart::LateVerify && self.p256_op != P256Op::Ready)
        {
            return Err(TlsError::CryptoFault);
        }

        let emit_cert =
            has_prefix && (part == ServerFlightPart::EarlyCert || self.p256_op == P256Op::Ready);
        let emit_cv = has_finish && self.p256_op == P256Op::Ready;

        let ee_wire = if has_prefix {
            encrypted_extensions_wire(self.alpn)
        } else {
            &[]
        };
        let ee_len = ee_wire.len();
        let cert_len = if emit_cert {
            self.cert_wire_len_checked(config)?
        } else {
            0
        };
        let mut der = [0u8; 72];
        let der_len = if emit_cv {
            ecdsa_raw64_to_der(&self.p256_sig, &mut der)
        } else {
            0
        };
        let cv_len = if emit_cv { 8 + der_len } else { 0 };
        let sf_len = if has_finish { 36 } else { 0 };

        let pt_len = ee_len
            .checked_add(cert_len)
            .and_then(|v| v.checked_add(cv_len + sf_len))
            .ok_or(TlsError::RecordOverflow)?;
        if pt_len > MAX_TLS_PLAINTEXT {
            return Err(TlsError::RecordOverflow);
        }
        let prefix_len = if has_prefix {
            5 + self.server_hello_wire_len() + if self.needs_server_ccs() { 6 } else { 0 }
        } else {
            0
        };
        let needed = prefix_len + 5 + pt_len + 1 + 16;
        // Validate `tx_out` capacity BEFORE mutating `transcript`, `server_hs_seq`, or secrets.
        if tx_out.len() < needed {
            return Err(TlsError::BufferTooSmall);
        }

        let tx_pos = if has_prefix {
            self.write_sh_and_ccs_prefix(tx_out)
        } else {
            0
        };
        let pt_base = tx_pos + 5;
        let mut written_pt = 0usize;
        if has_prefix {
            written_pt = self.write_ee_and_cert(
                config,
                sym,
                ee_wire,
                emit_cert,
                &mut tx_out[pt_base..pt_base + ee_len + cert_len],
                MAX_TLS_PLAINTEXT - cv_len - sf_len,
            )?;
        }
        if has_finish {
            let der_opt = if emit_cv {
                Some(&der[..der_len])
            } else {
                None
            };
            written_pt += self.write_cv_and_sf(
                der_opt,
                sym,
                &mut tx_out[pt_base + written_pt..pt_base + written_pt + cv_len + 36],
            );
        }
        debug_assert_eq!(written_pt, pt_len);

        let res = self.encrypt_server_hs_record(sym, tx_out, tx_pos, written_pt);
        if has_prefix {
            self.clear_pq_ct_in_buf();
        }
        if has_finish {
            self.clear_server_hs_tx_secrets();
        } else if res.is_ok() {
            // `HS_FLAG_TX_POISONED` intentionally remains set until Part 2 succeeds so a P-256
            // failure cannot emit a wrong-epoch plaintext alert after `ServerHello + EE || Cert`.
            self.flags |= HS_FLAG_EARLY_FLIGHT_SENT;
        }
        res
    }

    #[cold]
    #[inline(never)]
    fn emit_live_certificate_message(
        &self,
        config: &ServerConfig<'_>,
        sym: &dyn SymCrypto,
        out: &mut [u8],
        max_tls_len: usize,
    ) -> Result<usize, TlsError> {
        let cert_len = self.write_certificate_message(config, out, max_tls_len)?;
        // `DIFF-5-05` / `REMOVE-03`: abort if cert chain rotated mid-handshake!
        let live_hash = sym.sha256(&out[..cert_len]);
        if !ct_eq(&live_hash, &self.cert_hash) {
            zeroize(&mut out[..cert_len]);
            return Err(TlsError::HandshakeFailure);
        }
        Ok(cert_len)
    }

    #[inline(never)]
    fn derive_app_traffic_secrets(&mut self, sym: &dyn SymCrypto, th_sf: &[u8; 32]) {
        let master_prk = HkdfPrk::new(sym, &self.master_secret);
        let mut app_out = [[0u8; 32]; 2];
        master_prk.derive_secrets_batch_into(
            sym,
            &[(b"c ap traffic", th_sf), (b"s ap traffic", th_sf)],
            &mut app_out,
        );
        self.client_app_secret = app_out[0];
        self.server_app_secret = app_out[1];
        zeroize(&mut app_out[0]);
        zeroize(&mut app_out[1]);
    }

    #[inline(never)]
    fn process_client_finished_buffered(
        &mut self,
        config: &ServerConfig<'_>,
        sym: &mut dyn SymCrypto,
        scratch: &mut RecordScratch,
        tx_out: &mut [u8],
    ) -> Result<HandshakePoll, TlsError> {
        // `W2A-03` / `W2B-01`: copy ciphertext directly into `scratch.buf` + 16-byte stack `tag`
        // (eliminating the 4,096 B stack temporary on RV32IMAC).
        let rec_len = self.buf_len as usize;
        let hdr = self.rec_hdr;
        let mut tag = [0u8; 16];
        if rec_len >= 16 {
            let ct_len = rec_len - 16;
            scratch.buf[..ct_len].copy_from_slice(&self.buf[..ct_len]);
            tag.copy_from_slice(&self.buf[ct_len..rec_len]);
        }
        zeroize(&mut self.buf[..rec_len]);
        self.buf_len = 0;
        self.flags &= !HS_FLAG_CF_READY;
        self.decrypt_and_handle_hs_record_in_scratch(
            &hdr, rec_len, &tag, config, sym, scratch, tx_out,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn decrypt_and_handle_hs_record_in_scratch(
        &mut self,
        hdr: &[u8; 5],
        rec_len: usize,
        tag: &[u8; 16],
        config: &ServerConfig<'_>,
        sym: &mut dyn SymCrypto,
        scratch: &mut RecordScratch,
        tx_out: &mut [u8],
    ) -> Result<HandshakePoll, TlsError> {
        let rec_type = hdr[0];
        let skip_early = (self.flags & HS_FLAG_SKIP_EARLY_DATA) != 0;

        // `DIFF-R05` / `DIFF-R06`: AEAD-first verification for all records (including `< 16`, `== 16`,
        // plaintext alerts, malformed CCS, and wrong outer record types).
        if rec_len < 16 {
            if skip_early && rec_type == CT_APPLICATION_DATA {
                return self.account_skipped_early_data(rec_len);
            }
            return Err(TlsError::BadRecordMac);
        }

        let ct_len = rec_len - 16;
        if self.client_hs_seq == u32::MAX {
            zeroize(&mut scratch.buf[..ct_len]);
            return Err(TlsError::SequenceOverflow);
        }

        if let Err(e) = aead_decrypt_in_place(
            sym,
            &self.c_hs_key,
            &self.c_hs_iv,
            self.client_hs_seq as u64,
            hdr,
            &mut scratch.buf[..ct_len],
            tag,
        ) {
            if e == CryptoError::AuthFailed && skip_early && rec_type == CT_APPLICATION_DATA {
                return self.account_skipped_early_data(rec_len);
            }
            return Err(e.into());
        }

        // First authentic handshake-epoch record ends rejected 0-RTT skipping (`tls_record.cc:195`).
        self.flags &= !HS_FLAG_SKIP_EARLY_DATA;
        self.client_hs_seq += 1;

        let res: Result<HandshakePoll, TlsError> = 'hs: {
            let (inner_type, pt_len) =
                match unwrap_tls13_inner_plaintext(rec_type, &scratch.buf[..ct_len]) {
                    Ok(v) => v,
                    Err(e) => break 'hs Err(e),
                };

            match inner_type {
                CT_HANDSHAKE => {
                    // RFC 8446 §5.1 forbids 0-byte handshake fragments (`DIFF-R07` #4).
                    if pt_len == 0 {
                        break 'hs Err(TlsError::UnexpectedMessage);
                    }
                    // First byte of (possibly fragmented) ClientFinished MUST be Finished (0x14).
                    let msg_type = if self.cf_len > 0 {
                        self.cf_buf[0]
                    } else {
                        scratch.buf[0]
                    };
                    if msg_type != 0x14 {
                        break 'hs Err(TlsError::UnexpectedMessage);
                    }

                    let cur = self.cf_len as usize;
                    if cur + pt_len > 36 {
                        break 'hs self.classify_cf_overflow(cur, pt_len, &scratch.buf[..pt_len]);
                    }

                    self.cf_buf[cur..cur + pt_len].copy_from_slice(&scratch.buf[..pt_len]);
                    self.cf_len = (cur + pt_len) as u8;

                    if self.cf_len < 4 {
                        break 'hs Ok(HandshakePoll::NeedInput);
                    }
                    let body_len = ((self.cf_buf[1] as usize) << 16)
                        | ((self.cf_buf[2] as usize) << 8)
                        | (self.cf_buf[3] as usize);
                    if body_len != 32 {
                        break 'hs self.classify_cf_bad_len(body_len);
                    }
                    if self.cf_len < 36 {
                        break 'hs Ok(HandshakePoll::NeedInput);
                    }

                    // Complete 36-byte ClientFinished assembled! Verify MAC in constant time
                    // using cached `th_sf` (stored in `self.th_sh`) and cached `client_cf_key`.
                    let mut expected = [0u8; 32];
                    hmac_sha256_slices_into(sym, &self.client_cf_key, &[&self.th_sh], &mut expected);
                    let mac_ok = ct_eq(&self.cf_buf[4..36], &expected);
                    zeroize(&mut expected);
                    if !mac_ok {
                        break 'hs Err(TlsError::DecryptError);
                    }

                    let mut conn = EstablishedConn::new(
                        sym,
                        &self.client_app_secret,
                        &self.server_app_secret,
                        self.alpn,
                        (self.flags & HS_FLAG_PSK_RESUMED) != 0,
                        self.is_pq_hybrid(),
                    );

                    // Emit stateless NewSessionTicket ONLY on FULL handshakes when client offered
                    // `psk_dhe_ke` (`BSSL-DIFF-1-07` / `BSSL-DIFF-4` DIFF-02), clock is synced,
                    // lifetime > 0, invocation cap not exceeded, and ALPN != `acme-tls/1`.
                    let written = if (self.flags & HS_FLAG_PSK_RESUMED) == 0
                        && (self.flags & HS_FLAG_ACCEPT_PSK_DHE) != 0
                        && self.alpn != SelectedAlpn::AcmeTls1
                        && config.now_unix_secs > 0
                        && config.ticket_lifetime_secs > 0
                        && config.ticket_issued_count < MAX_TICKETS_PER_KEY
                        && let Some(ticket_key) = config.ticket_key
                    {
                        match self.emit_new_session_ticket(
                            ticket_key, config, &mut conn, sym, tx_out,
                        ) {
                            Ok(n) => n,
                            Err(e) => break 'hs Err(e),
                        }
                    } else {
                        0
                    };

                    self.state = HsState::Done;
                    self.flags &= !HS_FLAG_CAN_SEND_ALERT;
                    self.clear_secrets();
                    Ok(HandshakePoll::Complete { conn, written })
                }
                CT_ALERT => self.handle_hs_alert(pt_len, &scratch.buf[..pt_len]),
                _ => Err(TlsError::UnexpectedMessage),
            }
        };

        // `DIFF-R10` / `DIFF-5-07`: ALWAYS scrub shared RecordScratch on every exit path!
        zeroize(&mut scratch.buf[..ct_len]);
        res
    }

    #[cold]
    #[inline(never)]
    fn handle_hs_alert(&mut self, pt_len: usize, pt: &[u8]) -> Result<HandshakePoll, TlsError> {
        if pt_len != 2 {
            return Err(TlsError::DecodeError);
        }
        match classify_tls13_alert(pt[0], pt[1], &mut self.warning_alerts_rx) {
            AlertAction::CloseNotify => Err(TlsError::PeerAlert(1, 0)),
            AlertAction::DiscardWarning => Ok(HandshakePoll::NeedInput),
            AlertAction::Fatal(e) => Err(e),
        }
    }

    #[cold]
    #[inline(never)]
    fn classify_cf_overflow(
        &mut self,
        cur: usize,
        pt_len: usize,
        pt: &[u8],
    ) -> Result<HandshakePoll, TlsError> {
        // Fill up to 4-byte header to distinguish excess trailing data after valid
        // 36-byte Finished (`UnexpectedMessage`, `REMOVE-11` / `DIFF-R07`) vs wrong
        // verify_data length (`DecryptError` 51).
        if cur < 4 {
            let need_hdr = (4 - cur).min(pt_len);
            self.cf_buf[cur..cur + need_hdr].copy_from_slice(&pt[..need_hdr]);
        }
        let body_len = ((self.cf_buf[1] as usize) << 16)
            | ((self.cf_buf[2] as usize) << 8)
            | (self.cf_buf[3] as usize);
        if body_len == 32 {
            Err(TlsError::UnexpectedMessage)
        } else {
            Err(TlsError::DecryptError)
        }
    }

    #[cold]
    #[inline(never)]
    fn classify_cf_bad_len(&self, body_len: usize) -> Result<HandshakePoll, TlsError> {
        if (self.cf_len as usize) > 4 + body_len {
            return Err(TlsError::UnexpectedMessage);
        }
        if (self.cf_len as usize) == 4 + body_len || 4 + body_len > 36 {
            return Err(TlsError::DecryptError);
        }
        Ok(HandshakePoll::NeedInput)
    }

    #[inline(never)]
    fn emit_new_session_ticket(
        &mut self,
        ticket_key: &TicketKey,
        config: &ServerConfig<'_>,
        conn: &mut EstablishedConn,
        sym: &mut dyn SymCrypto,
        tx_out: &mut [u8],
    ) -> Result<usize, TlsError> {
        self.transcript.update_with(&self.cf_buf[..36], sym);
        let th_cf = self.transcript.finalize_clone_with(sym);
        let mut rms = [0u8; 32];
        hkdf_expand_label_into(sym, &self.master_secret, b"res master", &th_cf, &mut rms);
        let mut nst_msg = [0u8; NST_MSG_LEN];
        let build_res = build_new_session_ticket(
            sym,
            ticket_key,
            config,
            &rms,
            self.alpn,
            &mut nst_msg,
        );
        zeroize(&mut rms);
        if let Err(e) = build_res {
            zeroize(&mut nst_msg);
            return Err(e);
        }
        // `W2B-03`: always scrub `nst_msg` before returning and poison TX if
        // `encrypt_inner` fails with a crypto/sequence fault so `poison_on_error`
        // never reuses `(server_app_secret, seq = 0)` for a fatal alert.
        let enc_res = conn.encrypt_inner(CT_HANDSHAKE, &nst_msg, tx_out, sym, false);
        zeroize(&mut nst_msg);
        match enc_res {
            Ok(n) => Ok(n),
            Err(e) => {
                if !matches!(e, TlsError::BufferTooSmall | TlsError::CryptoBusy) {
                    self.flags |= HS_FLAG_TX_POISONED;
                }
                Err(e)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn account_skipped_early_data(&mut self, rec_len: usize) -> Result<HandshakePoll, TlsError> {
        let added = rec_len.saturating_add(5);
        let total = (self.early_data_skipped as usize).saturating_add(added);
        if total > MAX_EARLY_DATA_SKIPPED as usize {
            return Err(TlsError::UnexpectedMessage);
        }
        self.early_data_skipped = total as u16;
        Ok(HandshakePoll::NeedInput)
    }

    #[inline]
    const fn server_hello_key_share_len(&self) -> usize {
        if self.is_pq_hybrid() {
            X25519MLKEM768_SERVER_SHARE_LEN
        } else {
            32
        }
    }

    #[inline]
    const fn server_hello_wire_len(&self) -> usize {
        let sid_len = self.legacy_session_id_len as usize;
        let has_psk = (self.flags & HS_FLAG_PSK_RESUMED) != 0;
        let ext_len = 6 + (8 + self.server_hello_key_share_len()) + if has_psk { 6 } else { 0 };
        let body_len = 2 + 32 + 1 + sid_len + 2 + 1 + 2 + ext_len;
        4 + body_len
    }

    /// Unified `ServerHello` / `HelloRetryRequest` header encoder (`<= 90 B`, zero bounds checks).
    /// When `is_hrr == true`, emits the complete HRR message; when `false`, emits the `ServerHello`
    /// prefix up through the `key_exchange` length field.
    #[inline(never)]
    fn encode_server_hello_header(&self, is_hrr: bool, out: &mut [u8; 92]) -> usize {
        let sid_len = (self.legacy_session_id_len as usize).min(32);
        let share_len = self.server_hello_key_share_len();
        let has_psk = (self.flags & HS_FLAG_PSK_RESUMED) != 0;
        let ext_len = if is_hrr {
            12
        } else {
            6 + (8 + share_len) + if has_psk { 6 } else { 0 }
        };
        let body_len = 2 + 32 + 1 + sid_len + 2 + 1 + 2 + ext_len;

        out[0] = 0x02; // ServerHello / HRR
        out[1] = 0;
        out[2] = (body_len >> 8) as u8;
        out[3] = (body_len & 0xff) as u8;
        out[4] = 0x03;
        out[5] = 0x03;
        let random = if is_hrr {
            &HRR_RANDOM
        } else {
            &self.server_random
        };
        out[6..38].copy_from_slice(random);
        out[38] = sid_len as u8;
        out[39..39 + sid_len].copy_from_slice(&self.legacy_session_id[..sid_len]);
        let mut p = 39 + sid_len;
        let group = self.negotiated_group().to_be_bytes();
        let ks_ext_len = if is_hrr {
            2u16
        } else {
            (4 + share_len) as u16
        }
        .to_be_bytes();
        let tail: [u8; 17] = [
            (TLS_AES_128_GCM_SHA256 >> 8) as u8,
            (TLS_AES_128_GCM_SHA256 & 0xff) as u8,
            0x00, // legacy_compression_method
            (ext_len >> 8) as u8,
            (ext_len & 0xff) as u8,
            // supported_versions = TLS 1.3
            (EXT_SUPPORTED_VERSIONS >> 8) as u8,
            (EXT_SUPPORTED_VERSIONS & 0xff) as u8,
            0x00,
            0x02,
            (TLS_VERSION_1_3 >> 8) as u8,
            (TLS_VERSION_1_3 & 0xff) as u8,
            // key_share header (group; for SH, key_exchange length follows)
            (EXT_KEY_SHARE >> 8) as u8,
            (EXT_KEY_SHARE & 0xff) as u8,
            ks_ext_len[0],
            ks_ext_len[1],
            group[0],
            group[1],
        ];
        out[p..p + 17].copy_from_slice(&tail);
        p += 17;
        if !is_hrr {
            out[p..p + 2].copy_from_slice(&(share_len as u16).to_be_bytes());
            p += 2;
        }
        p
    }

    /// Stream `ServerHello` into `self.transcript` without a 1.2 KiB stack temporary.
    #[inline(never)]
    fn hash_server_hello_into_transcript(&mut self, sym: &dyn SymCrypto) {
        let mut prefix = [0u8; 92];
        let p = self.encode_server_hello_header(false, &mut prefix);
        self.transcript.update_with(&prefix[..p], sym);
        if self.is_pq_hybrid() {
            self.transcript
                .update_with(&self.buf[..MLKEM768_CT_LEN], sym);
        }
        self.transcript.update_with(&self.server_pk, sym);
        if (self.flags & HS_FLAG_PSK_RESUMED) != 0 {
            self.transcript.update_with(&SERVER_PSK_EXT_INDEX_0, sym);
        }
    }

    #[cold]
    #[inline(never)]
    fn write_certificate_message(
        &self,
        config: &ServerConfig<'_>,
        out: &mut [u8],
        max_tls_len: usize,
    ) -> Result<usize, TlsError> {
        let single_arr;
        let certs: &[&[u8]] = if self.alpn == SelectedAlpn::AcmeTls1 {
            // RFC 8737: never fall back to the primary server certificate chain if the
            // ACME TLS-ALPN-01 validation cert was cleared mid-handshake.
            let Some(acme) = config.acme_alpn_cert_der else {
                return Err(TlsError::HandshakeFailure);
            };
            single_arr = [acme];
            &single_arr
        } else {
            config.cert_chain
        };
        let total = cert_chain_wire_len(certs)?;
        if total > max_tls_len {
            return Err(TlsError::RecordOverflow);
        }
        if out.len() < total {
            return Err(TlsError::BufferTooSmall);
        }
        let body_len = total - 4;
        let entries_len = total - 8;
        out[0] = 0x0b;
        out[1] = ((body_len >> 16) & 0xff) as u8;
        out[2] = ((body_len >> 8) & 0xff) as u8;
        out[3] = (body_len & 0xff) as u8;
        out[4] = 0x00;
        out[5] = ((entries_len >> 16) & 0xff) as u8;
        out[6] = ((entries_len >> 8) & 0xff) as u8;
        out[7] = (entries_len & 0xff) as u8;
        let mut p = 8usize;
        for cert in certs {
            let clen = cert.len();
            out[p] = ((clen >> 16) & 0xff) as u8;
            out[p + 1] = ((clen >> 8) & 0xff) as u8;
            out[p + 2] = (clen & 0xff) as u8;
            p += 3;
            out[p..p + clen].copy_from_slice(cert);
            p += clen;
            out[p] = 0;
            out[p + 1] = 0;
            p += 2;
        }
        Ok(p)
    }

    #[inline(never)]
    fn clear_secrets_keep_alert_tx(&mut self) {
        self.clear_pq_ct_in_buf();
        if self.buf_len > 0 {
            let n = (self.buf_len as usize).min(MAX_HANDSHAKE_BUF);
            zeroize(&mut self.buf[..n]);
            self.buf_len = 0;
        }
        self.transcript.zeroize();
        let secrets: [&mut [u8]; 15] = [
            &mut self.th_sh,
            &mut self.early_secret,
            &mut self.master_secret,
            &mut self.client_cf_key,
            &mut self.server_sf_key,
            &mut self.s_hs_key,
            &mut self.s_hs_iv,
            &mut self.c_hs_key,
            &mut self.c_hs_iv,
            &mut self.client_app_secret,
            &mut self.cert_hash,
            &mut self.pq_mlkem_ss,
            &mut self.cv_digest,
            &mut self.p256_sig,
            &mut self.cf_buf,
        ];
        for s in secrets {
            zeroize(s);
        }
        if (self.flags & HS_FLAG_SERVER_APP_TX_ACTIVE) == 0 {
            zeroize(&mut self.server_app_secret);
        }
    }

    #[inline(never)]
    fn clear_secrets(&mut self) {
        self.clear_secrets_keep_alert_tx();
        zeroize(&mut self.server_app_secret);
    }
}

impl Default for HandshakeSlot {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for HandshakeSlot {
    fn drop(&mut self) {
        self.clear_secrets();
    }
}

#[inline]
fn extract_x25519_share(ks: &[u8]) -> Result<&[u8; 32], TlsError> {
    ks.try_into().map_err(|_| TlsError::IllegalParameter)
}

#[inline]
fn validate_pq_share(off: usize, len: usize) -> Result<usize, TlsError> {
    if len != X25519MLKEM768_CLIENT_SHARE_LEN {
        return Err(TlsError::IllegalParameter);
    }
    Ok(off)
}

/// Cold-split post-HRR `ClientHello2` validator, group selector, and pinned-PSK binder verifier.
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn resolve_hrr_ch2<'a>(
    ch_buf: &[u8],
    parsed: &ParsedClientHello<'a>,
    alpn: SelectedAlpn,
    has_mlkem: bool,
    expected_sid: &[u8],
    expected_alpn: SelectedAlpn,
    flags: &mut u16,
    transcript: &Sha256,
    early_secret: &mut [u8; 32],
    cert_hash: &mut [u8; 32],
    sym: &dyn SymCrypto,
) -> Result<(GroupDecision<'a>, bool), TlsError> {
    if parsed.legacy_session_id != expected_sid || alpn != expected_alpn {
        return Err(TlsError::IllegalParameter);
    }
    if parsed.psk_offer_count > 0 && !parsed.has_psk_key_exchange_modes {
        return Err(TlsError::MissingExtension);
    }
    if parsed.psk_dhe_ke {
        *flags |= HS_FLAG_ACCEPT_PSK_DHE;
    } else {
        *flags &= !HS_FLAG_ACCEPT_PSK_DHE;
    }
    if !parsed.has_supported_groups || !parsed.has_key_share {
        return Err(TlsError::MissingExtension);
    }
    if parsed.key_share_count != 1 {
        return Err(TlsError::IllegalParameter);
    }
    let decision = if (*flags & HS_FLAG_PQ_MLKEM768) != 0 {
        if !has_mlkem {
            return Err(TlsError::CryptoFault);
        }
        if !parsed.supports_x25519mlkem768 {
            return Err(TlsError::IllegalParameter);
        }
        let Some((off, len)) = parsed.x25519mlkem768_share_range else {
            return Err(TlsError::IllegalParameter);
        };
        GroupDecision::ReadyPq {
            ek_off: validate_pq_share(off, len)?,
        }
    } else {
        if !parsed.has_supported_x25519 {
            return Err(TlsError::HandshakeFailure);
        }
        let Some(ks) = parsed.x25519_key_share else {
            return Err(TlsError::IllegalParameter);
        };
        GroupDecision::ReadyX25519(extract_x25519_share(ks)?)
    };

    let resumed_now = if (*flags & HS_FLAG_PSK_RESUMED) != 0 {
        // `W2A-01` / `W2B-04`: BoringSSL `tls13_server.cc:978-984` & `extensions.cc:2166-2223`:
        // If CH1 selected a PSK, CH2 MUST offer the exact same PSK identity (verified via
        // SHA-256 hash pinned in `cert_hash`) and verify CH2's binder directly against
        // the pinned `early_secret` without re-calling `try_open_ticket()`.
        if parsed.psk_offer_count == 0 {
            return Err(TlsError::MissingExtension);
        }
        let Some(offer) = parsed.psk_offer_0 else {
            return Err(TlsError::IllegalParameter);
        };
        if !parsed.psk_dhe_ke {
            return Err(TlsError::IllegalParameter);
        }
        let mut id_hash = sym.sha256(offer.identity);
        let id_matches = ct_eq(&id_hash, cert_hash);
        zeroize(&mut id_hash);
        if !id_matches {
            return Err(TlsError::IllegalParameter);
        }

        // Truncated transcript hash: `SHA256(message_hash || HRR || CH2[..psk_binders_offset])`.
        let mut trunc_hash = transcript.clone();
        trunc_hash.update_with(&ch_buf[..parsed.psk_binders_offset], sym);
        let trunc_digest = trunc_hash.finalize_with(sym);

        let mut derived = [0u8; 32];
        if !verify_psk_binder_and_maybe_derive(
            sym,
            early_secret,
            &trunc_digest,
            offer.binder,
            true,
            &mut derived,
        ) {
            return Err(TlsError::DecryptError);
        }
        *early_secret = derived;
        zeroize(&mut derived);
        zeroize(cert_hash);
        true
    } else {
        false
    };
    // After CH2 is received, any early data before CH2 has already ended.
    *flags &= !HS_FLAG_SKIP_EARLY_DATA;
    Ok((decision, resumed_now))
}

/// Compute the exact RFC 8446 §4.4.2 wire length of a `Certificate` handshake message for
/// `certs`, validating non-empty chain and `1..=0x00ff_ffff` per-entry bounds (`Neon #34 Rank 6`).
#[inline(never)]
fn cert_chain_wire_len(certs: &[&[u8]]) -> Result<usize, TlsError> {
    if certs.is_empty() {
        return Err(TlsError::CryptoFault);
    }
    let mut total = 8usize;
    for cert in certs {
        // `DIFF-5-09` / `REMOVE-03`: RFC 8446 §4.4.2 forbids 0-length cert_data entries.
        if cert.is_empty() || cert.len() > 0x00ff_ffff {
            return Err(TlsError::CryptoFault);
        }
        total = total
            .checked_add(3)
            .and_then(|v| v.checked_add(cert.len()))
            .and_then(|v| v.checked_add(2))
            .ok_or(TlsError::RecordOverflow)?;
    }
    Ok(total)
}

#[inline]
fn is_all_zero_ct(buf: &[u8; 32]) -> bool {
    bool::from(buf.ct_eq(&[0u8; 32]))
}

#[inline(never)]
fn derive_hs_traffic_and_finished(
    sym: &dyn SymCrypto,
    hs_secret: &[u8; 32],
    out_key: &mut [u8; 16],
    out_iv: &mut [u8; 12],
    out_fin_key: &mut [u8; 32],
) {
    let prk = HkdfPrk::new(sym, hs_secret);
    prk.traffic_keys_and_finished_into(sym, out_key, out_iv, out_fin_key);
}

#[inline(never)]
fn verify_psk_binder_and_maybe_derive(
    sym: &dyn SymCrypto,
    early_secret: &[u8; 32],
    trunc_digest: &[u8; 32],
    binder: &[u8],
    derive_early: bool,
    out_derived: &mut [u8; 32],
) -> bool {
    let early_prk = HkdfPrk::new(sym, early_secret);
    let mut binder_key = [0u8; 32];
    let mut derived_tmp = [0u8; 32];
    let hw_batched = derive_early && matches!(early_prk, HkdfPrk::Hw(_));
    if hw_batched {
        let mut batch_out = [[0u8; 32]; 2];
        early_prk.derive_secrets_batch_into(
            sym,
            &[(b"res binder", &EMPTY_SHA256), (b"derived", &EMPTY_SHA256)],
            &mut batch_out,
        );
        binder_key = batch_out[0];
        derived_tmp = batch_out[1];
        zeroize(&mut batch_out[0]);
        zeroize(&mut batch_out[1]);
    } else {
        early_prk.expand_label_into(sym, b"res binder", &EMPTY_SHA256, &mut binder_key);
    }
    let mut fin_key = [0u8; 32];
    hkdf_expand_label_into(sym, &binder_key, b"finished", b"", &mut fin_key);
    let mut expected = [0u8; 32];
    hmac_sha256_slices_into(sym, &fin_key, &[trunc_digest], &mut expected);
    zeroize(&mut binder_key);
    zeroize(&mut fin_key);

    let binder_ok = ct_eq(binder, &expected);
    zeroize(&mut expected);
    if binder_ok && derive_early {
        if hw_batched {
            *out_derived = derived_tmp;
        } else {
            early_prk.expand_label_into(sym, b"derived", &EMPTY_SHA256, out_derived);
        }
    }
    zeroize(&mut derived_tmp);
    binder_ok
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn try_resume_psk_ch1(
    ch_buf: &[u8],
    alpn: SelectedAlpn,
    config: &ServerConfig<'_>,
    offer: crate::parse::PskOffer<'_>,
    psk_binders_offset: usize,
    has_x25519_share: bool,
    early_secret: &mut [u8; 32],
    cert_hash: &mut [u8; 32],
    sym: &dyn SymCrypto,
) -> Result<bool, TlsError> {
    let mut psk = [0u8; 32];
    if !try_open_ticket(sym, config, alpn, offer.identity, &mut psk) {
        return Ok(false);
    }
    let mut early = [0u8; 32];
    hmac_sha256_slices_into(sym, &[0u8; 32], &[&psk], &mut early);
    zeroize(&mut psk);

    // Truncated transcript hash: `SHA256(CH1[..psk_binders_offset])`.
    let trunc_digest = sym.sha256(&ch_buf[..psk_binders_offset]);

    let mut derived = [0u8; 32];
    if !verify_psk_binder_and_maybe_derive(
        sym,
        &early,
        &trunc_digest,
        offer.binder,
        has_x25519_share,
        &mut derived,
    ) {
        zeroize(&mut early);
        return Err(TlsError::DecryptError);
    }

    // Write directly into `early_secret` (no intermediate `Copy` tuple, `DIFF-08`):
    // - If HRR will follow (`!has_x25519_share`), keep raw `early` for CH2 binder
    //   and pin `SHA-256(offer.identity)` in `cert_hash`.
    // - Otherwise store precomputed `Derive-Secret(early, "derived", Hash(""))`.
    if has_x25519_share {
        *early_secret = derived;
        zeroize(&mut derived);
    } else {
        *early_secret = early;
        *cert_hash = sym.sha256(offer.identity);
    }
    zeroize(&mut early);
    Ok(true)
}

/// Constant-time check for all RFC 7748 Curve25519 low-order u-coordinates (`DIFF-5-08`).
#[inline(never)]
fn is_low_order_x25519_ct(pk: &[u8; 32]) -> bool {
    let mut masked = *pk;
    masked[31] &= 0x7f;
    let mut hit = 0u8;
    for bad in &X25519_LOW_ORDER_POINTS {
        hit |= masked.ct_eq(bad).unwrap_u8();
    }
    hit != 0
}

/// Branchless constant-time FIPS 203 §7.2 ML-KEM-768 encapsulation-key modulus check
/// (`Neon #19 LOW-01`): all 768 packed 12-bit coefficients in `ek[..1152]` (384 triplets)
/// must satisfy `< 3329` (`<= 3328`).
#[inline(never)]
fn is_valid_mlkem768_ek_ct(ek: &[u8; MLKEM768_EK_LEN]) -> bool {
    let mut bad = 0u32;
    for chunk in ek[..1152].chunks_exact(3) {
        let c0 = (chunk[0] as u32) | (((chunk[1] & 0x0f) as u32) << 8);
        let c1 = ((chunk[1] >> 4) as u32) | ((chunk[2] as u32) << 4);
        bad |= 3328u32.wrapping_sub(c0);
        bad |= 3328u32.wrapping_sub(c1);
    }
    (bad >> 31) == 0
}

/// Constant-time check that big-endian 32-byte scalar satisfies `1 <= x < P256_ORDER` (`DIFF-5-09`).
#[inline(never)]
fn is_valid_p256_scalar(be: &[u8; 32]) -> bool {
    let is_zero = be.ct_eq(&[0u8; 32]).unwrap_u8();
    let mut borrow = 0u16;
    let mut i = 32usize;
    while i > 0 {
        i -= 1;
        let diff = (be[i] as u16).wrapping_sub(P256_ORDER[i] as u16).wrapping_sub(borrow);
        borrow = (diff >> 15) & 1;
    }
    // `borrow == 1` iff `be < P256_ORDER`.
    is_zero == 0 && borrow == 1
}

/// Derive a per-ticket 16-byte AES-128-GCM subkey and 20-byte AAD from `(ticket_key, salt12)`
/// so every ticket uses an independent AES-GCM key and GHASH subkey (`BSSL-DIFF-4` DIFF-03).
#[inline(never)]
fn derive_ticket_subkey_and_aad(
    sym: &dyn SymCrypto,
    ticket_key: &TicketKey,
    salt: &[u8; 12],
    out_subkey: &mut [u8; 16],
    out_aad: &mut [u8; 20],
) {
    out_aad[..16].copy_from_slice(TICKET_AAD_PREFIX);
    out_aad[16..20].copy_from_slice(&ticket_key.id);
    let mut mac = [0u8; 32];
    hmac_sha256_slices_into(sym, &ticket_key.key, &[salt], &mut mac);
    out_subkey.copy_from_slice(&mac[..16]);
    zeroize(&mut mac);
}

#[inline(never)]
fn build_new_session_ticket(
    sym: &mut dyn SymCrypto,
    ticket_key: &TicketKey,
    config: &ServerConfig<'_>,
    resumption_master_secret: &[u8; 32],
    alpn: SelectedAlpn,
    out: &mut [u8; NST_MSG_LEN],
) -> Result<(), TlsError> {
    if alpn == SelectedAlpn::AcmeTls1 {
        return Err(TlsError::UnexpectedMessage);
    }
    let mut rnd = [0u8; 24];
    sym.fill_random(&mut rnd)?;
    let age_add = u32::from_be_bytes([rnd[0], rnd[1], rnd[2], rnd[3]]);
    let mut tkt_nonce = [0u8; 8];
    tkt_nonce.copy_from_slice(&rnd[4..12]);
    let mut salt_nonce = [0u8; 12];
    salt_nonce.copy_from_slice(&rnd[12..24]);
    zeroize(&mut rnd);

    // RFC 8446 §4.6.1: clamp ticket_lifetime to <= 604,800 seconds (7 days).
    let lifetime = config.ticket_lifetime_secs.min(MAX_TICKET_LIFETIME_SECS);

    let mut pt = [0u8; TICKET_PT_LEN];
    pt[0] = 2; // ticket format v2
    pt[1] = alpn as u8;
    pt[2..4].copy_from_slice(&TLS_AES_128_GCM_SHA256.to_be_bytes());
    pt[4..8].copy_from_slice(&lifetime.to_be_bytes());
    pt[8..16].copy_from_slice(&config.now_unix_secs.to_be_bytes());
    hkdf_expand_label_into(
        sym,
        resumption_master_secret,
        b"resumption",
        &tkt_nonce,
        &mut pt[16..48],
    );

    let mut aad = [0u8; 20];
    let mut subkey = [0u8; 16];
    derive_ticket_subkey_and_aad(sym, ticket_key, &salt_nonce, &mut subkey, &mut aad);
    let tag_res = sym.aes128_gcm_encrypt_in_place(&subkey, &salt_nonce, &aad, &mut pt);
    zeroize(&mut subkey);
    let Ok(tag) = tag_res else {
        zeroize(&mut pt);
        zeroize(&mut salt_nonce);
        zeroize(&mut tkt_nonce);
        return Err(tag_res.unwrap_err().into());
    };

    // Handshake header: NewSessionTicket (0x04), body len = NST_MSG_LEN - 4 (101).
    let body_len = (NST_MSG_LEN - 4) as u8;
    out[0..4].copy_from_slice(&[0x04, 0x00, 0x00, body_len]);
    out[4..8].copy_from_slice(&lifetime.to_be_bytes());
    out[8..12].copy_from_slice(&age_add.to_be_bytes());
    out[12] = 8;
    out[13..21].copy_from_slice(&tkt_nonce);
    out[21..23].copy_from_slice(&(TICKET_WIRE_LEN as u16).to_be_bytes());
    out[23..27].copy_from_slice(&ticket_key.id);
    out[27..39].copy_from_slice(&salt_nonce);
    out[39..87].copy_from_slice(&pt);
    out[87..103].copy_from_slice(&tag);
    out[103..105].copy_from_slice(&[0x00, 0x00]); // empty extensions
    zeroize(&mut pt);
    zeroize(&mut salt_nonce);
    zeroize(&mut tkt_nonce);
    Ok(())
}

#[inline(never)]
fn try_open_ticket(
    sym: &dyn SymCrypto,
    config: &ServerConfig<'_>,
    expected_alpn: SelectedAlpn,
    identity: &[u8],
    out_psk: &mut [u8; 32],
) -> bool {
    let effective_lifetime = config.ticket_lifetime_secs.min(MAX_TICKET_LIFETIME_SECS);
    if config.now_unix_secs == 0
        || effective_lifetime == 0
        || expected_alpn == SelectedAlpn::AcmeTls1
        || identity.len() != TICKET_WIRE_LEN
    {
        return false;
    }

    let wire_id = &identity[..4];
    let selected_key = if let Some(cur) = config.ticket_key
        && ct_eq(wire_id, &cur.id)
    {
        cur
    } else if let Some(prev) = config.prev_ticket_key
        && ct_eq(wire_id, &prev.id)
    {
        prev
    } else {
        return false;
    };

    let mut salt_nonce = [0u8; 12];
    salt_nonce.copy_from_slice(&identity[4..16]);
    let mut pt = [0u8; TICKET_PT_LEN];
    pt.copy_from_slice(&identity[16..16 + TICKET_PT_LEN]);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&identity[16 + TICKET_PT_LEN..TICKET_WIRE_LEN]);

    let mut aad = [0u8; 20];
    let mut subkey = [0u8; 16];
    derive_ticket_subkey_and_aad(sym, selected_key, &salt_nonce, &mut subkey, &mut aad);
    let ok = 'open: {
        if aead_decrypt_in_place(sym, &subkey, &salt_nonce, 0, &aad, &mut pt, &tag).is_err() {
            break 'open false;
        }
        // Validate ticket version, ALPN binding (never AcmeTls1), cipher suite, and lifetime.
        if pt[0] != 2 {
            break 'open false;
        }
        let tkt_alpn = pt[1];
        if tkt_alpn == SelectedAlpn::AcmeTls1 as u8
            || tkt_alpn > 1
            || tkt_alpn != expected_alpn as u8
        {
            break 'open false;
        }
        if pt[2..4] != TLS_AES_128_GCM_SHA256.to_be_bytes() {
            break 'open false;
        }
        let issued_lifetime = u32::from_be_bytes([pt[4], pt[5], pt[6], pt[7]]);
        if issued_lifetime == 0 || issued_lifetime > MAX_TICKET_LIFETIME_SECS {
            break 'open false;
        }
        let issued_at = u64::from_be_bytes([
            pt[8], pt[9], pt[10], pt[11], pt[12], pt[13], pt[14], pt[15],
        ]);
        let max_age = issued_lifetime.min(effective_lifetime) as u64;
        // `BSSL-DIFF-4` DIFF-06: strict `>=` matches BoringSSL `ssl_session.cc:492`.
        if issued_at == 0
            || issued_at > config.now_unix_secs
            || config.now_unix_secs - issued_at >= max_age
        {
            break 'open false;
        }
        out_psk.copy_from_slice(&pt[16..48]);
        true
    };

    zeroize(&mut subkey);
    zeroize(&mut pt);
    zeroize(&mut salt_nonce);
    ok
}

#[cfg(test)]
mod tests {
    use super::*;

    struct DummySym;

    impl SymCrypto for DummySym {
        fn sha256(&self, data: &[u8]) -> [u8; 32] {
            let mut h = Sha256::new();
            h.update(data);
            h.finalize_clone()
        }
        fn aes128_gcm_encrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
        ) -> Result<[u8; 16], CryptoError> {
            Ok([0xAB; 16])
        }
        fn aes128_gcm_decrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
            _tag: &[u8; 16],
        ) -> Result<(), CryptoError> {
            Ok(())
        }
        fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
            for (i, b) in out.iter_mut().enumerate() {
                *b = (i as u8).wrapping_add(1);
            }
            Ok(())
        }
    }

    #[test]
    fn low6_encrypt_fatal_alert_allows_retry_after_buffer_too_small() {
        let sym = DummySym;
        // 1. Plaintext fatal alert branch
        let mut slot = HandshakeSlot::new();
        slot.flags |= HS_FLAG_CAN_SEND_ALERT;
        let mut tiny = [0u8; 6];
        assert_eq!(
            slot.encrypt_fatal_alert(50, &mut tiny, &sym),
            Err(TlsError::BufferTooSmall)
        );
        assert_ne!(
            slot.flags & HS_FLAG_CAN_SEND_ALERT,
            0,
            "HS_FLAG_CAN_SEND_ALERT must remain set after BufferTooSmall"
        );
        let mut ok_buf = [0u8; 7];
        assert_eq!(slot.encrypt_fatal_alert(50, &mut ok_buf, &sym), Ok(7));
        assert_eq!(ok_buf, [CT_ALERT, 0x03, 0x01, 0x00, 0x02, 0x02, 50]);
        assert_eq!(slot.flags & HS_FLAG_CAN_SEND_ALERT, 0);
        // Second call must fail now that alert was emitted.
        assert_eq!(
            slot.encrypt_fatal_alert(50, &mut ok_buf, &sym),
            Err(TlsError::UnexpectedMessage)
        );

        // 2. Encrypted fatal alert branch (server_app_secret active)
        let mut slot2 = HandshakeSlot::new();
        slot2.flags |= HS_FLAG_CAN_SEND_ALERT | HS_FLAG_SERVER_APP_TX_ACTIVE;
        slot2.server_app_secret = [0x42; 32];
        let mut too_small_enc = [0u8; 23];
        assert_eq!(
            slot2.encrypt_fatal_alert(20, &mut too_small_enc, &sym),
            Err(TlsError::BufferTooSmall)
        );
        assert_ne!(slot2.flags & HS_FLAG_CAN_SEND_ALERT, 0);
        assert_eq!(slot2.server_app_secret, [0x42; 32]);
        let mut enc_buf = [0u8; 24];
        assert_eq!(slot2.encrypt_fatal_alert(20, &mut enc_buf, &sym), Ok(24));
        assert_eq!(slot2.flags & HS_FLAG_CAN_SEND_ALERT, 0);
        assert_eq!(slot2.server_app_secret, [0u8; 32]);
    }

    #[test]
    fn low2_reject_ccs_during_fragmented_client_finished() {
        let mut sym = DummySym;
        let mut scratch = RecordScratch::new();
        let cfg = ServerConfig::new(&[]);
        let mut tx_out = [0u8; 64];
        let ccs = [CT_CHANGE_CIPHER_SPEC, 0x03, 0x03, 0x00, 0x01, 0x01];

        // 1. `feed_wire` path: CCS rejected once `cf_len > 0`.
        let mut slot = HandshakeSlot::new();
        slot.state = HsState::AwaitClientFinished;
        slot.cf_len = 4;
        assert_eq!(slot.feed_wire(&ccs), Err(TlsError::UnexpectedMessage));

        // 2. `process_client_finished_wire` path: CCS rejected once `cf_len > 0`.
        let mut slot2 = HandshakeSlot::new();
        slot2.state = HsState::AwaitClientFinished;
        slot2.cf_len = 4;
        assert_eq!(
            slot2
                .process_client_finished_wire(&ccs, &cfg, &mut sym, &mut scratch, &mut tx_out)
                .unwrap_err(),
            TlsError::UnexpectedMessage
        );
    }

    // -----------------------------------------------------------------------
    // Wave 9A: Pure-safe-Rust test AES-128-GCM + Early Cert Flight & OpenSSL Interop Tests
    // -----------------------------------------------------------------------

    extern crate std;
    use std::cell::RefCell;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::process::{Command, Stdio};
    use std::vec;
    use std::vec::Vec;

    use crate::PrebakedCertMsg;

    const AES_SBOX: [u8; 256] = [
        0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
        0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
        0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
        0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
        0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
        0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
        0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
        0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
        0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
        0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
        0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
        0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
        0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
        0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
        0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
        0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
    ];

    fn xtime(x: u8) -> u8 {
        (x << 1) ^ if (x & 0x80) != 0 { 0x1b } else { 0 }
    }

    fn aes128_expand_key(key: &[u8; 16]) -> [[u8; 16]; 11] {
        const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];
        let mut rk = [[0u8; 16]; 11];
        rk[0] = *key;
        for r in 0..10 {
            let prev = rk[r];
            let mut next = [0u8; 16];
            next[0] = prev[0] ^ AES_SBOX[prev[13] as usize] ^ RCON[r];
            next[1] = prev[1] ^ AES_SBOX[prev[14] as usize];
            next[2] = prev[2] ^ AES_SBOX[prev[15] as usize];
            next[3] = prev[3] ^ AES_SBOX[prev[12] as usize];
            for i in 4..16 {
                next[i] = prev[i] ^ next[i - 4];
            }
            rk[r + 1] = next;
        }
        rk
    }

    fn aes128_encrypt_block(rk: &[[u8; 16]; 11], input: &[u8; 16]) -> [u8; 16] {
        let mut s = *input;
        for i in 0..16 {
            s[i] ^= rk[0][i];
        }
        for r in 1..=10 {
            for b in &mut s {
                *b = AES_SBOX[*b as usize];
            }
            // ShiftRows (column-major state: s[row + 4*col])
            let t = [
                s[0], s[5], s[10], s[15], s[4], s[9], s[14], s[3], s[8], s[13], s[2], s[7], s[12],
                s[1], s[6], s[11],
            ];
            s = t;
            if r < 10 {
                for c in 0..4 {
                    let i = c * 4;
                    let (a0, a1, a2, a3) = (s[i], s[i + 1], s[i + 2], s[i + 3]);
                    let u = a0 ^ a1 ^ a2 ^ a3;
                    s[i] ^= u ^ xtime(a0 ^ a1);
                    s[i + 1] ^= u ^ xtime(a1 ^ a2);
                    s[i + 2] ^= u ^ xtime(a2 ^ a3);
                    s[i + 3] ^= u ^ xtime(a3 ^ a0);
                }
            }
            for i in 0..16 {
                s[i] ^= rk[r][i];
            }
        }
        s
    }

    fn ghash_mul(x: u128, y: u128) -> u128 {
        let mut z = 0u128;
        let mut v = y;
        for i in 0..128 {
            if ((x >> (127 - i)) & 1) != 0 {
                z ^= v;
            }
            let lsb = v & 1;
            v >>= 1;
            if lsb != 0 {
                v ^= 0xe100_0000_0000_0000_0000_0000_0000_0000u128;
            }
        }
        z
    }

    fn ghash_update(h: u128, acc: &mut u128, data: &[u8]) {
        for chunk in data.chunks(16) {
            let mut blk = [0u8; 16];
            blk[..chunk.len()].copy_from_slice(chunk);
            *acc ^= u128::from_be_bytes(blk);
            *acc = ghash_mul(*acc, h);
        }
    }

    fn sw_aes128_gcm_crypt(
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        encrypt: bool,
    ) -> [u8; 16] {
        let rk = aes128_expand_key(key);
        let h = u128::from_be_bytes(aes128_encrypt_block(&rk, &[0u8; 16]));
        let mut j0 = [0u8; 16];
        j0[..12].copy_from_slice(nonce);
        j0[15] = 1;
        let s0 = aes128_encrypt_block(&rk, &j0);

        let mut ghash = 0u128;
        ghash_update(h, &mut ghash, aad);
        if !encrypt {
            ghash_update(h, &mut ghash, buf);
        }

        let mut ctr = 1u32;
        for chunk in buf.chunks_mut(16) {
            ctr = ctr.wrapping_add(1);
            j0[12..16].copy_from_slice(&ctr.to_be_bytes());
            let ks = aes128_encrypt_block(&rk, &j0);
            for (b, k) in chunk.iter_mut().zip(ks.iter()) {
                *b ^= *k;
            }
        }
        if encrypt {
            ghash_update(h, &mut ghash, buf);
        }

        let mut len_blk = [0u8; 16];
        len_blk[..8].copy_from_slice(&((aad.len() as u64) * 8).to_be_bytes());
        len_blk[8..16].copy_from_slice(&((buf.len() as u64) * 8).to_be_bytes());
        ghash ^= u128::from_be_bytes(len_blk);
        ghash = ghash_mul(ghash, h);

        let mut tag = ghash.to_be_bytes();
        for i in 0..16 {
            tag[i] ^= s0[i];
        }
        tag
    }

    /// Recording pure-safe-Rust `SymCrypto` using real SHA-256 + real AES-128-GCM.
    struct RecordingSwSym {
        rng_seed: u8,
        enc_nonces: RefCell<Vec<([u8; 16], [u8; 12])>>,
    }

    impl RecordingSwSym {
        fn new(rng_seed: u8) -> Self {
            Self {
                rng_seed,
                enc_nonces: RefCell::new(Vec::new()),
            }
        }
    }

    impl SymCrypto for RecordingSwSym {
        fn sha256(&self, data: &[u8]) -> [u8; 32] {
            let mut h = Sha256::new();
            h.update(data);
            h.finalize_clone()
        }

        fn aes128_gcm_encrypt_in_place(
            &self,
            key: &[u8; 16],
            nonce: &[u8; 12],
            aad: &[u8],
            buf: &mut [u8],
        ) -> Result<[u8; 16], CryptoError> {
            self.enc_nonces.borrow_mut().push((*key, *nonce));
            Ok(sw_aes128_gcm_crypt(key, nonce, aad, buf, true))
        }

        fn aes128_gcm_decrypt_in_place(
            &self,
            key: &[u8; 16],
            nonce: &[u8; 12],
            aad: &[u8],
            buf: &mut [u8],
            tag: &[u8; 16],
        ) -> Result<(), CryptoError> {
            let expected = sw_aes128_gcm_crypt(key, nonce, aad, buf, false);
            if ct_eq(&expected, tag) {
                Ok(())
            } else {
                Err(CryptoError::AuthFailed)
            }
        }

        fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
            for (i, b) in out.iter_mut().enumerate() {
                *b = self.rng_seed.wrapping_add(i as u8);
            }
            self.rng_seed = self.rng_seed.wrapping_add(37);
            Ok(())
        }
    }

    /// Delayed deterministic async mock for X25519 & P-256 testing split flight timing.
    struct DelayedMockCrypto {
        x_polls_rem: usize,
        p_polls_rem: usize,
        x_shared: [u8; 32],
        p_sig: [u8; 64],
        p_fail: bool,
        next_job: u32,
    }

    impl DelayedMockCrypto {
        fn new(x_polls: usize, p_polls: usize) -> Self {
            let mut p_sig = [0x22u8; 64];
            p_sig[0] = 0x11;
            p_sig[32] = 0x12;
            Self {
                x_polls_rem: x_polls,
                p_polls_rem: p_polls,
                x_shared: [0x5Au8; 32],
                p_sig,
                p_fail: false,
                next_job: 1,
            }
        }
    }

    impl AsyncX25519 for DelayedMockCrypto {
        fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
            Ok(([0x33u8; 32], [0x44u8; 32]))
        }
        fn submit_x25519(
            &mut self,
            _sk: &[u8; 32],
            _peer_pk: &[u8; 32],
        ) -> Result<JobId, CryptoError> {
            let id = JobId(self.next_job);
            self.next_job += 1;
            Ok(id)
        }
        fn poll_x25519(&mut self, _job: JobId) -> CryptoPoll<[u8; 32]> {
            if self.x_polls_rem > 0 {
                self.x_polls_rem -= 1;
                CryptoPoll::Pending
            } else {
                CryptoPoll::Ready(Ok(self.x_shared))
            }
        }
        fn cancel_x25519(&mut self, _job: JobId) {}
        fn queue_depth(&self) -> usize {
            0
        }
        fn queue_capacity(&self) -> usize {
            4
        }
    }

    impl AsyncP256Sign for DelayedMockCrypto {
        fn public_key_sec1(&self) -> [u8; 65] {
            [0x04; 65]
        }
        fn submit_p256_sign(&mut self, _digest: &[u8; 32]) -> Result<JobId, CryptoError> {
            let id = JobId(self.next_job);
            self.next_job += 1;
            Ok(id)
        }
        fn poll_p256_sign(&mut self, _job: JobId) -> CryptoPoll<[u8; 64]> {
            if self.p_polls_rem > 0 {
                self.p_polls_rem -= 1;
                CryptoPoll::Pending
            } else if self.p_fail {
                CryptoPoll::Ready(Err(CryptoError::HardwareFault))
            } else {
                CryptoPoll::Ready(Ok(self.p_sig))
            }
        }
        fn cancel_p256_sign(&mut self, _job: JobId) {}
    }

    fn build_test_client_hello(
        client_pk: Option<&[u8; 32]>,
        alpn: Option<&[u8]>,
        session_id: &[u8],
        psk: Option<(&[u8], &[u8; 32], &dyn SymCrypto)>,
    ) -> Vec<u8> {
        let mut exts = Vec::new();
        // supported_versions (TLS 1.3)
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        // supported_groups (X25519)
        exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x04, 0x00, 0x02, 0x00, 0x1d]);
        // signature_algorithms (ecdsa_secp256r1_sha256)
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        // key_share
        if let Some(pk) = client_pk {
            exts.extend_from_slice(&[0x00, 0x33, 0x00, 0x26, 0x00, 0x24, 0x00, 0x1d, 0x00, 0x20]);
            exts.extend_from_slice(pk);
        } else {
            exts.extend_from_slice(&[0x00, 0x33, 0x00, 0x02, 0x00, 0x00]);
        }
        // psk_key_exchange_modes (psk_dhe_ke = 1)
        exts.extend_from_slice(&[0x00, 0x2d, 0x00, 0x02, 0x01, 0x01]);
        // ALPN
        if let Some(proto) = alpn {
            let list_len = (1 + proto.len()) as u16;
            let ext_len = 2 + list_len;
            exts.extend_from_slice(&EXT_ALPN.to_be_bytes());
            exts.extend_from_slice(&ext_len.to_be_bytes());
            exts.extend_from_slice(&list_len.to_be_bytes());
            exts.push(proto.len() as u8);
            exts.extend_from_slice(proto);
        }
        let binder_placeholder_off = if let Some((id, _, _)) = psk {
            let id_entry_len = 2 + id.len() + 4;
            let binders_len = 1 + 32;
            let psk_ext_len = 2 + id_entry_len + 2 + binders_len;
            exts.extend_from_slice(&EXT_PRE_SHARED_KEY.to_be_bytes());
            exts.extend_from_slice(&(psk_ext_len as u16).to_be_bytes());
            exts.extend_from_slice(&(id_entry_len as u16).to_be_bytes());
            exts.extend_from_slice(&(id.len() as u16).to_be_bytes());
            exts.extend_from_slice(id);
            exts.extend_from_slice(&0u32.to_be_bytes());
            let off_in_exts = exts.len();
            exts.extend_from_slice(&(binders_len as u16).to_be_bytes());
            exts.push(32);
            exts.extend_from_slice(&[0u8; 32]);
            Some(off_in_exts)
        } else {
            None
        };

        let mut body = Vec::new();
        body.extend_from_slice(&[0x03, 0x03]); // legacy_version
        body.extend_from_slice(&[0xAAu8; 32]); // client_random
        body.push(session_id.len() as u8);
        body.extend_from_slice(session_id);
        body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]); // TLS_AES_128_GCM_SHA256
        body.extend_from_slice(&[0x01, 0x00]); // legacy_compression_methods
        body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        let exts_start = 4 + body.len();
        body.extend_from_slice(&exts);

        let mut msg = Vec::with_capacity(4 + body.len());
        msg.push(0x01); // ClientHello
        msg.push(((body.len() >> 16) & 0xff) as u8);
        msg.push(((body.len() >> 8) & 0xff) as u8);
        msg.push((body.len() & 0xff) as u8);
        msg.extend_from_slice(&body);

        if let (Some((_, psk_val, sym)), Some(rel_off)) = (psk, binder_placeholder_off) {
            let binders_off = exts_start + rel_off;
            let early = hkdf_extract(sym, &[0u8; 32], psk_val);
            let binder_key = derive_secret(sym, &early, b"res binder", &EMPTY_SHA256);
            let fin_key = hkdf_expand_label::<32>(sym, &binder_key, b"finished", b"");
            let trunc_hash = sym.sha256(&msg[..binders_off]);
            let binder = hmac_sha256(sym, &fin_key, &trunc_hash);
            msg[binders_off + 3..binders_off + 35].copy_from_slice(&binder);
        }
        msg
    }

    fn wrap_hs_record(msg: &[u8]) -> Vec<u8> {
        let mut rec = Vec::with_capacity(5 + msg.len());
        rec.extend_from_slice(&[
            CT_HANDSHAKE,
            0x03,
            0x01,
            (msg.len() >> 8) as u8,
            (msg.len() & 0xff) as u8,
        ]);
        rec.extend_from_slice(msg);
        rec
    }

    fn build_prebaked_cert(cert_der: &[u8], sym: &dyn SymCrypto) -> (Vec<u8>, [u8; 32]) {
        let entries_len = 3 + cert_der.len() + 2;
        let body_len = 4 + entries_len;
        let mut wire = Vec::with_capacity(4 + body_len);
        wire.push(0x0b);
        wire.push(((body_len >> 16) & 0xff) as u8);
        wire.push(((body_len >> 8) & 0xff) as u8);
        wire.push((body_len & 0xff) as u8);
        wire.push(0x00);
        wire.push(((entries_len >> 16) & 0xff) as u8);
        wire.push(((entries_len >> 8) & 0xff) as u8);
        wire.push((entries_len & 0xff) as u8);
        wire.push(((cert_der.len() >> 16) & 0xff) as u8);
        wire.push(((cert_der.len() >> 8) & 0xff) as u8);
        wire.push((cert_der.len() & 0xff) as u8);
        wire.extend_from_slice(cert_der);
        wire.extend_from_slice(&[0x00, 0x00]);
        let digest = sym.sha256(&wire);
        (wire, digest)
    }

    /// Minimal pure-safe-Rust TLS 1.3 client verifier that parses 1 or 2 encrypted server records
    /// (`seq=0`, and optionally `seq=1`), verifies `ServerFinished`, and returns
    /// `(ClientFinished wire record, client_app_secret, server_app_secret, sf_verify_data)`.
    fn client_verify_server_flight(
        sym: &dyn SymCrypto,
        ch_msgs: &[&[u8]],
        shared: &[u8; 32],
        server_wire: &[u8],
        psk: Option<&[u8; 32]>,
    ) -> (Vec<u8>, [u8; 32], [u8; 32], [u8; 32], usize) {
        let mut pos = 0usize;
        // 1. Plaintext ServerHello
        assert_eq!(server_wire[pos], CT_HANDSHAKE);
        let sh_len = u16::from_be_bytes([server_wire[pos + 3], server_wire[pos + 4]]) as usize;
        let sh_msg = &server_wire[pos + 5..pos + 5 + sh_len];
        pos += 5 + sh_len;

        // 2. Optional middlebox CCS
        if pos < server_wire.len() && server_wire[pos] == CT_CHANGE_CIPHER_SPEC {
            let ccs_len = u16::from_be_bytes([server_wire[pos + 3], server_wire[pos + 4]]) as usize;
            assert_eq!(ccs_len, 1);
            assert_eq!(server_wire[pos + 5], 0x01);
            pos += 6;
        }

        // Compute transcript up to SH
        let mut tr = Sha256::new();
        for m in ch_msgs {
            tr.update(m);
        }
        tr.update(sh_msg);
        let th_sh = tr.finalize_clone();

        let early_secret = match psk {
            Some(p) => hkdf_extract(sym, &[0u8; 32], p),
            None => hkdf_extract(sym, &[0u8; 32], &[0u8; 32]),
        };
        let derived_early = derive_secret(sym, &early_secret, b"derived", &EMPTY_SHA256);
        let hs_secret = hkdf_extract(sym, &derived_early, shared);
        let c_hs_secret = derive_secret(sym, &hs_secret, b"c hs traffic", &th_sh);
        let s_hs_secret = derive_secret(sym, &hs_secret, b"s hs traffic", &th_sh);
        let derived_hs = derive_secret(sym, &hs_secret, b"derived", &EMPTY_SHA256);
        let master_secret = hkdf_extract(sym, &derived_hs, &[0u8; 32]);

        let (s_key, s_iv) = traffic_keys(sym, &s_hs_secret);
        let (c_key, c_iv) = traffic_keys(sym, &c_hs_secret);

        // 3. Decrypt all encrypted handshake records sequentially (seq = 0, 1, ...)
        let mut hs_stream = Vec::new();
        let mut enc_rec_count = 0usize;
        while pos < server_wire.len() {
            assert_eq!(server_wire[pos], CT_APPLICATION_DATA);
            assert_eq!(&server_wire[pos + 1..pos + 3], &[0x03, 0x03]);
            let rlen = u16::from_be_bytes([server_wire[pos + 3], server_wire[pos + 4]]) as usize;
            let aad = &server_wire[pos..pos + 5];
            let ct_len = rlen - 16;
            let mut pt = server_wire[pos + 5..pos + 5 + ct_len].to_vec();
            let tag: [u8; 16] = server_wire[pos + 5 + ct_len..pos + 5 + rlen]
                .try_into()
                .unwrap();
            let nonce = make_nonce(&s_iv, enc_rec_count as u64);
            sym.aes128_gcm_decrypt_in_place(&s_key, &nonce, aad, &mut pt, &tag)
                .expect("server handshake record AEAD must authenticate");
            let (inner_ct, inner_len) =
                unwrap_tls13_inner_plaintext(CT_APPLICATION_DATA, &pt).unwrap();
            assert_eq!(inner_ct, CT_HANDSHAKE);
            hs_stream.extend_from_slice(&pt[..inner_len]);
            enc_rec_count += 1;
            pos += 5 + rlen;
        }
        assert_eq!(pos, server_wire.len());

        // 4. Walk handshake messages in `hs_stream` up to ServerFinished (0x14)
        let mut mp = 0usize;
        let mut sf_verify = [0u8; 32];
        let mut saw_sf = false;
        while mp < hs_stream.len() {
            let mtype = hs_stream[mp];
            let mlen = ((hs_stream[mp + 1] as usize) << 16)
                | ((hs_stream[mp + 2] as usize) << 8)
                | (hs_stream[mp + 3] as usize);
            let msg = &hs_stream[mp..mp + 4 + mlen];
            if mtype == 0x14 {
                assert_eq!(mlen, 32);
                let th_cv = tr.finalize_clone();
                let sf_key = hkdf_expand_label::<32>(sym, &s_hs_secret, b"finished", b"");
                let expected_sf = hmac_sha256(sym, &sf_key, &th_cv);
                assert_eq!(&msg[4..36], &expected_sf, "ServerFinished MAC mismatch");
                sf_verify.copy_from_slice(&msg[4..36]);
                tr.update(msg);
                saw_sf = true;
            } else {
                tr.update(msg);
            }
            mp += 4 + mlen;
        }
        assert!(saw_sf, "must receive ServerFinished");

        let th_sf = tr.finalize_clone();
        let client_app = derive_secret(sym, &master_secret, b"c ap traffic", &th_sf);
        let server_app = derive_secret(sym, &master_secret, b"s ap traffic", &th_sf);

        // 5. Build encrypted ClientFinished record (seq = 0 under c_hs_key)
        let cf_key = hkdf_expand_label::<32>(sym, &c_hs_secret, b"finished", b"");
        let cf_mac = hmac_sha256(sym, &cf_key, &th_sf);
        let mut cf_msg = [0u8; 36];
        cf_msg[..4].copy_from_slice(&[0x14, 0x00, 0x00, 0x20]);
        cf_msg[4..36].copy_from_slice(&cf_mac);
        let mut cf_rec = vec![0u8; 5 + 36 + 1 + 16];
        let n = encrypt_record_with_key(sym, &c_key, &c_iv, 0, CT_HANDSHAKE, &cf_msg, &mut cf_rec)
            .unwrap();
        cf_rec.truncate(n);

        (cf_rec, client_app, server_app, sf_verify, enc_rec_count)
    }

    #[test]
    fn early_cert_flight_split_matches_single_flight_transcript_secrets_and_seq() {
        let cert_der = vec![0x30u8; 2_200]; // Realistic ~2.2 KiB cert chain!
        let chain = [cert_der.as_slice()];
        let mut sym_a = RecordingSwSym::new(0x10);
        let mut sym_b = RecordingSwSym::new(0x10);
        let (prebaked_wire, prebaked_sha) = build_prebaked_cert(&cert_der, &sym_a);
        let prebaked = PrebakedCertMsg::try_new(&prebaked_wire, &prebaked_sha).unwrap();
        let mut cfg = ServerConfig::new(&chain);
        cfg.prebaked_cert_msg = Some(prebaked);

        let cli_pk = [0x77u8; 32];
        let ch = build_test_client_hello(Some(&cli_pk), Some(b"http/1.1"), &[0x99u8; 32], None);
        let ch_wire = wrap_hs_record(&ch);
        let mut scratch = RecordScratch::new();
        let mut tx_a = [0u8; 6144];
        let mut tx_b = [0u8; 6144];

        // --- Slot A: default single coalesced flight ---
        let mut slot_a = HandshakeSlot::new();
        assert!(!slot_a.is_early_cert_flight_enabled());
        let mut x_a = DelayedMockCrypto::new(0, 2);
        let mut p_a = DelayedMockCrypto::new(0, 2);
        slot_a.feed_wire(&ch_wire).unwrap();
        assert!(matches!(
            slot_a
                .poll(&cfg, &mut x_a, &mut p_a, &mut sym_a, &mut scratch, &mut tx_a)
                .unwrap(),
            HandshakePoll::PendingP256Sign(_)
        ));
        assert!(matches!(
            slot_a
                .poll(&cfg, &mut x_a, &mut p_a, &mut sym_a, &mut scratch, &mut tx_a)
                .unwrap(),
            HandshakePoll::PendingP256Sign(_)
        ));
        let len_a = match slot_a
            .poll(&cfg, &mut x_a, &mut p_a, &mut sym_a, &mut scratch, &mut tx_a)
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected WriteOutput on single flight, got {other:?}"),
        };
        assert_eq!(slot_a.server_hs_seq, 1);
        assert_eq!(sym_a.enc_nonces.borrow().len(), 1);

        // --- Slot B: early cert flight enabled! ---
        let mut slot_b = HandshakeSlot::new();
        slot_b.enable_early_cert_flight();
        assert!(slot_b.is_early_cert_flight_enabled());
        let mut x_b = DelayedMockCrypto::new(0, 2);
        let mut p_b = DelayedMockCrypto::new(0, 2);
        slot_b.feed_wire(&ch_wire).unwrap();

        // Poll 1: X25519 finishes immediately while P-256 still has 2 polls left -> MUST emit Part 1!
        let part1_len = match slot_b
            .poll(&cfg, &mut x_b, &mut p_b, &mut sym_b, &mut scratch, &mut tx_b)
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected early Part 1 WriteOutput, got {other:?}"),
        };
        assert!(slot_b.is_waiting_crypto());
        assert!(slot_b.is_early_flight_sent());
        assert!(!slot_b.is_awaiting_client_finished());
        assert_eq!(slot_b.server_hs_seq, 1);
        assert_ne!(slot_b.flags & HS_FLAG_TX_POISONED, 0);
        assert!(part1_len > 2_300 && part1_len < 3_000);

        // Poll 2: P-256 still in flight -> MUST yield PendingP256Sign (never re-emit Part 1!).
        assert!(matches!(
            slot_b
                .poll(&cfg, &mut x_b, &mut p_b, &mut sym_b, &mut scratch, &mut tx_b)
                .unwrap(),
            HandshakePoll::PendingP256Sign(_)
        ));
        assert_eq!(slot_b.server_hs_seq, 1);

        // Poll 3: P-256 completes -> MUST emit Part 2 (CV || SF) with seq = 1!
        let part2_len = match slot_b
            .poll(
                &cfg,
                &mut x_b,
                &mut p_b,
                &mut sym_b,
                &mut scratch,
                &mut tx_b[part1_len..],
            )
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected Part 2 WriteOutput, got {other:?}"),
        };
        assert!(!slot_b.is_waiting_crypto());
        assert!(slot_b.is_awaiting_client_finished());
        assert_eq!(slot_b.server_hs_seq, 2);
        assert_eq!(slot_b.flags & HS_FLAG_TX_POISONED, 0);
        assert_eq!(slot_b.s_hs_key, [0u8; 16], "s_hs_key must be zeroized");
        assert_eq!(slot_b.s_hs_iv, [0u8; 12], "s_hs_iv must be zeroized");
        assert_eq!(slot_b.server_sf_key, [0u8; 32], "server_sf_key must be zeroized");
        assert!(part2_len <= 160, "Part 2 should be tiny (~138 B), got {part2_len}");

        // Verify ZERO nonce reuse across Part 1 (seq 0) and Part 2 (seq 1).
        let nonces_b = sym_b.enc_nonces.borrow();
        assert_eq!(nonces_b.len(), 2);
        assert_eq!(nonces_b[0].0, nonces_b[1].0, "same s_hs_key for Part 1 & Part 2");
        assert_ne!(nonces_b[0].1, nonces_b[1].1, "Part 1 (seq 0) and Part 2 (seq 1) MUST use distinct nonces");
        let mut expected_n1 = nonces_b[0].1;
        expected_n1[11] ^= 1;
        assert_eq!(nonces_b[1].1, expected_n1, "Part 2 nonce must be seq 0 XOR 1");
        drop(nonces_b);

        // Client verifies BOTH flights and confirms bit-for-bit identical transcript/secrets!
        let (cf_a, capp_a, sapp_a, sf_a, recs_a) =
            client_verify_server_flight(&sym_a, &[&ch], &[0x5Au8; 32], &tx_a[..len_a], None);
        let (cf_b, capp_b, sapp_b, sf_b, recs_b) = client_verify_server_flight(
            &sym_b,
            &[&ch],
            &[0x5Au8; 32],
            &tx_b[..part1_len + part2_len],
            None,
        );
        assert_eq!(recs_a, 1, "single flight emits 1 encrypted handshake record");
        assert_eq!(recs_b, 2, "split flight emits 2 encrypted handshake records (seq 0 + seq 1)");
        assert_eq!(sf_a, sf_b, "ServerFinished MAC must be bit-for-bit identical");
        assert_eq!(capp_a, capp_b, "client_app_secret must be bit-for-bit identical");
        assert_eq!(sapp_a, sapp_b, "server_app_secret must be bit-for-bit identical");
        assert_eq!(cf_a, cf_b, "ClientFinished record must be bit-for-bit identical");

        // Complete ClientFinished on both slots.
        slot_a.feed_wire(&cf_a).unwrap();
        let conn_a = match slot_a
            .poll(&cfg, &mut x_a, &mut p_a, &mut sym_a, &mut scratch, &mut tx_a)
            .unwrap()
        {
            HandshakePoll::Complete { conn, .. } => conn,
            other => panic!("expected Complete on slot A, got {other:?}"),
        };
        slot_b.feed_wire(&cf_b).unwrap();
        let conn_b = match slot_b
            .poll(&cfg, &mut x_b, &mut p_b, &mut sym_b, &mut scratch, &mut tx_b)
            .unwrap()
        {
            HandshakePoll::Complete { conn, .. } => conn,
            other => panic!("expected Complete on slot B, got {other:?}"),
        };
        assert_eq!(conn_a.alpn(), SelectedAlpn::Http11);
        assert_eq!(conn_b.alpn(), SelectedAlpn::Http11);
    }

    #[test]
    fn early_cert_flight_buffer_too_small_clean_retry_part1_and_part2_no_nonce_reuse() {
        let cert_der = vec![0x30u8; 512];
        let chain = [cert_der.as_slice()];
        let mut sym = RecordingSwSym::new(0x21);
        let (prebaked_wire, prebaked_sha) = build_prebaked_cert(&cert_der, &sym);
        let cfg = ServerConfig {
            prebaked_cert_msg: PrebakedCertMsg::try_new(&prebaked_wire, &prebaked_sha),
            ..ServerConfig::new(&chain)
        };
        let ch = build_test_client_hello(Some(&[0x66u8; 32]), Some(b"http/1.1"), &[0x11u8; 16], None);
        let ch_wire = wrap_hs_record(&ch);
        let mut scratch = RecordScratch::new();

        let mut slot = HandshakeSlot::new();
        slot.enable_early_cert_flight();
        let mut x = DelayedMockCrypto::new(0, 2);
        let mut p = DelayedMockCrypto::new(0, 2);
        slot.feed_wire(&ch_wire).unwrap();

        // Part 1 with too-small buffer -> clean BufferTooSmall, NO nonce used, NO state mutation!
        let mut tiny = [0u8; 128];
        assert_eq!(
            slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tiny)
                .unwrap_err(),
            TlsError::BufferTooSmall
        );
        assert!(slot.is_waiting_crypto());
        assert!(!slot.is_early_flight_sent());
        assert_eq!(slot.server_hs_seq, 0);
        assert_eq!(slot.flags & HS_FLAG_TX_POISONED, 0);
        assert_eq!(sym.enc_nonces.borrow().len(), 0);

        // Retry Part 1 with sufficient buffer -> succeeds cleanly with seq = 0!
        let mut full = [0u8; 2048];
        let p1 = match slot
            .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut full)
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected Part 1 WriteOutput, got {other:?}"),
        };
        assert_eq!(slot.server_hs_seq, 1);
        assert_eq!(sym.enc_nonces.borrow().len(), 1);

        // Next poll finishes P-256, but pass too-small buffer for Part 2!
        let mut tiny_p2 = [0u8; 64];
        assert_eq!(
            slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tiny_p2)
                .unwrap_err(),
            TlsError::BufferTooSmall
        );
        assert!(slot.is_waiting_crypto());
        assert_eq!(slot.server_hs_seq, 1, "server_hs_seq must remain 1 after Part 2 BufferTooSmall");
        assert_eq!(sym.enc_nonces.borrow().len(), 1, "no encryption on Part 2 BufferTooSmall");

        // Retry Part 2 with sufficient buffer -> succeeds cleanly with seq = 1!
        let p2 = match slot
            .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut full[p1..])
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected Part 2 WriteOutput, got {other:?}"),
        };
        assert!(slot.is_awaiting_client_finished());
        assert_eq!(slot.server_hs_seq, 2);
        assert_eq!(sym.enc_nonces.borrow().len(), 2);
        assert_ne!(sym.enc_nonces.borrow()[0].1, sym.enc_nonces.borrow()[1].1);

        // Verify transcript & ClientFinished succeeded despite retries!
        let (cf, _, _, _, recs) =
            client_verify_server_flight(&sym, &[&ch], &[0x5Au8; 32], &full[..p1 + p2], None);
        assert_eq!(recs, 2);
        slot.feed_wire(&cf).unwrap();
        assert!(matches!(
            slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut full)
                .unwrap(),
            HandshakePoll::Complete { .. }
        ));
    }

    #[test]
    fn early_cert_flight_p256_failure_after_part1_poisons_tx_and_scrubs_secrets() {
        let cert_der = vec![0x30u8; 256];
        let chain = [cert_der.as_slice()];
        let mut sym = RecordingSwSym::new(0x33);
        let cfg = ServerConfig::new(&chain);
        let ch = build_test_client_hello(Some(&[0x55u8; 32]), Some(b"http/1.1"), &[], None);
        let mut scratch = RecordScratch::new();
        let mut tx = [0u8; 2048];

        let mut slot = HandshakeSlot::new();
        slot.enable_early_cert_flight();
        let mut x = DelayedMockCrypto::new(0, 1);
        let mut p = DelayedMockCrypto::new(0, 1);
        p.p_fail = true;

        slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
        assert!(matches!(
            slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                .unwrap(),
            HandshakePoll::WriteOutput(_)
        ));
        assert!(slot.is_early_flight_sent());
        assert_ne!(slot.flags & HS_FLAG_TX_POISONED, 0);

        // P-256 now fails -> slot poisoned, NO plaintext alert permitted, secrets scrubbed!
        assert_eq!(
            slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                .unwrap_err(),
            TlsError::CryptoFault
        );
        assert_eq!(
            slot.encrypt_fatal_alert(80, &mut tx, &sym),
            Err(TlsError::UnexpectedMessage),
            "must NOT emit wrong-epoch plaintext alert after Part 1 was sent"
        );
        assert_eq!(slot.s_hs_key, [0u8; 16]);
        assert_eq!(slot.s_hs_iv, [0u8; 12]);
        assert_eq!(slot.c_hs_key, [0u8; 16]);
        assert_eq!(slot.c_hs_iv, [0u8; 12]);
        assert_eq!(slot.master_secret, [0u8; 32]);
        assert_eq!(slot.server_sf_key, [0u8; 32]);
        assert_eq!(slot.client_cf_key, [0u8; 32]);
    }

    #[test]
    fn early_cert_flight_skipped_on_acme_and_psk_and_works_with_hrr() {
        let cert_der = vec![0x30u8; 300];
        let acme_der = vec![0x31u8; 180];
        let chain = [cert_der.as_slice()];
        let tk = TicketKey::from_raw_key([0x42u8; 16]);
        let mut cfg = ServerConfig::new(&chain);
        cfg.acme_alpn_cert_der = Some(&acme_der);
        cfg.ticket_key = Some(&tk);
        cfg.now_unix_secs = 1_700_000_000;
        let mut scratch = RecordScratch::new();
        let mut tx = [0u8; 4096];

        // 1. acme-tls/1 MUST stay single-flight even when early_cert_flight is enabled!
        {
            let mut sym = RecordingSwSym::new(0x41);
            let mut slot = HandshakeSlot::new();
            slot.enable_early_cert_flight();
            let mut x = DelayedMockCrypto::new(0, 1);
            let mut p = DelayedMockCrypto::new(0, 1);
            let ch = build_test_client_hello(Some(&[0x88u8; 32]), Some(b"acme-tls/1"), &[], None);
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            assert!(matches!(
                slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                    .unwrap(),
                HandshakePoll::PendingP256Sign(_)
            ));
            assert!(!slot.is_early_flight_sent());
            let n = match slot
                .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected single-flight WriteOutput for ACME, got {other:?}"),
            };
            assert!(slot.is_awaiting_client_finished());
            assert_eq!(slot.server_hs_seq, 1);
            let (_, _, _, _, recs) =
                client_verify_server_flight(&sym, &[&ch], &[0x5Au8; 32], &tx[..n], None);
            assert_eq!(recs, 1);
        }

        // 2. PSK resumption skips P-256 and MUST stay single-flight!
        {
            let mut sym = RecordingSwSym::new(0x51);
            // Mint a valid ticket via build_new_session_ticket.
            let rms = [0xABu8; 32];
            let mut nst = [0u8; NST_MSG_LEN];
            build_new_session_ticket(&mut sym, &tk, &cfg, &rms, SelectedAlpn::Http11, &mut nst)
                .unwrap();
            let tkt_nonce = &nst[13..21];
            let tkt_id = &nst[23..103];
            let psk = hkdf_expand_label::<32>(&sym, &rms, b"resumption", tkt_nonce);

            let ch = build_test_client_hello(
                Some(&[0x77u8; 32]),
                Some(b"http/1.1"),
                &[],
                Some((tkt_id, &psk, &sym)),
            );
            let mut slot = HandshakeSlot::new();
            slot.enable_early_cert_flight();
            let mut x = DelayedMockCrypto::new(0, 5);
            let mut p = DelayedMockCrypto::new(0, 5);
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            let n = match slot
                .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected single-flight PSK WriteOutput, got {other:?}"),
            };
            assert!(!slot.is_early_flight_sent());
            assert!(slot.is_awaiting_client_finished());
            assert_eq!(slot.server_hs_seq, 1);
            let (cf, _, _, _, recs) =
                client_verify_server_flight(&sym, &[&ch], &[0x5Au8; 32], &tx[..n], Some(&psk));
            assert_eq!(recs, 1);
            slot.feed_wire(&cf).unwrap();
            match slot
                .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                .unwrap()
            {
                HandshakePoll::Complete { conn, .. } => assert!(conn.is_resumed()),
                other => panic!("expected Complete on PSK, got {other:?}"),
            }
        }

        // 3. HRR + early_cert_flight: CCS after HRR only, then split Part 1 (no dup CCS) + Part 2!
        {
            let mut sym = RecordingSwSym::new(0x61);
            let mut slot = HandshakeSlot::new();
            slot.enable_early_cert_flight();
            let mut x = DelayedMockCrypto::new(0, 1);
            let mut p = DelayedMockCrypto::new(0, 1);
            let sid = [0xCDu8; 16];
            let ch1 = build_test_client_hello(None, Some(b"http/1.1"), &sid, None);
            slot.feed_wire(&wrap_hs_record(&ch1)).unwrap();
            let hrr_len = match slot
                .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected HRR WriteOutput, got {other:?}"),
            };
            // Extract HRR handshake message (before 6-byte CCS).
            let hrr_msg_len = u16::from_be_bytes([tx[3], tx[4]]) as usize;
            let hrr_msg = tx[5..5 + hrr_msg_len].to_vec();
            assert_eq!(hrr_len, 5 + hrr_msg_len + 6, "HRR should include 6-byte CCS");

            let ch2 = build_test_client_hello(Some(&[0x44u8; 32]), Some(b"http/1.1"), &sid, None);
            slot.feed_wire(&wrap_hs_record(&ch2)).unwrap();
            let p1 = match slot
                .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected HRR Part 1 WriteOutput, got {other:?}"),
            };
            assert!(slot.is_early_flight_sent());
            // Verify NO duplicate CCS after ServerHello in Part 1!
            let sh_len = u16::from_be_bytes([tx[3], tx[4]]) as usize;
            assert_eq!(
                tx[5 + sh_len],
                CT_APPLICATION_DATA,
                "must NOT emit second CCS after HRR"
            );
            let p2 = match slot
                .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx[p1..])
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected HRR Part 2 WriteOutput, got {other:?}"),
            };
            let ch1_hash = sym.sha256(&ch1);
            let mut msg_hash = vec![0xfe, 0x00, 0x00, 0x20];
            msg_hash.extend_from_slice(&ch1_hash);
            let (cf, _, _, _, recs) = client_verify_server_flight(
                &sym,
                &[&msg_hash, &hrr_msg, &ch2],
                &[0x5Au8; 32],
                &tx[..p1 + p2],
                None,
            );
            assert_eq!(recs, 2);
            slot.feed_wire(&cf).unwrap();
            assert!(matches!(
                slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                    .unwrap(),
                HandshakePoll::Complete { .. }
            ));
        }
    }

    /// Parse DER-encoded ECDSA `(r, s)` signature into fixed 64-byte big-endian `(r || s)`.
    fn der_ecdsa_to_raw64(der: &[u8]) -> [u8; 64] {
        assert_eq!(der[0], 0x30);
        let mut p = 2usize;
        let mut out = [0u8; 64];
        for half in 0..2 {
            assert_eq!(der[p], 0x02);
            let len = der[p + 1] as usize;
            p += 2;
            let mut slice = &der[p..p + len];
            p += len;
            while slice.len() > 32 && slice[0] == 0 {
                slice = &slice[1..];
            }
            out[half * 32 + (32 - slice.len())..(half + 1) * 32].copy_from_slice(slice);
        }
        out
    }

    /// Real OpenSSL 3.6 `s_client -tls1_3` interop over loopback TCP proving split
    /// Part 1 (`SH || [CCS] || Enc(seq=0, EE || Cert)`) + delayed Part 2 (`Enc(seq=1, CV || SF)`)
    /// completes a genuine TLS 1.3 handshake and exchanges encrypted HTTP/1.1 app data (ZERO `unsafe`!).
    #[test]
    fn early_cert_flight_real_openssl_s_client_interop() {
        let tmp = std::env::temp_dir().join(std::format!(
            "tls-slim-early-flight-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let leaf_key = tmp.join("leaf.key");
        let leaf_cert_pem = tmp.join("leaf.crt");
        let leaf_cert_der = tmp.join("leaf.der");
        let x_sk_pem = tmp.join("x25519.pem");
        let x_peer_der = tmp.join("x_peer.der");
        let dig_path = tmp.join("cv.dig");
        let sig_path = tmp.join("cv.sig");

        assert!(
            Command::new("openssl")
                .args([
                    "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
                    "-nodes", "-days", "1", "-subj", "/CN=early.bao.test",
                    "-keyout", leaf_key.to_str().unwrap(),
                    "-out", leaf_cert_pem.to_str().unwrap(),
                ])
                .stderr(Stdio::null())
                .status()
                .unwrap()
                .success()
        );
        assert!(
            Command::new("openssl")
                .args([
                    "x509", "-in", leaf_cert_pem.to_str().unwrap(),
                    "-outform", "DER", "-out", leaf_cert_der.to_str().unwrap(),
                ])
                .stderr(Stdio::null())
                .status()
                .unwrap()
                .success()
        );
        let cert_der = std::fs::read(&leaf_cert_der).unwrap();

        // Pure-safe-Rust OpenSSL CLI crypto backend delaying P-256 by 1 poll behind X25519.
        struct CliOpenSslCrypto {
            x_sk_pem: std::path::PathBuf,
            x_peer_der: std::path::PathBuf,
            leaf_key: std::path::PathBuf,
            dig_path: std::path::PathBuf,
            sig_path: std::path::PathBuf,
            shared: Option<[u8; 32]>,
            sig: Option<[u8; 64]>,
            p256_delay: usize,
        }

        impl AsyncX25519 for CliOpenSslCrypto {
            fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
                assert!(
                    Command::new("openssl")
                        .args(["genpkey", "-algorithm", "X25519", "-out", self.x_sk_pem.to_str().unwrap()])
                        .stderr(Stdio::null())
                        .status()
                        .unwrap()
                        .success()
                );
                let out = Command::new("openssl")
                    .args(["pkey", "-in", self.x_sk_pem.to_str().unwrap(), "-pubout", "-outform", "DER"])
                    .stderr(Stdio::null())
                    .output()
                    .unwrap();
                assert!(out.status.success() && out.stdout.len() == 44);
                let mut pk = [0u8; 32];
                pk.copy_from_slice(&out.stdout[12..44]);
                Ok(([0x01u8; 32], pk))
            }
            fn submit_x25519(&mut self, _sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError> {
                // X25519 SubjectPublicKeyInfo DER header (12 bytes) + 32-byte raw u-coordinate.
                let mut spki = [0u8; 44];
                spki[..12].copy_from_slice(&[
                    0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x6e, 0x03, 0x21, 0x00,
                ]);
                spki[12..44].copy_from_slice(peer_pk);
                std::fs::write(&self.x_peer_der, spki).unwrap();
                let out = Command::new("openssl")
                    .args([
                        "pkeyutl", "-derive",
                        "-inkey", self.x_sk_pem.to_str().unwrap(),
                        "-peerkey", self.x_peer_der.to_str().unwrap(),
                        "-peerform", "DER",
                    ])
                    .stderr(Stdio::null())
                    .output()
                    .unwrap();
                assert!(out.status.success() && out.stdout.len() == 32);
                let mut shared = [0u8; 32];
                shared.copy_from_slice(&out.stdout);
                self.shared = Some(shared);
                Ok(JobId(1))
            }
            fn poll_x25519(&mut self, _job: JobId) -> CryptoPoll<[u8; 32]> {
                CryptoPoll::Ready(Ok(self.shared.take().unwrap()))
            }
            fn cancel_x25519(&mut self, _job: JobId) {}
            fn queue_depth(&self) -> usize {
                0
            }
            fn queue_capacity(&self) -> usize {
                4
            }
        }

        impl AsyncP256Sign for CliOpenSslCrypto {
            fn public_key_sec1(&self) -> [u8; 65] {
                [0x04; 65]
            }
            fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
                std::fs::write(&self.dig_path, digest).unwrap();
                assert!(
                    Command::new("openssl")
                        .args([
                            "pkeyutl", "-sign",
                            "-inkey", self.leaf_key.to_str().unwrap(),
                            "-in", self.dig_path.to_str().unwrap(),
                            "-out", self.sig_path.to_str().unwrap(),
                        ])
                        .stderr(Stdio::null())
                        .status()
                        .unwrap()
                        .success()
                );
                let der = std::fs::read(&self.sig_path).unwrap();
                self.sig = Some(der_ecdsa_to_raw64(&der));
                Ok(JobId(2))
            }
            fn poll_p256_sign(&mut self, _job: JobId) -> CryptoPoll<[u8; 64]> {
                if self.p256_delay > 0 {
                    self.p256_delay -= 1;
                    CryptoPoll::Pending
                } else {
                    CryptoPoll::Ready(Ok(self.sig.take().unwrap()))
                }
            }
            fn cancel_p256_sign(&mut self, _job: JobId) {}
        }

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_clone = cert_der.clone();

        let server_handle = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            stream
                .set_read_timeout(Some(std::time::Duration::from_secs(5)))
                .unwrap();
            let mut sym = RecordingSwSym::new(0x73);
            let (prebaked_wire, prebaked_sha) = build_prebaked_cert(&cert_clone, &sym);
            let chain = [cert_clone.as_slice()];
            let mut cfg = ServerConfig::new(&chain);
            cfg.prebaked_cert_msg = PrebakedCertMsg::try_new(&prebaked_wire, &prebaked_sha);

            let mut x_dev = CliOpenSslCrypto {
                x_sk_pem,
                x_peer_der,
                leaf_key: leaf_key.clone(),
                dig_path: dig_path.clone(),
                sig_path: sig_path.clone(),
                shared: None,
                sig: None,
                p256_delay: 2,
            };
            let mut p_dev = CliOpenSslCrypto {
                x_sk_pem: tmp.join("unused.pem"),
                x_peer_der: tmp.join("unused.der"),
                leaf_key,
                dig_path,
                sig_path,
                shared: None,
                sig: None,
                p256_delay: 2,
            };

            let mut slot = HandshakeSlot::new();
            slot.enable_early_cert_flight();
            let mut scratch = RecordScratch::new();
            let mut tx = [0u8; 6144];
            let mut rx_buf = Vec::new();
            let mut chunk = [0u8; 1024];

            // 1. Read ClientHello until Part 1 (`SH + [CCS] + Enc(seq=0, EE || Cert)`) fires!
            let part1_len = loop {
                match slot
                    .poll(&cfg, &mut x_dev, &mut p_dev, &mut sym, &mut scratch, &mut tx)
                    .unwrap()
                {
                    HandshakePoll::NeedInput => {
                        let n = stream.read(&mut chunk).unwrap();
                        assert!(n > 0);
                        let c = slot.feed_wire(&chunk[..n]).unwrap();
                        if c < n {
                            rx_buf.extend_from_slice(&chunk[c..n]);
                        }
                    }
                    HandshakePoll::WriteOutput(n) => break n,
                    other => panic!("unexpected poll before Part 1: {other:?}"),
                }
            };
            assert!(slot.is_waiting_crypto() && slot.is_early_flight_sent());
            stream.write_all(&tx[..part1_len]).unwrap();
            stream.flush().unwrap();

            // 2. Yield once while P-256 is in flight (forces separate TCP flight for Part 1!).
            assert!(matches!(
                slot.poll(&cfg, &mut x_dev, &mut p_dev, &mut sym, &mut scratch, &mut tx)
                    .unwrap(),
                HandshakePoll::PendingP256Sign(_)
            ));
            std::thread::sleep(std::time::Duration::from_millis(10));

            // 3. Emit Part 2 (`Enc(seq=1, CV || SF)`) and flush!
            let part2_len = match slot
                .poll(&cfg, &mut x_dev, &mut p_dev, &mut sym, &mut scratch, &mut tx)
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected Part 2 WriteOutput, got {other:?}"),
            };
            assert!(slot.is_awaiting_client_finished());
            assert_eq!(slot.server_hs_seq, 2);
            stream.write_all(&tx[..part2_len]).unwrap();
            stream.flush().unwrap();

            // 4. Complete ClientFinished.
            let mut conn = loop {
                if !rx_buf.is_empty() {
                    let c = slot.feed_wire(&rx_buf).unwrap();
                    rx_buf.drain(..c);
                }
                match slot
                    .poll(&cfg, &mut x_dev, &mut p_dev, &mut sym, &mut scratch, &mut tx)
                    .unwrap()
                {
                    HandshakePoll::NeedInput => {
                        let n = stream.read(&mut chunk).unwrap();
                        assert!(n > 0);
                        rx_buf.extend_from_slice(&chunk[..n]);
                    }
                    HandshakePoll::Complete { conn, written } => {
                        if written > 0 {
                            stream.write_all(&tx[..written]).unwrap();
                            stream.flush().unwrap();
                        }
                        break conn;
                    }
                    other => panic!("unexpected poll awaiting CF: {other:?}"),
                }
            };

            // 5. Receive encrypted HTTP request from OpenSSL s_client and reply!
            loop {
                match conn.decrypt_record(&rx_buf, &mut scratch, &sym).unwrap() {
                    crate::DecryptEvent::NeedMoreData(_) => {
                        let n = stream.read(&mut chunk).unwrap();
                        assert!(n > 0);
                        rx_buf.extend_from_slice(&chunk[..n]);
                    }
                    crate::DecryptEvent::AppData { consumed, len } => {
                        assert!(
                            scratch.buf[..len]
                                .windows(10)
                                .any(|w| w == b"GET /early")
                        );
                        rx_buf.drain(..consumed);
                        break;
                    }
                    crate::DecryptEvent::Ignored { consumed } => {
                        rx_buf.drain(..consumed);
                    }
                    other => panic!("unexpected app event: {other:?}"),
                }
            }
            let resp = b"HTTP/1.1 200 OK\r\nContent-Length: 11\r\n\r\nearly-cert!";
            let enc_n = conn.encrypt_app_data(resp, &mut tx, &sym).unwrap();
            stream.write_all(&tx[..enc_n]).unwrap();
            let cn_n = conn.encrypt_close_notify(&mut tx, &sym).unwrap();
            stream.write_all(&tx[..cn_n]).unwrap();
            stream.flush().unwrap();
            let _ = std::fs::remove_dir_all(&tmp);
        });

        let mut child = Command::new("openssl")
            .args([
                "s_client",
                "-connect",
                &std::format!("127.0.0.1:{port}"),
                "-tls1_3",
                "-alpn",
                "http/1.1",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "X25519",
                "-ign_eof",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(b"GET /early HTTP/1.1\r\nHost: early.bao.test\r\n\r\n")
            .unwrap();
        let output = child.wait_with_output().unwrap();
        server_handle.join().unwrap();

        let stdout = std::string::String::from_utf8_lossy(&output.stdout);
        let stderr = std::string::String::from_utf8_lossy(&output.stderr);
        assert!(
            stdout.contains("early-cert!"),
            "OpenSSL s_client did not receive HTTP 200 over split early cert flight!\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("TLS_AES_128_GCM_SHA256"),
            "OpenSSL s_client did not negotiate TLS_AES_128_GCM_SHA256!\nstdout:\n{stdout}"
        );
    }

    #[test]
    fn neon15_tls15_01_hrr_buffer_too_small_does_not_poison_slot() {
        let mut sym = RecordingSwSym::new(0x77);
        let cert_der = [0x30u8; 64];
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        let mut slot = HandshakeSlot::new();
        let mut x = DelayedMockCrypto::new(0, 1);
        let mut p = DelayedMockCrypto::new(0, 1);
        let mut scratch = RecordScratch::new();
        let sid = [0xEFu8; 16];
        let ch1 = build_test_client_hello(None, Some(b"http/1.1"), &sid, None);
        slot.feed_wire(&wrap_hs_record(&ch1)).unwrap();

        // Short tx_out triggers BufferTooSmall during HRR emission — MUST NOT poison slot!
        let mut tiny_tx = [0u8; 16];
        assert!(matches!(
            slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tiny_tx),
            Err(TlsError::BufferTooSmall)
        ));
        assert!(
            slot.state == HsState::AwaitClientHello,
            "HRR BufferTooSmall must keep HandshakeSlot in AwaitClientHello (not poisoned)"
        );

        // Retry with full tx_out MUST emit HRR cleanly!
        let mut tx = [0u8; 256];
        match slot
            .poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => assert!(n > 50),
            other => panic!("expected HRR WriteOutput after retry, got {other:?}"),
        }
        assert!(slot.state == HsState::AwaitSecondClientHello);
    }

    fn build_flex_client_hello(
        groups: &[u16],
        shares: &[(u16, &[u8])],
        alpn: Option<&[u8]>,
        session_id: &[u8],
        psk: Option<(&[u8], &[u8; 32], &dyn SymCrypto)>,
    ) -> Vec<u8> {
        let mut exts = Vec::new();
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        let sg_len = (groups.len() * 2) as u16;
        exts.extend_from_slice(&[0x00, 0x0a]);
        exts.extend_from_slice(&(sg_len + 2).to_be_bytes());
        exts.extend_from_slice(&sg_len.to_be_bytes());
        for &g in groups {
            exts.extend_from_slice(&g.to_be_bytes());
        }
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        let ks_len: usize = shares.iter().map(|(_, s)| 4 + s.len()).sum();
        exts.extend_from_slice(&[0x00, 0x33]);
        exts.extend_from_slice(&((ks_len + 2) as u16).to_be_bytes());
        exts.extend_from_slice(&(ks_len as u16).to_be_bytes());
        for &(g, s) in shares {
            exts.extend_from_slice(&g.to_be_bytes());
            exts.extend_from_slice(&(s.len() as u16).to_be_bytes());
            exts.extend_from_slice(s);
        }
        exts.extend_from_slice(&[0x00, 0x2d, 0x00, 0x02, 0x01, 0x01]);
        if let Some(proto) = alpn {
            let list_len = (1 + proto.len()) as u16;
            let ext_len = 2 + list_len;
            exts.extend_from_slice(&EXT_ALPN.to_be_bytes());
            exts.extend_from_slice(&ext_len.to_be_bytes());
            exts.extend_from_slice(&list_len.to_be_bytes());
            exts.push(proto.len() as u8);
            exts.extend_from_slice(proto);
        }
        let binder_placeholder_off = if let Some((id, _, _)) = psk {
            let id_entry_len = 2 + id.len() + 4;
            let binders_len = 1 + 32;
            let psk_ext_len = 2 + id_entry_len + 2 + binders_len;
            exts.extend_from_slice(&EXT_PRE_SHARED_KEY.to_be_bytes());
            exts.extend_from_slice(&(psk_ext_len as u16).to_be_bytes());
            exts.extend_from_slice(&(id_entry_len as u16).to_be_bytes());
            exts.extend_from_slice(&(id.len() as u16).to_be_bytes());
            exts.extend_from_slice(id);
            exts.extend_from_slice(&0u32.to_be_bytes());
            let off_in_exts = exts.len();
            exts.extend_from_slice(&(binders_len as u16).to_be_bytes());
            exts.push(32);
            exts.extend_from_slice(&[0u8; 32]);
            Some(off_in_exts)
        } else {
            None
        };

        let mut body = Vec::new();
        body.extend_from_slice(&[0x03, 0x03]);
        body.extend_from_slice(&[0xAAu8; 32]);
        body.push(session_id.len() as u8);
        body.extend_from_slice(session_id);
        body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        body.extend_from_slice(&[0x01, 0x00]);
        body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        let exts_start = 4 + body.len();
        body.extend_from_slice(&exts);

        let mut msg = Vec::with_capacity(4 + body.len());
        msg.push(0x01);
        msg.push(((body.len() >> 16) & 0xff) as u8);
        msg.push(((body.len() >> 8) & 0xff) as u8);
        msg.push((body.len() & 0xff) as u8);
        msg.extend_from_slice(&body);

        if let (Some((_, psk_val, sym)), Some(rel_off)) = (psk, binder_placeholder_off) {
            let binders_off = exts_start + rel_off;
            let early = hkdf_extract(sym, &[0u8; 32], psk_val);
            let binder_key = derive_secret(sym, &early, b"res binder", &EMPTY_SHA256);
            let fin_key = hkdf_expand_label::<32>(sym, &binder_key, b"finished", b"");
            let trunc_hash = sym.sha256(&msg[..binders_off]);
            let binder = hmac_sha256(sym, &fin_key, &trunc_hash);
            msg[binders_off + 3..binders_off + 35].copy_from_slice(&binder);
        }
        msg
    }

    struct CountingMockMlkem {
        calls: usize,
    }

    impl Mlkem768Encaps for CountingMockMlkem {
        fn encaps(
            &mut self,
            _ek: &[u8; MLKEM768_EK_LEN],
            _m: &[u8; 32],
            ct_out: &mut [u8; MLKEM768_CT_LEN],
            ss_out: &mut [u8; MLKEM768_SS_LEN],
        ) -> Result<(), CryptoError> {
            self.calls += 1;
            ct_out.fill(0x55);
            ss_out.fill(0x66);
            Ok(())
        }
    }

    #[test]
    fn neon19_med03_no_mlkem768_never_selects_or_hrrs_0x11ec() {
        let cert_der = [0x30u8; 64];
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        let mut sym = RecordingSwSym::new(0x12);
        let mut scratch = RecordScratch::new();
        let mut tx = [0u8; 4096];

        let mut no_mlkem = bao_traits::NoMlkem768;
        assert!(!no_mlkem.is_available());
        assert!(CountingMockMlkem { calls: 0 }.is_available());

        let valid_x25519 = [0x77u8; 32];
        let mut valid_pq = [0u8; 1216];
        valid_pq[1184..1216].copy_from_slice(&valid_x25519);

        // 1. Both 0x11EC + X25519 offered with shares + Some(&mut NoMlkem768) -> selects X25519!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let ch = build_flex_client_hello(
                &[GROUP_X25519MLKEM768, GROUP_X25519],
                &[(GROUP_X25519MLKEM768, &valid_pq), (GROUP_X25519, &valid_x25519)],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            let res = slot
                .poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut no_mlkem),
                )
                .unwrap();
            assert!(matches!(res, HandshakePoll::WriteOutput(_)));
            assert!(!slot.is_pq_hybrid());
            assert_eq!(slot.negotiated_group(), GROUP_X25519);
        }

        // 2. Empty shares + [0x11EC, X25519] + Some(&mut NoMlkem768) -> HRR for X25519 (NOT 0x11EC)!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let ch = build_flex_client_hello(
                &[GROUP_X25519MLKEM768, GROUP_X25519],
                &[],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            let n = match slot
                .poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut no_mlkem),
                )
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected X25519 HRR, got {other:?}"),
            };
            assert!(!slot.is_pq_hybrid());
            assert_eq!(slot.negotiated_group(), GROUP_X25519);
            assert_eq!(&tx[n - 2..n], &GROUP_X25519.to_be_bytes());
        }

        // 3. Only 0x11EC in supported_groups + Some(&mut NoMlkem768) -> HandshakeFailure!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let ch = build_flex_client_hello(
                &[GROUP_X25519MLKEM768],
                &[(GROUP_X25519MLKEM768, &valid_pq)],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            assert_eq!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut no_mlkem),
                )
                .unwrap_err(),
                TlsError::HandshakeFailure
            );
        }
    }

    #[test]
    fn neon19_med01_hrr_ch2_requires_exact_single_key_share_entry() {
        let cert_der = [0x30u8; 64];
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        let mut sym = RecordingSwSym::new(0x23);
        let mut scratch = RecordScratch::new();
        let mut tx = [0u8; 4096];

        let valid_x25519 = [0x77u8; 32];
        let dummy_p256 = [0x04u8; 65];
        let mut valid_pq = [0u8; 1216];
        valid_pq[1184..1216].copy_from_slice(&valid_x25519);

        // 1. After X25519 HRR, CH2 with 2 shares (even including valid X25519) -> IllegalParameter!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let ch1 = build_flex_client_hello(&[GROUP_X25519], &[], Some(b"http/1.1"), &[], None);
            slot.feed_wire(&wrap_hs_record(&ch1)).unwrap();
            assert!(matches!(
                slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                    .unwrap(),
                HandshakePoll::WriteOutput(_)
            ));
            let ch2_two = build_flex_client_hello(
                &[GROUP_X25519],
                &[(GROUP_X25519, &valid_x25519), (0x0017, &dummy_p256)],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch2_two)).unwrap();
            assert_eq!(
                slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                    .unwrap_err(),
                TlsError::IllegalParameter
            );
        }

        // 2. After 0x11EC HRR, CH2 with 2 shares (0x11EC + X25519) -> IllegalParameter!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let mut mlkem = CountingMockMlkem { calls: 0 };
            let ch1 = build_flex_client_hello(
                &[GROUP_X25519, GROUP_X25519MLKEM768],
                &[],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch1)).unwrap();
            assert!(matches!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap(),
                HandshakePoll::WriteOutput(_)
            ));
            assert_eq!(slot.negotiated_group(), GROUP_X25519MLKEM768);
            let ch2_two = build_flex_client_hello(
                &[GROUP_X25519, GROUP_X25519MLKEM768],
                &[(GROUP_X25519MLKEM768, &valid_pq), (GROUP_X25519, &valid_x25519)],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch2_two)).unwrap();
            assert_eq!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap_err(),
                TlsError::IllegalParameter
            );
            assert_eq!(mlkem.calls, 0);
        }
    }

    #[test]
    fn neon19_med02_hrr_buffer_too_small_scrubs_stale_psk_and_hrr_state() {
        let cert_der = [0x30u8; 128];
        let chain = [cert_der.as_slice()];
        let tk = TicketKey::from_raw_key([0x55u8; 16]);
        let mut cfg = ServerConfig::new(&chain);
        cfg.ticket_key = Some(&tk);
        cfg.ticket_lifetime_secs = 60;
        cfg.now_unix_secs = 1_700_000_000;

        let mut sym = RecordingSwSym::new(0x34);
        let rms = [0x99u8; 32];
        let mut nst = [0u8; NST_MSG_LEN];
        build_new_session_ticket(&mut sym, &tk, &cfg, &rms, SelectedAlpn::Http11, &mut nst).unwrap();
        let tkt_nonce = &nst[13..21];
        let tkt_id = &nst[23..103];
        let psk = hkdf_expand_label::<32>(&sym, &rms, b"resumption", tkt_nonce);

        let sid = [0xABu8; 16];
        let ch1 = build_flex_client_hello(
            &[GROUP_X25519MLKEM768, GROUP_X25519],
            &[],
            Some(b"http/1.1"),
            &sid,
            Some((tkt_id, &psk, &sym)),
        );

        let mut slot = HandshakeSlot::new();
        let mut x = DelayedMockCrypto::new(0, 0);
        let mut p = DelayedMockCrypto::new(0, 0);
        let mut mlkem = CountingMockMlkem { calls: 0 };
        let mut scratch = RecordScratch::new();
        slot.feed_wire(&wrap_hs_record(&ch1)).unwrap();

        // First attempt hits BufferTooSmall during HRR after PSK resumption succeeded on CH1!
        let mut tiny = [0u8; 16];
        assert_eq!(
            slot.poll_with_mlkem(
                &cfg,
                &mut x,
                &mut p,
                &mut sym,
                &mut scratch,
                &mut tiny,
                Some(&mut mlkem),
            )
            .unwrap_err(),
            TlsError::BufferTooSmall
        );
        assert!(slot.state == HsState::AwaitClientHello);
        assert_eq!(
            slot.flags
                & (HS_FLAG_PSK_RESUMED
                    | HS_FLAG_PQ_MLKEM768
                    | HS_FLAG_SKIP_EARLY_DATA
                    | HS_FLAG_ACCEPT_PSK_DHE),
            0,
            "All transient CH1/PSK/HRR flags MUST be cleared on BufferTooSmall"
        );
        assert_eq!(slot.early_secret, [0u8; 32]);
        assert_eq!(slot.cert_hash, [0u8; 32]);

        // Now expire the ticket before retrying with a full buffer!
        cfg.now_unix_secs += 120;
        let mut tx = [0u8; 4096];
        let hrr_n = match slot
            .poll_with_mlkem(
                &cfg,
                &mut x,
                &mut p,
                &mut sym,
                &mut scratch,
                &mut tx,
                Some(&mut mlkem),
            )
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected HRR WriteOutput on retry, got {other:?}"),
        };
        assert!(hrr_n > 50);
        assert!(slot.state == HsState::AwaitSecondClientHello);
        assert_eq!(
            slot.flags & HS_FLAG_PSK_RESUMED,
            0,
            "Retry after ticket expiry MUST NOT retain stale HS_FLAG_PSK_RESUMED"
        );
        assert_eq!(slot.cert_hash, [0u8; 32]);

        // CH2 (no PSK, valid 0x11EC share) completes full handshake cleanly!
        let mut valid_pq = [0u8; 1216];
        valid_pq[1184..1216].copy_from_slice(&[0x77u8; 32]);
        let ch2 = build_flex_client_hello(
            &[GROUP_X25519MLKEM768, GROUP_X25519],
            &[(GROUP_X25519MLKEM768, &valid_pq)],
            Some(b"http/1.1"),
            &sid,
            None,
        );
        slot.feed_wire(&wrap_hs_record(&ch2)).unwrap();
        assert!(matches!(
            slot.poll_with_mlkem(
                &cfg,
                &mut x,
                &mut p,
                &mut sym,
                &mut scratch,
                &mut tx,
                Some(&mut mlkem),
            )
            .unwrap(),
            HandshakePoll::WriteOutput(_)
        ));
        assert!(slot.is_awaiting_client_finished());
        assert_eq!(slot.flags & HS_FLAG_PSK_RESUMED, 0);
        assert_eq!(mlkem.calls, 1);
    }

    #[test]
    fn neon18_med1_med2_unselected_bad_share_len_ignored_and_hrr_prefers_pq() {
        let cert_der = [0x30u8; 64];
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        let mut sym = RecordingSwSym::new(0x45);
        let mut scratch = RecordScratch::new();
        let mut tx = [0u8; 4096];

        let valid_x25519 = [0x77u8; 32];
        let bad_x25519 = [0x77u8; 31];
        let mut valid_pq = [0u8; 1216];
        valid_pq[1184..1216].copy_from_slice(&valid_x25519);
        let bad_pq = [0x22u8; 1215];

        // 1. Unselected bad-length 0x11EC (1215 B) with valid X25519 when mlkem=None -> succeeds!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let ch = build_flex_client_hello(
                &[GROUP_X25519MLKEM768, GROUP_X25519],
                &[(GROUP_X25519MLKEM768, &bad_pq), (GROUP_X25519, &valid_x25519)],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            assert!(matches!(
                slot.poll(&cfg, &mut x, &mut p, &mut sym, &mut scratch, &mut tx)
                    .unwrap(),
                HandshakePoll::WriteOutput(_)
            ));
            assert_eq!(slot.negotiated_group(), GROUP_X25519);
        }

        // 2. Unselected bad-length X25519 (31 B) with valid 0x11EC when mlkem=Some -> succeeds!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let mut mlkem = CountingMockMlkem { calls: 0 };
            let ch = build_flex_client_hello(
                &[GROUP_X25519MLKEM768, GROUP_X25519],
                &[(GROUP_X25519MLKEM768, &valid_pq), (GROUP_X25519, &bad_x25519)],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            assert!(matches!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap(),
                HandshakePoll::WriteOutput(_)
            ));
            assert_eq!(slot.negotiated_group(), GROUP_X25519MLKEM768);
            assert_eq!(mlkem.calls, 1);
        }

        // 3. Selected bad-length 0x11EC (1215 B) -> IllegalParameter!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let mut mlkem = CountingMockMlkem { calls: 0 };
            let ch = build_flex_client_hello(
                &[GROUP_X25519MLKEM768],
                &[(GROUP_X25519MLKEM768, &bad_pq)],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            assert_eq!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap_err(),
                TlsError::IllegalParameter
            );
            assert_eq!(mlkem.calls, 0);
        }

        // 4. HRR preference (MED-2): X25519 listed BEFORE 0x11EC, no usable share -> HRR picks 0x11EC!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let mut mlkem = CountingMockMlkem { calls: 0 };
            let ch = build_flex_client_hello(
                &[GROUP_X25519, GROUP_X25519MLKEM768],
                &[(0x0017, &[0x04u8; 65])],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            let n = match slot
                .poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected PQ HRR, got {other:?}"),
            };
            assert_eq!(slot.negotiated_group(), GROUP_X25519MLKEM768);
            assert_eq!(&tx[n - 2..n], &GROUP_X25519MLKEM768.to_be_bytes());
        }

        // 5. Offered X25519 share + 0x11EC in supported_groups -> 1-RTT X25519 (avoids extra HRR RTT)!
        {
            let mut slot = HandshakeSlot::new();
            let mut x = DelayedMockCrypto::new(0, 0);
            let mut p = DelayedMockCrypto::new(0, 0);
            let mut mlkem = CountingMockMlkem { calls: 0 };
            let ch = build_flex_client_hello(
                &[GROUP_X25519MLKEM768, GROUP_X25519],
                &[(GROUP_X25519, &valid_x25519)],
                Some(b"http/1.1"),
                &[],
                None,
            );
            slot.feed_wire(&wrap_hs_record(&ch)).unwrap();
            assert!(matches!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap(),
                HandshakePoll::WriteOutput(_)
            ));
            assert!(slot.is_awaiting_client_finished());
            assert_eq!(slot.negotiated_group(), GROUP_X25519);
            assert_eq!(mlkem.calls, 0);
        }
    }

    #[test]
    fn neon19_low01_pre_crypto_ct_ek_modulus_check_and_boundaries() {
        // 1. Exact boundary check across all 384 triplets (768 12-bit coefficients).
        let mut ek = [0u8; MLKEM768_EK_LEN];
        assert!(is_valid_mlkem768_ek_ct(&ek));

        // Fill all 768 coefficients with max valid value 3328 (0xD00):
        // c0 = 0xD00 -> b0 = 0x00, b1[3:0] = 0x0D; c1 = 0xD00 -> b1[7:4] = 0x00, b2 = 0xD0.
        for chunk in ek[..1152].chunks_exact_mut(3) {
            chunk[0] = 0x00;
            chunk[1] = 0x0d;
            chunk[2] = 0xd0;
        }
        // Trailing 32-byte rho seed (ek[1152..1184]) is arbitrary bytes (0xFF must be accepted).
        ek[1152..1184].fill(0xff);
        assert!(is_valid_mlkem768_ek_ct(&ek));

        // Perturb c0 = 3329 (0xD01) and c1 = 3329 (0xD01) at first, middle, and last triplets.
        for triplet in [0usize, 191, 383] {
            let base = triplet * 3;
            let mut bad_c0 = ek;
            bad_c0[base] = 0x01;
            bad_c0[base + 1] = 0x0d;
            assert!(!is_valid_mlkem768_ek_ct(&bad_c0), "c0=3329 at triplet {triplet}");

            let mut bad_c1 = ek;
            bad_c1[base + 1] = 0x1d; // c0 = 0xD00 (ok), c1_lo = 1
            bad_c1[base + 2] = 0xd0; // c1 = 0xD01 = 3329 (bad)
            assert!(!is_valid_mlkem768_ek_ct(&bad_c1), "c1=3329 at triplet {triplet}");
        }

        // 2. End-to-end HandshakeSlot check: invalid ek rejects BEFORE touching X25519, CSPRNG, or ML-KEM!
        struct TrapCrypto {
            gen_calls: usize,
            submit_calls: usize,
            rng_calls: usize,
        }
        impl AsyncX25519 for TrapCrypto {
            fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
                self.gen_calls += 1;
                Ok(([0x33u8; 32], [0x44u8; 32]))
            }
            fn submit_x25519(&mut self, _sk: &[u8; 32], _pk: &[u8; 32]) -> Result<JobId, CryptoError> {
                self.submit_calls += 1;
                Ok(JobId(1))
            }
            fn poll_x25519(&mut self, _id: JobId) -> CryptoPoll<[u8; 32]> {
                CryptoPoll::Pending
            }
            fn cancel_x25519(&mut self, _id: JobId) {}
            fn queue_depth(&self) -> usize {
                0
            }
            fn queue_capacity(&self) -> usize {
                4
            }
        }
        impl SymCrypto for TrapCrypto {
            fn fill_random(&mut self, _out: &mut [u8]) -> Result<(), CryptoError> {
                self.rng_calls += 1;
                Ok(())
            }
            fn sha256(&self, data: &[u8]) -> [u8; 32] {
                DummySym.sha256(data)
            }
            fn aes128_gcm_encrypt_in_place(
                &self,
                k: &[u8; 16],
                n: &[u8; 12],
                a: &[u8],
                b: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                DummySym.aes128_gcm_encrypt_in_place(k, n, a, b)
            }
            fn aes128_gcm_decrypt_in_place(
                &self,
                k: &[u8; 16],
                n: &[u8; 12],
                a: &[u8],
                b: &mut [u8],
                t: &[u8; 16],
            ) -> Result<(), CryptoError> {
                DummySym.aes128_gcm_decrypt_in_place(k, n, a, b, t)
            }
        }

        let cert_der = [0x30u8; 64];
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        let mut bad_share = [0u8; 1216];
        bad_share[1149] = 0x01; // last triplet c0 = 3329
        bad_share[1150] = 0x0d;
        bad_share[1184..1216].copy_from_slice(&[0x77u8; 32]);
        let ch = build_flex_client_hello(
            &[GROUP_X25519MLKEM768],
            &[(GROUP_X25519MLKEM768, &bad_share)],
            Some(b"http/1.1"),
            &[],
            None,
        );

        let mut trap_x = TrapCrypto {
            gen_calls: 0,
            submit_calls: 0,
            rng_calls: 0,
        };
        let mut trap_sym = TrapCrypto {
            gen_calls: 0,
            submit_calls: 0,
            rng_calls: 0,
        };
        let mut p = DelayedMockCrypto::new(0, 0);
        let mut mlkem = CountingMockMlkem { calls: 0 };
        let mut scratch = RecordScratch::new();
        let mut tx = [0u8; 4096];
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs_record(&ch)).unwrap();

        assert_eq!(
            slot.poll_with_mlkem(
                &cfg,
                &mut trap_x,
                &mut p,
                &mut trap_sym,
                &mut scratch,
                &mut tx,
                Some(&mut mlkem),
            )
            .unwrap_err(),
            TlsError::IllegalParameter
        );
        assert_eq!(trap_x.gen_calls, 0, "must reject invalid ek before generate_ephemeral");
        assert_eq!(trap_x.submit_calls, 0, "must reject invalid ek before submit_x25519");
        assert_eq!(trap_sym.rng_calls, 0, "must reject invalid ek before CSPRNG");
        assert_eq!(mlkem.calls, 0, "must reject invalid ek before mlkem.encaps");
    }

    #[test]
    fn neon19_low04_th_sh_zeroized_in_clear_secrets() {
        let mut slot = HandshakeSlot::new();
        slot.th_sh = [0xA5u8; 32];
        slot.clear_secrets();
        assert_eq!(slot.th_sh, [0u8; 32], "clear_secrets() MUST zeroize th_sh");

        let mut slot2 = HandshakeSlot::new();
        slot2.th_sh = [0x5Au8; 32];
        slot2.poison_on_error(TlsError::IllegalParameter, None);
        assert_eq!(slot2.th_sh, [0u8; 32], "poison_on_error() MUST zeroize th_sh");
    }

    #[test]
    fn helium95_low03_is_likely_pq_client_hello_no_false_positives_on_padded_classic() {
        // 1. Padded classic X25519 ClientHello (> 1,500 B) must return `false`!
        let x_share = [0x33u8; 32];
        let pad_ext = {
            let mut v = Vec::with_capacity(4 + 1400);
            v.extend_from_slice(&0x0015u16.to_be_bytes()); // TLS padding extension
            v.extend_from_slice(&1400u16.to_be_bytes());
            v.resize(4 + 1400, 0x00);
            v
        };
        let padded_classic_ch = build_flex_client_hello(
            &[GROUP_X25519],
            &[(GROUP_X25519, &x_share)],
            Some(b"http/1.1"),
            &pad_ext,
            None,
        );
        assert!(padded_classic_ch.len() > 1450);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs_record(&padded_classic_ch)).unwrap();
        assert!(
            !slot.is_likely_pq_client_hello(),
            "padded classic X25519 ClientHello must NOT be classified as PQ!"
        );

        // 2. Short HRR-only ClientHello (lists 0x11EC in supported_groups but no 0x11EC share) -> `false`.
        let hrr_only_ch = build_flex_client_hello(
            &[GROUP_X25519MLKEM768, GROUP_X25519],
            &[],
            Some(b"http/1.1"),
            &[],
            None,
        );
        let mut slot_hrr = HandshakeSlot::new();
        slot_hrr.feed_wire(&wrap_hs_record(&hrr_only_ch)).unwrap();
        assert!(!slot_hrr.is_likely_pq_client_hello());

        // 3. Real X25519MLKEM768 ClientHello (1,216 B key_share) -> `true`!
        let pq_share = [0x11u8; X25519MLKEM768_CLIENT_SHARE_LEN];
        let pq_ch = build_flex_client_hello(
            &[GROUP_X25519MLKEM768, GROUP_X25519],
            &[(GROUP_X25519MLKEM768, &pq_share)],
            Some(b"http/1.1"),
            &[],
            None,
        );
        let mut slot_pq = HandshakeSlot::new();
        slot_pq.feed_wire(&wrap_hs_record(&pq_ch)).unwrap();
        assert!(slot_pq.is_likely_pq_client_hello());

        // 4. Already-negotiated post-HRR PQ slot -> `true`.
        let mut slot_post_hrr = HandshakeSlot::new();
        slot_post_hrr.flags |= HS_FLAG_PQ_MLKEM768;
        assert!(slot_post_hrr.is_likely_pq_client_hello());
    }

    #[test]
    fn neon34_rank1_pq_early_poll_and_rank6_ee_wire() {
        // 1. Verify pre-encoded EncryptedExtensions wire bytes for all SelectedAlpn variants.
        assert_eq!(
            encrypted_extensions_wire(SelectedAlpn::None),
            &[0x08, 0x00, 0x00, 0x02, 0x00, 0x00]
        );
        assert_eq!(
            encrypted_extensions_wire(SelectedAlpn::Http11),
            &[
                0x08, 0x00, 0x00, 0x11, 0x00, 0x0f, 0x00, 0x10, 0x00, 0x0b, 0x00, 0x09, 0x08,
                b'h', b't', b't', b'p', b'/', b'1', b'.', b'1'
            ]
        );
        assert_eq!(
            encrypted_extensions_wire(SelectedAlpn::AcmeTls1),
            &[
                0x08, 0x00, 0x00, 0x13, 0x00, 0x11, 0x00, 0x10, 0x00, 0x0d, 0x00, 0x0b, 0x0a,
                b'a', b'c', b'm', b'e', b'-', b't', b'l', b's', b'/', b'1'
            ]
        );

        // 2. Shared event log verifying Rank 1 ordering:
        //    submit_x25519 -> fill_random(server_random) -> mlkem.encaps -> poll_x25519.
        use std::rc::Rc;
        let log: Rc<RefCell<Vec<&'static str>>> = Rc::new(RefCell::new(Vec::new()));

        struct TraceX25519 {
            log: Rc<RefCell<Vec<&'static str>>>,
            outcome: CryptoPoll<[u8; 32]>,
            pending_before_ready: usize,
            poll_calls: usize,
            cancel_calls: usize,
        }
        impl AsyncX25519 for TraceX25519 {
            fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
                Ok(([0x33u8; 32], [0x44u8; 32]))
            }
            fn submit_x25519(&mut self, _sk: &[u8; 32], _pk: &[u8; 32]) -> Result<JobId, CryptoError> {
                self.log.borrow_mut().push("submit_x25519");
                Ok(JobId(7))
            }
            fn poll_x25519(&mut self, _id: JobId) -> CryptoPoll<[u8; 32]> {
                self.log.borrow_mut().push("poll_x25519");
                self.poll_calls += 1;
                if self.pending_before_ready > 0 {
                    self.pending_before_ready -= 1;
                    return CryptoPoll::Pending;
                }
                self.outcome
            }
            fn cancel_x25519(&mut self, _id: JobId) {
                self.cancel_calls += 1;
            }
            fn queue_depth(&self) -> usize {
                0
            }
            fn queue_capacity(&self) -> usize {
                4
            }
        }
        struct TraceSym {
            log: Rc<RefCell<Vec<&'static str>>>,
        }
        impl SymCrypto for TraceSym {
            fn sha256(&self, data: &[u8]) -> [u8; 32] {
                DummySym.sha256(data)
            }
            fn aes128_gcm_encrypt_in_place(
                &self,
                k: &[u8; 16],
                n: &[u8; 12],
                a: &[u8],
                b: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                DummySym.aes128_gcm_encrypt_in_place(k, n, a, b)
            }
            fn aes128_gcm_decrypt_in_place(
                &self,
                k: &[u8; 16],
                n: &[u8; 12],
                a: &[u8],
                b: &mut [u8],
                t: &[u8; 16],
            ) -> Result<(), CryptoError> {
                DummySym.aes128_gcm_decrypt_in_place(k, n, a, b, t)
            }
            fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
                self.log.borrow_mut().push("fill_random");
                DummySym.fill_random(out)
            }
        }
        struct TraceMlkem {
            log: Rc<RefCell<Vec<&'static str>>>,
        }
        impl Mlkem768Encaps for TraceMlkem {
            fn encaps(
                &mut self,
                _ek: &[u8; MLKEM768_EK_LEN],
                _m: &[u8; 32],
                ct_out: &mut [u8; MLKEM768_CT_LEN],
                ss_out: &mut [u8; MLKEM768_SS_LEN],
            ) -> Result<(), CryptoError> {
                self.log.borrow_mut().push("mlkem_encaps");
                ct_out.fill(0xAB);
                ss_out.fill(0xCD);
                Ok(())
            }
        }

        let cert_der = [0x30u8; 64];
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        let mut pq_share = [0u8; X25519MLKEM768_CLIENT_SHARE_LEN];
        pq_share[1184..1216].copy_from_slice(&[0x77u8; 32]);
        let pq_ch = build_flex_client_hello(
            &[GROUP_X25519MLKEM768, GROUP_X25519],
            &[(GROUP_X25519MLKEM768, &pq_share)],
            Some(b"http/1.1"),
            &[],
            None,
        );
        let plain_ch = build_flex_client_hello(
            &[GROUP_X25519],
            &[(GROUP_X25519, &[0x77u8; 32])],
            Some(b"http/1.1"),
            &[],
            None,
        );

        // 2a. PQ with immediate Ready: submit_x25519 -> fill_random(server_random) -> fill_random(m)
        //     -> mlkem_encaps -> poll_x25519 (ONCE, never re-polled in poll_waiting_crypto!).
        {
            log.borrow_mut().clear();
            let mut x = TraceX25519 {
                log: Rc::clone(&log),
                outcome: CryptoPoll::Ready(Ok([0x55u8; 32])),
                pending_before_ready: 0,
                poll_calls: 0,
                cancel_calls: 0,
            };
            let mut sym = TraceSym {
                log: Rc::clone(&log),
            };
            let mut mlkem = TraceMlkem {
                log: Rc::clone(&log),
            };
            let mut p = DelayedMockCrypto::new(0, 1); // P-256 still pending
            let mut scratch = RecordScratch::new();
            let mut tx = [0u8; 4096];
            let mut slot = HandshakeSlot::new();
            slot.enable_early_cert_flight();
            slot.feed_wire(&wrap_hs_record(&pq_ch)).unwrap();
            // Early cert flight emits Part 1 in the VERY FIRST poll_with_mlkem() turn!
            assert!(matches!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap(),
                HandshakePoll::WriteOutput(_)
            ));
            assert_eq!(x.poll_calls, 1, "Ready early poll must not re-poll in poll_waiting_crypto");
            assert_eq!(
                log.borrow().as_slice(),
                &[
                    "submit_x25519",
                    "fill_random",
                    "fill_random",
                    "mlkem_encaps",
                    "poll_x25519"
                ]
            );
        }

        // 2b. PQ with 1 Pending (simulating SCE PKE Phase 2 kick after mlkem_encaps, then Ready in
        //     poll_waiting_crypto): completes in 1 poll_with_mlkem() call with 2 poll_x25519 calls.
        {
            log.borrow_mut().clear();
            let mut x = TraceX25519 {
                log: Rc::clone(&log),
                outcome: CryptoPoll::Ready(Ok([0x55u8; 32])),
                pending_before_ready: 1,
                poll_calls: 0,
                cancel_calls: 0,
            };
            let mut sym = TraceSym {
                log: Rc::clone(&log),
            };
            let mut mlkem = TraceMlkem {
                log: Rc::clone(&log),
            };
            let mut p = DelayedMockCrypto::new(0, 0);
            let mut scratch = RecordScratch::new();
            let mut tx = [0u8; 4096];
            let mut slot = HandshakeSlot::new();
            slot.feed_wire(&wrap_hs_record(&pq_ch)).unwrap();
            assert!(matches!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap(),
                HandshakePoll::WriteOutput(_)
            ));
            assert_eq!(x.poll_calls, 2);
        }

        // 2c. PQ early poll returning all-zero shared secret or InvalidInput -> IllegalParameter,
        //     zero cancel_x25519 calls on already-completed job.
        for bad_outcome in [
            CryptoPoll::Ready(Ok([0u8; 32])),
            CryptoPoll::Ready(Err(CryptoError::InvalidInput)),
        ] {
            let mut x = TraceX25519 {
                log: Rc::clone(&log),
                outcome: bad_outcome,
                pending_before_ready: 0,
                poll_calls: 0,
                cancel_calls: 0,
            };
            let mut sym = TraceSym {
                log: Rc::clone(&log),
            };
            let mut mlkem = TraceMlkem {
                log: Rc::clone(&log),
            };
            let mut p = DelayedMockCrypto::new(0, 0);
            let mut scratch = RecordScratch::new();
            let mut tx = [0u8; 4096];
            let mut slot = HandshakeSlot::new();
            slot.feed_wire(&wrap_hs_record(&pq_ch)).unwrap();
            assert_eq!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap_err(),
                TlsError::IllegalParameter
            );
            assert_eq!(x.poll_calls, 1);
            assert_eq!(x.cancel_calls, 0);
        }

        // 2d. Plain X25519 is untouched: poll_x25519 is called only ONCE (in poll_waiting_crypto).
        {
            log.borrow_mut().clear();
            let mut x = TraceX25519 {
                log: Rc::clone(&log),
                outcome: CryptoPoll::Pending,
                pending_before_ready: 1,
                poll_calls: 0,
                cancel_calls: 0,
            };
            let mut sym = TraceSym {
                log: Rc::clone(&log),
            };
            let mut mlkem = TraceMlkem {
                log: Rc::clone(&log),
            };
            let mut p = DelayedMockCrypto::new(0, 0);
            let mut scratch = RecordScratch::new();
            let mut tx = [0u8; 4096];
            let mut slot = HandshakeSlot::new();
            slot.feed_wire(&wrap_hs_record(&plain_ch)).unwrap();
            assert!(matches!(
                slot.poll_with_mlkem(
                    &cfg,
                    &mut x,
                    &mut p,
                    &mut sym,
                    &mut scratch,
                    &mut tx,
                    Some(&mut mlkem),
                )
                .unwrap(),
                HandshakePoll::PendingX25519(_)
            ));
            assert_eq!(x.poll_calls, 1);
            assert_eq!(
                log.borrow().as_slice(),
                &["submit_x25519", "fill_random", "poll_x25519"]
            );
        }
    }
}
