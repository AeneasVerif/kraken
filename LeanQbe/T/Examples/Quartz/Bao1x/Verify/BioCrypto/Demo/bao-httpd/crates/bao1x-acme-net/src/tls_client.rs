//! Sans-IO TLS 1.3 client built directly on `rustls` 0.23 (`UnbufferedClientConnection`)
//! + `rustls-webpki` 0.103 (`webpki::EndEntityCert::verify_for_usage`) with pinned
//! `ISRG Root X2` (P-384).
//!
//! ZERO hand-rolled TLS state machine, ZERO hand-rolled X.509 parser, ZERO RSA, ZERO CRL bloat,
//! ZERO `unsafe`.

use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;

use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::client::{ClientConfig, Resumption, UnbufferedClientConnection};
use rustls::pki_types::{CertificateDer, ServerName, TrustAnchor, UnixTime};
use rustls::unbuffered::{ConnectionState, EncodeError, EncryptError, UnbufferedStatus};
use rustls::{
    CertificateError, DigitallySignedStruct, Error, PeerMisbehaved, SignatureScheme, version,
};

use crate::tls_provider::{
    ECDSA_P256_SHA256, ECDSA_P384_SHA384, SUPPORTED_SIG_ALGS, SnapshotTimeProvider,
    acme_crypto_provider, is_sym_crypto_registered,
};

/// Pinned `ISRG Root X2` (ECDSA P-384, 543 B DER).
///
/// Both `acme-staging-v02.api.letsencrypt.org` and `acme-v02.api.letsencrypt.org`
/// serve `leaf (P-384/SHA-384) -> YE1 -> Root YE -> ISRG Root X2`, requiring ZERO RSA.
pub const ISRG_ROOT_X2_DER: &[u8] = include_bytes!("../certs/isrg_root_x2.der");

/// Maximum certificate chain length (`1 leaf + <= 4 intermediates`) passed to `rustls-webpki`.
///
/// Bounds P-384 verification stack depth (`DEP-01`). Real Let's Encrypt serves 4 certs.
pub const MAX_CERT_CHAIN_LEN: usize = 5;
/// Maximum DER size of any single certificate in a server chain (8 KiB).
pub const MAX_SINGLE_CERT_DER_BYTES: usize = 8_192;

/// Maximum single encoded TLS wire record buffer (16 KiB plaintext + framing + alert slack).
const MAX_TLS_ENCODE_BUF: usize = 18_432;
/// Maximum decrypted plaintext bytes buffered in a single ACME HTTP response (32 KiB,
/// matching `MAX_HTTP_BODY_BYTES`, `MED-3`).
pub const MAX_TLS_APP_RX_BYTES: usize = 32_768;
/// Maximum application data chunk encrypted per `WriteTraffic::encrypt` call.
const MAX_APP_CHUNK: usize = 4_096;

/// Pinned DER root CA trust anchors for outbound ACME TLS 1.3 verification.
#[derive(Debug, Clone)]
pub struct TrustAnchors {
    roots_der: Vec<Vec<u8>>,
}

impl Default for TrustAnchors {
    fn default() -> Self {
        Self::isrg_x2()
    }
}

impl TrustAnchors {
    /// Pin `ISRG Root X2` (543 B DER) — covers Let's Encrypt Staging and Production with zero RSA.
    pub fn isrg_x2() -> Self {
        Self {
            roots_der: vec![ISRG_ROOT_X2_DER.to_vec()],
        }
    }

    /// Pin an explicit list of DER-encoded CA root certificates (e.g. `bao-mock-ca`).
    pub fn from_der_certs(roots_der: Vec<Vec<u8>>) -> Self {
        Self { roots_der }
    }

    /// Return a copy with an additional DER root certificate appended.
    pub fn with_extra_root(mut self, root_der: Vec<u8>) -> Self {
        self.roots_der.push(root_der);
        self
    }

    pub fn is_empty(&self) -> bool {
        self.roots_der.is_empty()
    }

    pub fn len(&self) -> usize {
        self.roots_der.len()
    }

    fn to_trust_anchors(&self) -> Result<Vec<TrustAnchor<'static>>, TlsClientError> {
        if self.roots_der.is_empty() {
            return Err(TlsClientError::InvalidTrustAnchor);
        }
        let mut anchors = Vec::with_capacity(self.roots_der.len());
        for der in &self.roots_der {
            let cert = CertificateDer::from(der.as_slice());
            let anchor = webpki::anchor_from_trusted_cert(&cert)
                .map_err(|_| TlsClientError::InvalidTrustAnchor)?
                .to_owned();
            anchors.push(anchor);
        }
        Ok(anchors)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TlsClientError {
    InvalidServerName,
    InvalidTrustAnchor,
    RngFailed,
    ConfigFailed,
    /// Server certificate failed `notBefore`/`notAfter` time validity (`Expired` / `NotValidYet`).
    /// Surfaced distinctly so `AcmeNetRunner` can reset an untrusted UDP/123 SNTP clock and
    /// resync from the next NTP server (`XAUD-02-R2-01`).
    CertificateTimeInvalid,
    CertificateRejected,
    HandshakeFailed,
    RecordError,
    ResponseTooLarge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TlsIoStatus {
    /// Handshake still in progress; flush any `tx_cipher` and feed more `rx_cipher`.
    Handshaking,
    /// Handshake complete; application traffic flowing (flush `tx_cipher` / read `rx_cipher`).
    Active,
    /// Peer closed the TLS session cleanly (`close_notify`).
    PeerClosed,
}

/// Minimal CRL-free `ServerCertVerifier` built directly on `webpki::EndEntityCert::verify_for_usage`
/// (`Helium #93 R1`: avoids linking ~16 KiB of unused `webpki::crl` machinery from
/// `rustls::client::WebPkiServerVerifier`) while enforcing a strict certificate chain cap
/// (`<= MAX_CERT_CHAIN_LEN` = 5 certs, `<= MAX_SINGLE_CERT_DER_BYTES` per cert, `DEP-01`).
#[derive(Debug)]
pub struct BoundedChainServerVerifier {
    roots: Vec<TrustAnchor<'static>>,
}

impl BoundedChainServerVerifier {
    pub fn new(anchors: &TrustAnchors) -> Result<Self, TlsClientError> {
        Ok(Self {
            roots: anchors.to_trust_anchors()?,
        })
    }
}

impl ServerCertVerifier for BoundedChainServerVerifier {
    fn verify_server_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        intermediates: &[CertificateDer<'_>],
        server_name: &ServerName<'_>,
        _ocsp_response: &[u8],
        now: UnixTime,
    ) -> Result<ServerCertVerified, Error> {
        if intermediates.len() > MAX_CERT_CHAIN_LEN - 1 {
            return Err(Error::InvalidCertificate(CertificateError::BadEncoding));
        }
        if end_entity.as_ref().len() > MAX_SINGLE_CERT_DER_BYTES
            || intermediates
                .iter()
                .any(|c| c.as_ref().len() > MAX_SINGLE_CERT_DER_BYTES)
        {
            return Err(Error::InvalidCertificate(CertificateError::BadEncoding));
        }
        let cert = webpki::EndEntityCert::try_from(end_entity).map_err(map_webpki_err)?;
        cert.verify_for_usage(
            SUPPORTED_SIG_ALGS.all,
            &self.roots,
            intermediates,
            now,
            webpki::KeyUsage::server_auth(),
            None,
            None,
        )
        .map_err(map_webpki_err)?;
        cert.verify_is_valid_for_subject_name(server_name)
            .map_err(map_webpki_err)?;
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        _message: &[u8],
        _cert: &CertificateDer<'_>,
        _dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        // Outbound ACME client is strictly TLS 1.3 only.
        Err(PeerMisbehaved::SignedHandshakeWithUnadvertisedSigScheme.into())
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        let alg: &dyn rustls::pki_types::SignatureVerificationAlgorithm = match dss.scheme {
            SignatureScheme::ECDSA_NISTP384_SHA384 => &ECDSA_P384_SHA384,
            SignatureScheme::ECDSA_NISTP256_SHA256 => &ECDSA_P256_SHA256,
            _ => return Err(PeerMisbehaved::SignedHandshakeWithUnadvertisedSigScheme.into()),
        };
        let end_entity = webpki::EndEntityCert::try_from(cert).map_err(map_webpki_err)?;
        end_entity
            .verify_signature(alg, message, dss.signature())
            .map_err(map_webpki_err)?;
        Ok(HandshakeSignatureValid::assertion())
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        SUPPORTED_SIG_ALGS.supported_schemes()
    }
}

/// Reusable cached `Arc<rustls::ClientConfig>` paired with a live mutable Unix time anchor so
/// multiple outbound ACME HTTPS requests reuse one parsed root-anchor set and config without
/// freezing certificate verification time (`Helium #93 R1` / `Audit #77`).
pub(crate) struct CachedTlsConfig {
    config: Arc<ClientConfig>,
    time: Arc<SnapshotTimeProvider>,
}

impl CachedTlsConfig {
    pub(crate) fn new(anchors: &TrustAnchors, initial_unix_secs: u64) -> Result<Self, TlsClientError> {
        let provider = Arc::new(acme_crypto_provider());
        let time = Arc::new(SnapshotTimeProvider::new(initial_unix_secs));
        let verifier = Arc::new(BoundedChainServerVerifier::new(anchors)?);

        let time_provider: Arc<dyn rustls::time_provider::TimeProvider> = time.clone();
        let mut cfg = ClientConfig::builder_with_details(provider, time_provider)
            .with_protocol_versions(&[&version::TLS13])
            .map_err(|_| TlsClientError::ConfigFailed)?
            .dangerous()
            .with_custom_certificate_verifier(verifier)
            .with_no_client_auth();

        cfg.alpn_protocols = vec![b"http/1.1".to_vec()];
        cfg.resumption = Resumption::disabled();
        cfg.cert_compressors.clear();
        cfg.cert_decompressors.clear();
        cfg.enable_secret_extraction = false;

        Ok(Self {
            config: Arc::new(cfg),
            time,
        })
    }
}

/// Sans-IO TLS 1.3 client wrapping `rustls::client::UnbufferedClientConnection`.
pub struct TlsClient {
    conn: UnbufferedClientConnection,
    handshake_done: bool,
    peer_closed: bool,
}

impl TlsClient {
    /// Create a new TLS 1.3 client targeting `host` (DNS name or IP literal) verified against
    /// `anchors` at `unix_time_secs`. Requires a registered [`bao_traits::SymCrypto`] backend
    /// (fails closed with [`TlsClientError::RngFailed`] if none is registered).
    pub fn new(
        host: &str,
        anchors: &TrustAnchors,
        unix_time_secs: u64,
    ) -> Result<Self, TlsClientError> {
        if !is_sym_crypto_registered() {
            return Err(TlsClientError::RngFailed);
        }
        let cached = CachedTlsConfig::new(anchors, unix_time_secs)?;
        Self::with_cached_config(host, &cached, unix_time_secs)
    }

    /// Create a new TLS 1.3 client reusing a cached [`CachedTlsConfig`] with a fresh `unix_time_secs`.
    pub(crate) fn with_cached_config(
        host: &str,
        cached: &CachedTlsConfig,
        unix_time_secs: u64,
    ) -> Result<Self, TlsClientError> {
        if !is_sym_crypto_registered() {
            return Err(TlsClientError::RngFailed);
        }
        let server_name = ServerName::try_from(String::from(host))
            .map_err(|_| TlsClientError::InvalidServerName)?;
        cached.time.set(unix_time_secs);
        let conn = UnbufferedClientConnection::new(Arc::clone(&cached.config), server_name)
            .map_err(|_| TlsClientError::ConfigFailed)?;

        Ok(Self {
            conn,
            handshake_done: false,
            peer_closed: false,
        })
    }

    pub fn handshake_done(&self) -> bool {
        self.handshake_done
    }

    pub fn peer_closed(&self) -> bool {
        self.peer_closed
    }

    /// Advance the sans-IO TLS 1.3 state machine:
    /// - Consumes received ciphertext from `rx_cipher` (draining processed bytes).
    /// - Appends outgoing TLS records (handshake + encrypted `app_tx`) into `tx_cipher`.
    /// - Appends decrypted application plaintext into `app_rx`.
    pub fn poll_io(
        &mut self,
        rx_cipher: &mut Vec<u8>,
        tx_cipher: &mut Vec<u8>,
        app_tx: &mut &[u8],
        app_rx: &mut Vec<u8>,
    ) -> Result<TlsIoStatus, TlsClientError> {
        if self.peer_closed {
            return Ok(TlsIoStatus::PeerClosed);
        }

        // Bounded loop prevents infinite spinning on malformed peer records.
        for _ in 0..64 {
            let UnbufferedStatus { mut discard, state } =
                self.conn.process_tls_records(rx_cipher.as_mut_slice());

            let state = match state {
                Ok(s) => s,
                Err(err) => {
                    if discard > 0 {
                        let n = discard.min(rx_cipher.len());
                        rx_cipher.drain(..n);
                    }
                    return Err(map_rustls_err(err, self.handshake_done));
                }
            };

            let mut should_break = false;
            match state {
                ConnectionState::EncodeTlsData(mut enc) => {
                    encode_into_tx_cipher(tx_cipher, 1024, |buf| match enc.encode(buf) {
                        Ok(n) => Ok(n),
                        Err(EncodeError::InsufficientSize(req)) => Err(Some(req.required_size)),
                        Err(_) => Err(None),
                    })?;
                }
                ConnectionState::TransmitTlsData(tx) => {
                    // Already appended into `tx_cipher` in exact order; mark transmitted so
                    // rustls advances and caller flushes `tx_cipher` to TCP.
                    tx.done();
                }
                ConnectionState::BlockedHandshake => {
                    should_break = true;
                }
                ConnectionState::ReadTraffic(mut rd) => {
                    self.handshake_done = true;
                    while let Some(res) = rd.next_record() {
                        let rec = res.map_err(|_| TlsClientError::RecordError)?;
                        if app_rx.len().saturating_add(rec.payload.len()) > MAX_TLS_APP_RX_BYTES {
                            return Err(TlsClientError::ResponseTooLarge);
                        }
                        app_rx
                            .try_reserve(rec.payload.len())
                            .map_err(|_| TlsClientError::ResponseTooLarge)?;
                        app_rx.extend_from_slice(rec.payload);
                        discard += rec.discard;
                    }
                }
                ConnectionState::WriteTraffic(mut wr) => {
                    self.handshake_done = true;
                    if !app_tx.is_empty() {
                        let chunk_len = app_tx.len().min(MAX_APP_CHUNK);
                        let chunk = &app_tx[..chunk_len];
                        encode_into_tx_cipher(tx_cipher, chunk_len + 64, |buf| {
                            match wr.encrypt(chunk, buf) {
                                Ok(n) => Ok(n),
                                Err(EncryptError::InsufficientSize(req)) => {
                                    Err(Some(req.required_size))
                                }
                                Err(_) => Err(None),
                            }
                        })?;
                        *app_tx = &app_tx[chunk_len..];
                    } else if discard == 0 || discard >= rx_cipher.len() {
                        should_break = true;
                    }
                }
                ConnectionState::PeerClosed | ConnectionState::Closed => {
                    self.peer_closed = true;
                    should_break = true;
                }
                _ => {
                    should_break = true;
                }
            }

            if discard > 0 {
                let n = discard.min(rx_cipher.len());
                rx_cipher.drain(..n);
            }

            if should_break {
                break;
            }
        }

        if self.peer_closed {
            Ok(TlsIoStatus::PeerClosed)
        } else if self.handshake_done {
            Ok(TlsIoStatus::Active)
        } else {
            Ok(TlsIoStatus::Handshaking)
        }
    }
}

/// Shared bounded scratch-buffer encode/encrypt helper for `UnbufferedClientConnection`
/// (`EncodeTlsData` and `WriteTraffic`).
fn encode_into_tx_cipher<F>(
    tx_cipher: &mut Vec<u8>,
    init_len: usize,
    mut encode_fn: F,
) -> Result<(), TlsClientError>
where
    F: FnMut(&mut [u8]) -> Result<usize, Option<usize>>,
{
    let mut tmp = Vec::new();
    tmp.try_reserve_exact(init_len)
        .map_err(|_| TlsClientError::RecordError)?;
    tmp.resize(init_len, 0);
    let written = match encode_fn(&mut tmp) {
        Ok(n) => n,
        Err(Some(required_size)) => {
            if required_size > MAX_TLS_ENCODE_BUF {
                return Err(TlsClientError::RecordError);
            }
            let extra = required_size.saturating_sub(tmp.len());
            tmp.try_reserve_exact(extra)
                .map_err(|_| TlsClientError::RecordError)?;
            tmp.resize(required_size, 0);
            encode_fn(&mut tmp).map_err(|_| TlsClientError::RecordError)?
        }
        Err(None) => return Err(TlsClientError::RecordError),
    };
    if tx_cipher.len().saturating_add(written) > MAX_TLS_ENCODE_BUF {
        return Err(TlsClientError::RecordError);
    }
    tx_cipher
        .try_reserve(written)
        .map_err(|_| TlsClientError::RecordError)?;
    tx_cipher.extend_from_slice(&tmp[..written]);
    Ok(())
}

#[allow(deprecated)]
fn map_webpki_err(err: webpki::Error) -> Error {
    match err {
        webpki::Error::CertExpired { .. } => CertificateError::Expired.into(),
        webpki::Error::CertNotValidYet { .. } => CertificateError::NotValidYet.into(),
        // Helium #104 LOW-1: malformed validity windows must NOT trigger SNTP resync.
        webpki::Error::InvalidCertValidity => CertificateError::BadEncoding.into(),
        webpki::Error::UnknownIssuer => CertificateError::UnknownIssuer.into(),
        webpki::Error::CertNotValidForName(_) => CertificateError::NotValidForName.into(),
        webpki::Error::InvalidSignatureForPublicKey => CertificateError::BadSignature.into(),
        webpki::Error::RequiredEkuNotFound | webpki::Error::RequiredEkuNotFoundContext(_) => {
            CertificateError::InvalidPurpose.into()
        }
        _ => CertificateError::BadEncoding.into(),
    }
}

fn map_rustls_err(err: rustls::Error, handshake_done: bool) -> TlsClientError {
    match err {
        rustls::Error::InvalidCertificate(
            CertificateError::Expired
            | CertificateError::ExpiredContext { .. }
            | CertificateError::NotValidYet
            | CertificateError::NotValidYetContext { .. },
        ) => TlsClientError::CertificateTimeInvalid,
        rustls::Error::InvalidCertificate(_) => TlsClientError::CertificateRejected,
        _ if !handshake_done => TlsClientError::HandshakeFailed,
        _ => TlsClientError::RecordError,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn helium104_low1_invalid_cert_validity_maps_to_certificate_rejected_not_time_invalid() {
        let err = map_webpki_err(webpki::Error::InvalidCertValidity);
        assert_eq!(
            map_rustls_err(err, false),
            TlsClientError::CertificateRejected,
            "InvalidCertValidity must map to BadEncoding/CertificateRejected, never CertificateTimeInvalid"
        );
        #[allow(deprecated)]
        let expired = map_webpki_err(webpki::Error::CertExpired {
            time: UnixTime::since_unix_epoch(core::time::Duration::from_secs(100)),
            not_after: UnixTime::since_unix_epoch(core::time::Duration::from_secs(50)),
        });
        assert_eq!(
            map_rustls_err(expired, false),
            TlsClientError::CertificateTimeInvalid
        );
        #[allow(deprecated)]
        let not_valid_yet = map_webpki_err(webpki::Error::CertNotValidYet {
            time: UnixTime::since_unix_epoch(core::time::Duration::from_secs(50)),
            not_before: UnixTime::since_unix_epoch(core::time::Duration::from_secs(100)),
        });
        assert_eq!(
            map_rustls_err(not_valid_yet, false),
            TlsClientError::CertificateTimeInvalid
        );
    }
}
