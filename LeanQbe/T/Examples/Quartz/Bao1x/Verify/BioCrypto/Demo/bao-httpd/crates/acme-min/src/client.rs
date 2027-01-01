use alloc::string::String;
use alloc::vec::Vec;

use bao_traits::{
    AcmeChallengeStore, AsyncP256Sign, Clock, CryptoError, CryptoPoll, HttpMethod, JobId, SymCrypto,
};

use crate::alpn01::{assemble_alpn01_cert, build_alpn01_cert_tbs};
use crate::base64url::encode_url;
use crate::csr::{assemble_csr, build_csr_tbs};
use crate::der::{
    DerError, parse_pem_cert_chain_bounded, parse_x509_san_dns_names, parse_x509_spki_p256,
    parse_x509_validity, validate_non_wildcard_dns_name,
};
use crate::json::{
    find_array_objects, find_raw_field, find_string_array_field, find_string_field,
    push_json_string,
};
use crate::jws::{
    JwsAuth, PendingJws, jwk_thumbprint_p256, key_authorization, validate_acme_token,
};
use crate::sntp::{
    MAX_BACKWARD_STEP_SECS, MAX_SANE_UNIX_SECS, MIN_SANE_UNIX_SECS, parse_http_date,
    validate_clock_resync,
};

const DEFAULT_POLL_INTERVAL_MS: u64 = 500;
const MAX_POLL_ATTEMPTS: u32 = 30;
const MAX_BAD_NONCE_RETRIES: u8 = 3;
/// Maximum `Retry-After` delay honoured per poll step (60 s, `XAUD-02-07`).
pub const MAX_RETRY_AFTER_SECS: u64 = 60;
/// Maximum number of authorizations accepted in a single ACME order (`XAUD-02-04`).
pub const MAX_AUTHORIZATIONS: usize = 8;
/// Maximum number of challenge entries accepted in a single ACME authorization (`MED-3`).
pub const MAX_CHALLENGES: usize = 16;
/// Maximum byte length accepted for a `Replay-Nonce` header before allocation (`MED-3`).
pub const MAX_REPLAY_NONCE_LEN: usize = 256;
/// Maximum certificate chain length accepted on certificate download (`XAUD-02-01`).
pub const MAX_ISSUED_CERT_CHAIN_LEN: usize = 4;
/// Maximum allowed forward clock skew (1 hour) when checking certificate `notBefore` (`MED-4`).
pub const CERT_NOT_BEFORE_SKEW_SECS: u64 = 3_600;

/// ACME validation challenge mechanism.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChallengeKind {
    Http01,
    TlsAlpn01,
}

impl ChallengeKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Http01 => "http-01",
            Self::TlsAlpn01 => "tls-alpn-01",
        }
    }
}

/// Configuration for a single ACME v2 certificate issuance run.
#[derive(Debug, Clone)]
pub struct AcmeConfig {
    pub directory_url: String,
    pub domains: Vec<String>,
    pub contact_email: Option<String>,
    pub challenge_kind: ChallengeKind,
    /// Optional persisted account URL (`kid`) from `SlotId::AcmeAccount`.
    pub account_url: Option<String>,
}

/// Outbound HTTP/HTTPS request emitted by the sans-IO ACME state machine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcmeHttpRequest {
    pub method: HttpMethod,
    pub url: String,
    pub content_type: Option<&'static str>,
    pub accept: Option<&'static str>,
    pub body: Vec<u8>,
}

/// Inbound HTTP/HTTPS response fed back into the sans-IO ACME state machine.
#[derive(Debug, Clone, Copy)]
pub struct AcmeHttpResponse<'a> {
    pub status: u16,
    pub replay_nonce: Option<&'a str>,
    pub location: Option<&'a str>,
    pub retry_after_secs: Option<u64>,
    pub date_header: Option<&'a str>,
    pub body: &'a [u8],
}

/// Issued certificate bundle returned on successful ACME completion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IssuedCertificate {
    pub account_url: String,
    pub cert_chain_der: Vec<Vec<u8>>,
    pub not_before_unix: u64,
    pub not_after_unix: u64,
}

/// Action returned by [`AcmeClient::poll`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AcmeAction {
    /// Caller should execute this HTTP/HTTPS request and invoke [`AcmeClient::on_http_response`].
    SendHttp(AcmeHttpRequest),
    /// Caller should wait until `clock.now_ms() >= target_ms` and invoke [`AcmeClient::poll`] again.
    WaitUntilMs(u64),
    /// Waiting for an asynchronous P-256 signing job to complete; poll again on next tick.
    PendingCrypto,
    /// Issuance completed successfully.
    Done(IssuedCertificate),
    /// Issuance failed with a terminal error.
    Failed(AcmeError),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AcmeError {
    InvalidConfig,
    /// CA-supplied URL downgraded from `https://` or crossed the pinned HTTPS directory origin (`XAUD-02-07`).
    OriginMismatch,
    UnexpectedResponse,
    HttpError(u16),
    MissingNonce,
    MissingLocation,
    BadDirectory,
    BadOrder,
    BadAuthz,
    ChallengeNotFound,
    AuthorizationInvalid,
    ChallengeInvalid,
    OrderInvalid,
    PollTimeout,
    TooManyBadNonces,
    Der(DerError),
    Crypto(CryptoError),
}

impl From<DerError> for AcmeError {
    fn from(e: DerError) -> Self {
        Self::Der(e)
    }
}

impl From<CryptoError> for AcmeError {
    fn from(e: CryptoError) -> Self {
        Self::Crypto(e)
    }
}

#[derive(Debug, Clone)]
struct Directory {
    new_nonce: String,
    new_account: String,
    new_order: String,
}

#[derive(Debug, Clone)]
enum PostStep {
    NewAccount,
    NewOrder,
    FetchAuthz {
        idx: usize,
    },
    TriggerChallenge {
        idx: usize,
        challenge_url: String,
    },
    PollChallenge {
        idx: usize,
        challenge_url: String,
        attempts: u32,
    },
    FinalizeOrder {
        csr_der: Vec<u8>,
    },
    PollOrder {
        attempts: u32,
    },
    DownloadCert {
        cert_url: String,
    },
}

enum State {
    Transitioning,
    GetDirectory,
    AwaitDirectory,
    GetNonce {
        after: Option<PostStep>,
    },
    AwaitNonce {
        after: Option<PostStep>,
    },
    PreparePost(PostStep),
    SigningPost {
        step: PostStep,
        url: String,
        jws: PendingJws,
        job_id: JobId,
    },
    AwaitPost(PostStep),
    SubmitAlpnSign {
        idx: usize,
        challenge_url: String,
        tbs: Vec<u8>,
        tbs_digest: [u8; 32],
    },
    SigningAlpnCert {
        idx: usize,
        challenge_url: String,
        tbs: Vec<u8>,
        job_id: JobId,
    },
    WaitUntil {
        wake_ms: u64,
        next: PostStep,
    },
    BuildCsr,
    SigningCsr {
        tbs: Vec<u8>,
        job_id: JobId,
    },
    Done(Option<IssuedCertificate>),
    Failed(AcmeError),
}

/// Sans-IO RFC 8555 ACME v2 client state machine.
///
/// Decoupled from sockets and TLS so it can be driven non-blockingly by `smoltcp` on
/// Baochip-1x or by host TCP/TLS in integration tests.
pub struct AcmeClient {
    config: AcmeConfig,
    /// Pinned `(use_tls, lowercase_host, port)` origin from `config.directory_url`
    /// (`XAUD-02-07` / `Audit #77`: pins scheme + host + port for all subsequent ACME URLs).
    pinned_origin: Option<(bool, String, u16)>,
    directory: Option<Directory>,
    nonce: Option<String>,
    account_url: Option<String>,
    order_url: Option<String>,
    finalize_url: Option<String>,
    authorizations: Vec<String>,
    bad_nonce_retries: u8,
    /// True once an HTTPS 2xx `Date:` header has established a trusted wall clock (`MED-1`).
    clock_trusted_via_https: bool,
    state: State,
}

impl AcmeClient {
    pub fn new(config: AcmeConfig) -> Self {
        let mut pinned_origin = None;
        let initial_state = if config.directory_url.is_empty()
            || config.domains.is_empty()
            || config.domains.len() > MAX_AUTHORIZATIONS
            || config
                .domains
                .iter()
                .any(|d| validate_non_wildcard_dns_name(d).is_err())
            || has_invalid_url_bytes(&config.directory_url)
        {
            State::Failed(AcmeError::InvalidConfig)
        } else if let Some(origin) = parse_origin(&config.directory_url) {
            #[cfg(all(target_os = "none", not(feature = "insecure-http")))]
            let allow_scheme = origin.0;
            #[cfg(not(all(target_os = "none", not(feature = "insecure-http"))))]
            let allow_scheme = true;

            if !allow_scheme {
                State::Failed(AcmeError::OriginMismatch)
            } else {
                pinned_origin = Some(origin);
                match config.account_url.as_deref() {
                    Some(acct) => match validate_url_for_origin(&pinned_origin, acct) {
                        Ok(()) => State::GetDirectory,
                        Err(e) => State::Failed(e),
                    },
                    None => State::GetDirectory,
                }
            }
        } else {
            State::Failed(AcmeError::InvalidConfig)
        };
        let account_url = config.account_url.clone();
        Self {
            config,
            pinned_origin,
            directory: None,
            nonce: None,
            account_url,
            order_url: None,
            finalize_url: None,
            authorizations: Vec::new(),
            bad_nonce_retries: 0,
            clock_trusted_via_https: false,
            state: initial_state,
        }
    }

    fn check_url_origin(&self, url: &str) -> Result<(), AcmeError> {
        validate_url_for_origin(&self.pinned_origin, url)
    }

    fn is_https_directory(&self) -> bool {
        self.pinned_origin.as_ref().is_some_and(|(tls, _, _)| *tls)
    }

    pub fn account_url(&self) -> Option<&str> {
        self.account_url.as_deref()
    }

    /// Advance the state machine until it needs network I/O, a timer wait, crypto completion,
    /// or reaches a terminal state (`Done` / `Failed`).
    #[inline]
    pub fn poll<A, L, S, C, T>(
        &mut self,
        account_signer: &mut A,
        leaf_signer: &mut L,
        sym: &S,
        challenges: &mut C,
        clock: &T,
    ) -> AcmeAction
    where
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        C: AcmeChallengeStore,
        T: Clock,
    {
        self.poll_dyn(account_signer, leaf_signer, sym, challenges, clock)
    }

    #[cold]
    #[inline(never)]
    fn poll_dyn(
        &mut self,
        account_signer: &mut dyn AsyncP256Sign,
        leaf_signer: &mut dyn AsyncP256Sign,
        sym: &dyn SymCrypto,
        challenges: &mut dyn AcmeChallengeStore,
        clock: &dyn Clock,
    ) -> AcmeAction {
        loop {
            match &self.state {
                State::Transitioning => {
                    self.fail(challenges, AcmeError::UnexpectedResponse);
                }
                State::GetDirectory => {
                    let req = AcmeHttpRequest {
                        method: HttpMethod::Get,
                        url: self.config.directory_url.clone(),
                        content_type: None,
                        accept: Some("application/json"),
                        body: Vec::new(),
                    };
                    self.state = State::AwaitDirectory;
                    return AcmeAction::SendHttp(req);
                }
                State::AwaitDirectory | State::AwaitNonce { .. } | State::AwaitPost(_) => {
                    return AcmeAction::PendingCrypto;
                }
                State::GetNonce { .. } => {
                    let Some(dir) = &self.directory else {
                        self.fail(challenges, AcmeError::BadDirectory);
                        continue;
                    };
                    let req = AcmeHttpRequest {
                        method: HttpMethod::Head,
                        url: dir.new_nonce.clone(),
                        content_type: None,
                        accept: None,
                        body: Vec::new(),
                    };
                    let State::GetNonce { after } =
                        core::mem::replace(&mut self.state, State::Transitioning)
                    else {
                        unreachable!();
                    };
                    self.state = State::AwaitNonce { after };
                    return AcmeAction::SendHttp(req);
                }
                State::PreparePost(_) => {
                    let State::PreparePost(step) =
                        core::mem::replace(&mut self.state, State::Transitioning)
                    else {
                        unreachable!();
                    };
                    if let Some(action) =
                        self.poll_prepare_post(step, account_signer, sym, challenges)
                    {
                        return action;
                    }
                }
                State::SigningPost { job_id, .. } => {
                    match account_signer.poll_p256_sign(*job_id) {
                        CryptoPoll::Pending => return AcmeAction::PendingCrypto,
                        CryptoPoll::Ready(Err(e)) => self.fail(challenges, e.into()),
                        CryptoPoll::Ready(Ok(sig)) => {
                            let State::SigningPost { step, url, jws, .. } =
                                core::mem::replace(&mut self.state, State::Transitioning)
                            else {
                                unreachable!();
                            };
                            let (next_state, req) = finish_signing_post(step, url, jws, &sig);
                            self.state = next_state;
                            return AcmeAction::SendHttp(req);
                        }
                    }
                }
                State::SubmitAlpnSign { tbs_digest, .. } => {
                    match leaf_signer.submit_p256_sign(tbs_digest) {
                        Ok(job_id) => {
                            let State::SubmitAlpnSign {
                                idx,
                                challenge_url,
                                tbs,
                                ..
                            } = core::mem::replace(&mut self.state, State::Transitioning)
                            else {
                                unreachable!();
                            };
                            self.state = State::SigningAlpnCert {
                                idx,
                                challenge_url,
                                tbs,
                                job_id,
                            };
                        }
                        Err(CryptoError::QueueFull) => return AcmeAction::PendingCrypto,
                        Err(e) => self.fail(challenges, e.into()),
                    }
                }
                State::SigningAlpnCert { job_id, .. } => {
                    match leaf_signer.poll_p256_sign(*job_id) {
                        CryptoPoll::Pending => return AcmeAction::PendingCrypto,
                        CryptoPoll::Ready(Err(e)) => self.fail(challenges, e.into()),
                        CryptoPoll::Ready(Ok(sig)) => {
                            let State::SigningAlpnCert {
                                idx,
                                challenge_url,
                                tbs,
                                ..
                            } = core::mem::replace(&mut self.state, State::Transitioning)
                            else {
                                unreachable!();
                            };
                            let cert_der = assemble_alpn01_cert(&tbs, &sig);
                            challenges.set_alpn01_cert_der(&cert_der);
                            self.state = State::PreparePost(PostStep::TriggerChallenge {
                                idx,
                                challenge_url,
                            });
                        }
                    }
                }
                State::WaitUntil { wake_ms, .. } => {
                    if clock.now_ms() < *wake_ms {
                        return AcmeAction::WaitUntilMs(*wake_ms);
                    }
                    let State::WaitUntil { next, .. } =
                        core::mem::replace(&mut self.state, State::Transitioning)
                    else {
                        unreachable!();
                    };
                    self.state = State::PreparePost(next);
                }
                State::BuildCsr => {
                    if let Some(action) = self.poll_build_csr(leaf_signer, sym, challenges) {
                        return action;
                    }
                }
                State::SigningCsr { job_id, .. } => match leaf_signer.poll_p256_sign(*job_id) {
                    CryptoPoll::Pending => return AcmeAction::PendingCrypto,
                    CryptoPoll::Ready(Err(e)) => self.fail(challenges, e.into()),
                    CryptoPoll::Ready(Ok(sig)) => {
                        let State::SigningCsr { tbs, .. } =
                            core::mem::replace(&mut self.state, State::Transitioning)
                        else {
                            unreachable!();
                        };
                        let csr_der = assemble_csr(&tbs, &sig);
                        self.state = State::PreparePost(PostStep::FinalizeOrder { csr_der });
                    }
                },
                State::Done(_) => {
                    if let State::Done(opt) = &mut self.state {
                        if let Some(issued) = opt.take() {
                            return AcmeAction::Done(issued);
                        }
                    }
                    return AcmeAction::Failed(AcmeError::UnexpectedResponse);
                }
                State::Failed(err) => return AcmeAction::Failed(*err),
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn poll_prepare_post(
        &mut self,
        step: PostStep,
        account_signer: &mut dyn AsyncP256Sign,
        sym: &dyn SymCrypto,
        challenges: &mut dyn AcmeChallengeStore,
    ) -> Option<AcmeAction> {
        let Some(nonce) = self.nonce.take() else {
            self.state = State::GetNonce { after: Some(step) };
            return None;
        };
        let (url, auth_jwk, payload) = match self.build_post_params(&step) {
            Ok(p) => p,
            Err(e) => {
                self.fail(challenges, e);
                return None;
            }
        };
        let pk = account_signer.public_key_sec1();
        let auth = if auth_jwk {
            JwsAuth::Jwk(&pk)
        } else {
            let Some(kid) = self.account_url.as_deref() else {
                self.fail(challenges, AcmeError::MissingLocation);
                return None;
            };
            JwsAuth::Kid(kid)
        };
        let jws = match PendingJws::prepare(auth, &nonce, &url, &payload, |d| sym.sha256(d)) {
            Ok(j) => j,
            Err(e) => {
                self.fail(challenges, e.into());
                return None;
            }
        };
        match account_signer.submit_p256_sign(jws.digest()) {
            Ok(job_id) => {
                self.state = State::SigningPost {
                    step,
                    url,
                    jws,
                    job_id,
                };
            }
            Err(CryptoError::QueueFull) => {
                // Restore state + nonce and retry next tick when hardware queue drains
                self.nonce = Some(nonce);
                self.state = State::PreparePost(step);
                return Some(AcmeAction::PendingCrypto);
            }
            Err(e) => {
                self.fail(challenges, e.into());
            }
        }
        None
    }

    #[cold]
    #[inline(never)]
    fn poll_build_csr(
        &mut self,
        leaf_signer: &mut dyn AsyncP256Sign,
        sym: &dyn SymCrypto,
        challenges: &mut dyn AcmeChallengeStore,
    ) -> Option<AcmeAction> {
        let pk = leaf_signer.public_key_sec1();
        let mut dom_refs: Vec<&str> = Vec::with_capacity(self.config.domains.len());
        for s in &self.config.domains {
            dom_refs.push(s.as_str());
        }
        let tbs = match build_csr_tbs(&pk, &dom_refs) {
            Ok(t) => t,
            Err(e) => {
                self.fail(challenges, e.into());
                return None;
            }
        };
        let digest = sym.sha256(&tbs);
        match leaf_signer.submit_p256_sign(&digest) {
            Ok(job_id) => {
                self.state = State::SigningCsr { tbs, job_id };
                None
            }
            Err(CryptoError::QueueFull) => Some(AcmeAction::PendingCrypto),
            Err(e) => {
                self.fail(challenges, e.into());
                None
            }
        }
    }

    /// Feed the HTTP/HTTPS response for the previously emitted [`AcmeAction::SendHttp`] request.
    #[inline]
    pub fn on_http_response<A, L, S, C, T>(
        &mut self,
        resp: AcmeHttpResponse<'_>,
        account_signer: &A,
        leaf_signer: &mut L,
        sym: &S,
        challenges: &mut C,
        clock: &mut T,
    ) where
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        C: AcmeChallengeStore,
        T: Clock,
    {
        self.on_http_response_dyn(resp, account_signer, leaf_signer, sym, challenges, clock);
    }

    #[cold]
    #[inline(never)]
    fn on_http_response_dyn(
        &mut self,
        resp: AcmeHttpResponse<'_>,
        account_signer: &dyn AsyncP256Sign,
        leaf_signer: &mut dyn AsyncP256Sign,
        sym: &dyn SymCrypto,
        challenges: &mut dyn AcmeChallengeStore,
        clock: &mut dyn Clock,
    ) {
        // Helium #104 LOW-6: reject unexpected-state / unpinned responses BEFORE harvesting
        // `Replay-Nonce` or syncing `clock` from `Date:`.
        if !matches!(
            self.state,
            State::AwaitDirectory | State::AwaitNonce { .. } | State::AwaitPost(_)
        ) || self.pinned_origin.is_none()
        {
            self.fail(challenges, AcmeError::UnexpectedResponse);
            return;
        }

        // Always harvest fresh Replay-Nonce if valid base64url and bounded (RFC 8555 Section 6.5.1, `MED-3` / `LOW-2`).
        if let Some(n) = resp.replay_nonce {
            if crate::jws::is_valid_b64url_token(n, MAX_REPLAY_NONCE_LEN) {
                self.nonce = Some(String::from(n));
            }
        }
        self.sync_clock_from_response(resp, clock);

        if let Err(err) =
            self.on_http_response_inner(resp, account_signer, leaf_signer, sym, challenges, &*clock)
        {
            self.fail(challenges, err);
        }
    }

    #[cold]
    #[inline(never)]
    fn sync_clock_from_response(&mut self, resp: AcmeHttpResponse<'_>, clock: &mut dyn Clock) {
        // Opportunistic HTTP Date wall-clock sync (`XAUD-02-02` / `MED-1`):
        // - Only trust `Date:` on 2xx responses (never on 4xx/5xx error pages).
        // - For HTTPS directories (TLS-authenticated against pinned root CA), allow `Date:` to
        //   correct initial unauthenticated SNTP drift, while never rolling an already-trusted
        //   clock backward beyond `MAX_BACKWARD_STEP_SECS`.
        // - For plain HTTP directories, only allow loopback mock-CA test harnesses
        //   (`127.0.0.1` / `localhost` / `[::1]`) to bootstrap an unsynced clock
        //   (`< MIN_SANE_UNIX_SECS`), never non-loopback network hosts (`Audit #66 MED-01`).
        if (200..=299).contains(&resp.status) {
            if let Some(date) = resp.date_header {
                if self.is_https_directory() {
                    let min_floor = if self.clock_trusted_via_https {
                        clock
                            .unix_time_secs()
                            .filter(|&s| s >= MIN_SANE_UNIX_SECS)
                            .map_or(MIN_SANE_UNIX_SECS, |cur| {
                                cur.saturating_sub(MAX_BACKWARD_STEP_SECS)
                            })
                    } else {
                        MIN_SANE_UNIX_SECS
                    };
                    if let Ok(ts) = parse_http_date(date) {
                        if validate_clock_resync(ts, min_floor).is_ok() {
                            clock.set_unix_time_secs(ts);
                            self.clock_trusted_via_https = true;
                        }
                    }
                } else {
                    #[cfg(not(all(target_os = "none", not(feature = "insecure-http"))))]
                    if is_loopback_http_directory(&self.config.directory_url)
                        && clock
                            .unix_time_secs()
                            .filter(|&s| s >= MIN_SANE_UNIX_SECS)
                            .is_none()
                    {
                        if let Ok(ts) = parse_http_date(date) {
                            if validate_clock_resync(ts, MIN_SANE_UNIX_SECS).is_ok() {
                                clock.set_unix_time_secs(ts);
                            }
                        }
                    }
                }
            }
        }
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn on_http_response_inner(
        &mut self,
        resp: AcmeHttpResponse<'_>,
        account_signer: &dyn AsyncP256Sign,
        leaf_signer: &mut dyn AsyncP256Sign,
        sym: &dyn SymCrypto,
        challenges: &mut dyn AcmeChallengeStore,
        clock: &dyn Clock,
    ) -> Result<(), AcmeError> {
        let prev = core::mem::replace(&mut self.state, State::Transitioning);
        match prev {
            State::AwaitDirectory => self.handle_directory_response(resp),
            State::AwaitNonce { after } => {
                if resp.status != 200 && resp.status != 204 {
                    return Err(AcmeError::HttpError(resp.status));
                }
                if self.nonce.is_none() {
                    return Err(AcmeError::MissingNonce);
                }
                let next_step = after.unwrap_or_else(|| {
                    if self.account_url.is_some() {
                        PostStep::NewOrder
                    } else {
                        PostStep::NewAccount
                    }
                });
                self.state = State::PreparePost(next_step);
                Ok(())
            }
            State::AwaitPost(step) => {
                // RFC 8555 Section 6.5: retry transparently on `badNonce`
                if resp.status == 400
                    && find_string_field(resp.body, "type").as_deref()
                        == Some("urn:ietf:params:acme:error:badNonce")
                {
                    if self.bad_nonce_retries < MAX_BAD_NONCE_RETRIES {
                        self.bad_nonce_retries += 1;
                        self.state = if self.nonce.is_some() {
                            State::PreparePost(step)
                        } else {
                            State::GetNonce { after: Some(step) }
                        };
                        return Ok(());
                    }
                    return Err(AcmeError::TooManyBadNonces);
                }

                self.bad_nonce_retries = 0;
                self.handle_post_response(
                    step,
                    resp,
                    account_signer,
                    leaf_signer,
                    sym,
                    challenges,
                    clock,
                )
            }
            other => {
                self.state = other;
                Err(AcmeError::UnexpectedResponse)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_directory_response(&mut self, resp: AcmeHttpResponse<'_>) -> Result<(), AcmeError> {
        if resp.status != 200 {
            return Err(AcmeError::HttpError(resp.status));
        }
        let (Some(new_nonce), Some(new_account), Some(new_order)) = (
            find_string_field(resp.body, "newNonce"),
            find_string_field(resp.body, "newAccount"),
            find_string_field(resp.body, "newOrder"),
        ) else {
            return Err(AcmeError::BadDirectory);
        };
        self.check_url_origin(&new_nonce)?;
        self.check_url_origin(&new_account)?;
        self.check_url_origin(&new_order)?;
        self.directory = Some(Directory {
            new_nonce,
            new_account,
            new_order,
        });
        self.state = State::GetNonce { after: None };
        Ok(())
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn handle_post_response(
        &mut self,
        step: PostStep,
        resp: AcmeHttpResponse<'_>,
        account_signer: &dyn AsyncP256Sign,
        leaf_signer: &mut dyn AsyncP256Sign,
        sym: &dyn SymCrypto,
        challenges: &mut dyn AcmeChallengeStore,
        clock: &dyn Clock,
    ) -> Result<(), AcmeError> {
        match step {
            PostStep::NewAccount => {
                if resp.status != 200 && resp.status != 201 {
                    return Err(AcmeError::HttpError(resp.status));
                }
                let loc = resp.location.ok_or(AcmeError::MissingLocation)?;
                self.check_url_origin(loc)?;
                self.account_url = Some(String::from(loc));
                self.state = State::PreparePost(PostStep::NewOrder);
                Ok(())
            }
            PostStep::NewOrder => self.handle_new_order_response(resp, clock),
            PostStep::FetchAuthz { idx } => self.handle_fetch_authz_response(
                idx,
                resp,
                account_signer,
                leaf_signer,
                sym,
                challenges,
                clock,
            ),
            PostStep::TriggerChallenge { idx, challenge_url } => {
                self.handle_challenge_response(idx, challenge_url, 0, resp, challenges, clock)
            }
            PostStep::PollChallenge {
                idx,
                challenge_url,
                attempts,
            } => {
                self.handle_challenge_response(idx, challenge_url, attempts, resp, challenges, clock)
            }
            PostStep::FinalizeOrder { .. } => self.handle_order_response(0, resp, clock),
            PostStep::PollOrder { attempts } => self.handle_order_response(attempts, resp, clock),
            PostStep::DownloadCert { .. } => {
                self.handle_download_cert_response(resp, leaf_signer, challenges, clock)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_new_order_response(
        &mut self,
        resp: AcmeHttpResponse<'_>,
        clock: &dyn Clock,
    ) -> Result<(), AcmeError> {
        if resp.status != 201 && resp.status != 200 {
            return Err(AcmeError::HttpError(resp.status));
        }
        let loc = resp.location.ok_or(AcmeError::MissingLocation)?;
        self.check_url_origin(loc)?;
        self.order_url = Some(String::from(loc));

        let finalize = find_string_field(resp.body, "finalize").ok_or(AcmeError::BadOrder)?;
        self.check_url_origin(&finalize)?;
        let authzs = find_string_array_field(resp.body, "authorizations", MAX_AUTHORIZATIONS)
            .ok_or(AcmeError::BadOrder)?;
        for authz_url in &authzs {
            self.check_url_origin(authz_url)?;
        }
        let status = find_string_field(resp.body, "status").ok_or(AcmeError::BadOrder)?;
        self.finalize_url = Some(finalize);
        self.authorizations = authzs;

        match status.as_str() {
            "valid" => {
                let cert_url =
                    find_string_field(resp.body, "certificate").ok_or(AcmeError::BadOrder)?;
                self.check_url_origin(&cert_url)?;
                self.state = State::PreparePost(PostStep::DownloadCert { cert_url });
            }
            "ready" => {
                self.state = State::BuildCsr;
            }
            "pending" => {
                if self.authorizations.is_empty() {
                    return Err(AcmeError::BadOrder);
                }
                self.state = State::PreparePost(PostStep::FetchAuthz { idx: 0 });
            }
            "processing" => {
                self.state = State::WaitUntil {
                    wake_ms: retry_wake_ms(&resp, clock),
                    next: PostStep::PollOrder { attempts: 1 },
                };
            }
            "invalid" => return Err(AcmeError::OrderInvalid),
            _ => return Err(AcmeError::BadOrder),
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn handle_fetch_authz_response(
        &mut self,
        idx: usize,
        resp: AcmeHttpResponse<'_>,
        account_signer: &dyn AsyncP256Sign,
        leaf_signer: &mut dyn AsyncP256Sign,
        sym: &dyn SymCrypto,
        challenges: &mut dyn AcmeChallengeStore,
        clock: &dyn Clock,
    ) -> Result<(), AcmeError> {
        if resp.status != 200 {
            return Err(AcmeError::HttpError(resp.status));
        }
        let status = find_string_field(resp.body, "status").ok_or(AcmeError::BadAuthz)?;
        match status.as_str() {
            "valid" | "pending" => {}
            "invalid" | "revoked" | "expired" | "deactivated" => {
                return Err(AcmeError::AuthorizationInvalid);
            }
            _ => return Err(AcmeError::BadAuthz),
        }

        // Strictly bind authorization identifier to `type == "dns"` AND exact
        // case-insensitive membership in `self.config.domains` (`XAUD-02-04` / `LOW-2`)
        // for BOTH `"valid"` and `"pending"` authorizations before advancing or signing!
        let id_obj = find_raw_field(resp.body, "identifier").ok_or(AcmeError::BadAuthz)?;
        let id_type = find_string_field(id_obj, "type").ok_or(AcmeError::BadAuthz)?;
        let domain = find_string_field(id_obj, "value").ok_or(AcmeError::BadAuthz)?;
        let mut domain_ok = false;
        for d in &self.config.domains {
            if d.eq_ignore_ascii_case(&domain) {
                domain_ok = true;
                break;
            }
        }
        if id_type != "dns" || !domain_ok {
            return Err(AcmeError::BadAuthz);
        }

        if status == "valid" {
            self.advance_after_authz(idx);
            return Ok(());
        }

        let ch_objs = find_array_objects(resp.body, "challenges", MAX_CHALLENGES)
            .ok_or(AcmeError::BadAuthz)?;
        let want_type = self.config.challenge_kind.as_str();
        let mut found_ch = None;
        for ch in ch_objs {
            if find_string_field(ch, "type").as_deref() == Some(want_type) {
                if let (Some(u), Some(t)) = (
                    find_string_field(ch, "url"),
                    find_string_field(ch, "token"),
                ) {
                    found_ch = Some((u, t));
                    break;
                }
            }
        }
        let (challenge_url, token) = found_ch.ok_or(AcmeError::ChallengeNotFound)?;

        self.check_url_origin(&challenge_url)?;
        validate_acme_token(&token)?;

        // Compute key authorization = "<token>.<jwk_thumbprint>"
        let acct_pk = account_signer.public_key_sec1();
        let thumbprint = jwk_thumbprint_p256(&acct_pk, |d| sym.sha256(d))?;
        let key_auth = key_authorization(&token, &thumbprint);

        match self.config.challenge_kind {
            ChallengeKind::Http01 => {
                challenges.set_http01(token.as_bytes(), key_auth.as_bytes());
                self.state = State::PreparePost(PostStep::TriggerChallenge { idx, challenge_url });
            }
            ChallengeKind::TlsAlpn01 => {
                let ka_digest = sym.sha256(key_auth.as_bytes());
                let leaf_pk = leaf_signer.public_key_sec1();
                // Helium #104 LOW-5: fail closed when wall clock is unsynced or out of sane bounds.
                let now_unix = sane_unix_now(clock)?;
                let tbs = build_alpn01_cert_tbs(&leaf_pk, &domain, &ka_digest, now_unix)?;
                let tbs_digest = sym.sha256(&tbs);
                match leaf_signer.submit_p256_sign(&tbs_digest) {
                    Ok(job_id) => {
                        self.state = State::SigningAlpnCert {
                            idx,
                            challenge_url,
                            tbs,
                            job_id,
                        };
                    }
                    Err(CryptoError::QueueFull) => {
                        self.state = State::SubmitAlpnSign {
                            idx,
                            challenge_url,
                            tbs,
                            tbs_digest,
                        };
                    }
                    Err(e) => return Err(e.into()),
                }
            }
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn handle_download_cert_response(
        &mut self,
        resp: AcmeHttpResponse<'_>,
        leaf_signer: &dyn AsyncP256Sign,
        challenges: &mut dyn AcmeChallengeStore,
        clock: &dyn Clock,
    ) -> Result<(), AcmeError> {
        if resp.status != 200 {
            return Err(AcmeError::HttpError(resp.status));
        }
        let chain_der = parse_pem_cert_chain_bounded(resp.body, MAX_ISSUED_CERT_CHAIN_LEN)?;
        // Verify downloaded leaf certificate SPKI matches our `leaf_signer` public key,
        // SAN `dNSName` covers every requested domain, and leaf + every intermediate
        // certificate are within valid `[notBefore, notAfter]` bounds (`XAUD-02-01` /
        // `MED-1` / `MED-4`).
        let leaf_spki = parse_x509_spki_p256(&chain_der[0])?;
        if leaf_spki != leaf_signer.public_key_sec1() {
            return Err(AcmeError::Der(DerError::InvalidPublicKey));
        }
        let leaf_sans = parse_x509_san_dns_names(&chain_der[0])?;
        for domain in &self.config.domains {
            let mut covered = false;
            for san in &leaf_sans {
                if san_covers_domain(san, domain) {
                    covered = true;
                    break;
                }
            }
            if !covered {
                return Err(AcmeError::Der(DerError::InvalidDomain));
            }
        }
        // Require a sane wall clock (`MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS`) before
        // accepting and persisting any issued certificate (`Audit #77`).
        let now_unix = sane_unix_now(clock)?;
        let max_nb = now_unix.saturating_add(CERT_NOT_BEFORE_SKEW_SECS);
        let mut leaf_validity = (0u64, 0u64);
        for (i, cert) in chain_der.iter().enumerate() {
            let (nb, na) = parse_x509_validity(cert)?;
            if nb >= na || na <= now_unix || nb > max_nb {
                return Err(AcmeError::Der(DerError::InvalidTime));
            }
            if i == 0 {
                leaf_validity = (nb, na);
            }
        }
        let (not_before_unix, not_after_unix) = leaf_validity;
        self.clear_challenges(challenges);
        let account_url = self.account_url.clone().unwrap_or_default();
        self.state = State::Done(Some(IssuedCertificate {
            account_url,
            cert_chain_der: chain_der,
            not_before_unix,
            not_after_unix,
        }));
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn handle_challenge_response(
        &mut self,
        idx: usize,
        challenge_url: String,
        attempts: u32,
        resp: AcmeHttpResponse<'_>,
        challenges: &mut dyn AcmeChallengeStore,
        clock: &dyn Clock,
    ) -> Result<(), AcmeError> {
        if resp.status != 200 {
            return Err(AcmeError::HttpError(resp.status));
        }
        let Some(status) = find_string_field(resp.body, "status") else {
            return Err(AcmeError::UnexpectedResponse);
        };
        match status.as_str() {
            "valid" => {
                self.clear_challenges(challenges);
                self.advance_after_authz(idx);
            }
            "pending" | "processing" => {
                if attempts >= MAX_POLL_ATTEMPTS {
                    return Err(AcmeError::PollTimeout);
                }
                self.state = State::WaitUntil {
                    wake_ms: retry_wake_ms(&resp, clock),
                    next: PostStep::PollChallenge {
                        idx,
                        challenge_url,
                        attempts: attempts + 1,
                    },
                };
            }
            "invalid" | "revoked" | "expired" | "deactivated" => {
                return Err(AcmeError::ChallengeInvalid);
            }
            _ => return Err(AcmeError::UnexpectedResponse),
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn handle_order_response(
        &mut self,
        attempts: u32,
        resp: AcmeHttpResponse<'_>,
        clock: &dyn Clock,
    ) -> Result<(), AcmeError> {
        if resp.status != 200 {
            return Err(AcmeError::HttpError(resp.status));
        }
        let Some(status) = find_string_field(resp.body, "status") else {
            return Err(AcmeError::UnexpectedResponse);
        };
        match status.as_str() {
            "valid" => {
                let cert_url =
                    find_string_field(resp.body, "certificate").ok_or(AcmeError::BadOrder)?;
                self.check_url_origin(&cert_url)?;
                self.state = State::PreparePost(PostStep::DownloadCert { cert_url });
            }
            "pending" | "processing" | "ready" => {
                if attempts >= MAX_POLL_ATTEMPTS {
                    return Err(AcmeError::PollTimeout);
                }
                self.state = State::WaitUntil {
                    wake_ms: retry_wake_ms(&resp, clock),
                    next: PostStep::PollOrder {
                        attempts: attempts + 1,
                    },
                };
            }
            "invalid" | "revoked" | "expired" | "deactivated" => {
                return Err(AcmeError::OrderInvalid);
            }
            _ => return Err(AcmeError::UnexpectedResponse),
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn build_post_params(&self, step: &PostStep) -> Result<(String, bool, Vec<u8>), AcmeError> {
        let dir = self.directory.as_ref().ok_or(AcmeError::BadDirectory)?;
        match step {
            PostStep::NewAccount => {
                let mut payload = String::from("{\"termsOfServiceAgreed\":true");
                if let Some(contact) = &self.config.contact_email {
                    payload.push_str(",\"contact\":[");
                    push_json_string(&mut payload, contact);
                    payload.push(']');
                }
                payload.push('}');
                Ok((dir.new_account.clone(), true, payload.into_bytes()))
            }
            PostStep::NewOrder => {
                let mut payload = String::from("{\"identifiers\":[");
                for (i, dom) in self.config.domains.iter().enumerate() {
                    if i > 0 {
                        payload.push(',');
                    }
                    payload.push_str("{\"type\":\"dns\",\"value\":");
                    push_json_string(&mut payload, dom);
                    payload.push('}');
                }
                payload.push_str("]}");
                Ok((dir.new_order.clone(), false, payload.into_bytes()))
            }
            PostStep::FetchAuthz { idx } => {
                let url = self
                    .authorizations
                    .get(*idx)
                    .ok_or(AcmeError::BadAuthz)?
                    .clone();
                Ok((url, false, Vec::new()))
            }
            PostStep::TriggerChallenge { challenge_url, .. } => {
                Ok((challenge_url.clone(), false, b"{}".to_vec()))
            }
            PostStep::PollChallenge { challenge_url, .. } => {
                Ok((challenge_url.clone(), false, Vec::new()))
            }
            PostStep::FinalizeOrder { csr_der } => {
                let url = self.finalize_url.clone().ok_or(AcmeError::BadOrder)?;
                let csr_b64 = encode_url(csr_der);
                let mut payload = String::with_capacity(csr_b64.len() + 12);
                payload.push_str("{\"csr\":\"");
                payload.push_str(&csr_b64);
                payload.push_str("\"}");
                Ok((url, false, payload.into_bytes()))
            }
            PostStep::PollOrder { .. } => {
                let url = self.order_url.clone().ok_or(AcmeError::BadOrder)?;
                Ok((url, false, Vec::new()))
            }
            PostStep::DownloadCert { cert_url } => Ok((cert_url.clone(), false, Vec::new())),
        }
    }

    fn advance_after_authz(&mut self, finished_idx: usize) {
        let next = finished_idx + 1;
        if next < self.authorizations.len() {
            self.state = State::PreparePost(PostStep::FetchAuthz { idx: next });
        } else {
            self.state = State::BuildCsr;
        }
    }

    #[cold]
    #[inline(never)]
    fn clear_challenges(&self, challenges: &mut dyn AcmeChallengeStore) {
        match self.config.challenge_kind {
            ChallengeKind::Http01 => challenges.clear_http01(),
            ChallengeKind::TlsAlpn01 => challenges.clear_alpn01_cert(),
        }
    }

    #[cold]
    #[inline(never)]
    fn fail(&mut self, challenges: &mut dyn AcmeChallengeStore, err: AcmeError) {
        self.clear_challenges(challenges);
        self.nonce = None;
        self.order_url = None;
        self.finalize_url = None;
        self.authorizations.clear();
        self.state = State::Failed(err);
    }
}

#[cold]
#[inline(never)]
fn finish_signing_post(
    step: PostStep,
    url: String,
    jws: PendingJws,
    sig: &[u8; 64],
) -> (State, AcmeHttpRequest) {
    let body = jws.finish(sig);
    let accept = match step {
        PostStep::DownloadCert { .. } => Some("application/pem-certificate-chain"),
        _ => Some("application/json"),
    };
    let req = AcmeHttpRequest {
        method: HttpMethod::Post,
        url,
        content_type: Some("application/jose+json"),
        accept,
        body,
    };
    (State::AwaitPost(step), req)
}

#[cold]
#[inline(never)]
fn sane_unix_now(clock: &dyn Clock) -> Result<u64, AcmeError> {
    clock
        .unix_time_secs()
        .filter(|t| (MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS).contains(t))
        .ok_or(AcmeError::Der(DerError::InvalidTime))
}

fn san_covers_domain(san: &str, domain: &str) -> bool {
    if san.eq_ignore_ascii_case(domain) {
        return true;
    }
    if let Some(san_rest) = san.strip_prefix("*.") {
        if !domain.contains('*') && san_rest.contains('.') {
            if let Some(dot) = domain.find('.') {
                if dot > 0 && domain[dot + 1..].eq_ignore_ascii_case(san_rest) {
                    return true;
                }
            }
        }
    }
    false
}

fn has_invalid_url_bytes(url: &str) -> bool {
    url.bytes()
        .any(|b| b <= b' ' || b >= 0x7f || b == b'#' || b == b'\\')
}

fn parse_origin(url: &str) -> Option<(bool, String, u16)> {
    let (use_tls, rest) = if let Some(r) = url.strip_prefix("https://") {
        (true, r)
    } else if let Some(r) = url.strip_prefix("http://") {
        (false, r)
    } else {
        return None;
    };
    let (authority, path) = match rest.find('/') {
        Some(idx) => (&rest[..idx], &rest[idx..]),
        None => (rest, "/"),
    };
    if authority.is_empty() || authority.contains('@') || authority.contains('?') {
        return None;
    }
    let default_port = if use_tls { 443u16 } else { 80u16 };
    let (host, port) = match authority.split_once(':') {
        Some((h, p)) => {
            if h.is_empty() || p.is_empty() || !p.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            let port = p.parse::<u16>().ok()?;
            if port == 0 {
                return None;
            }
            (h, port)
        }
        None => (authority, default_port),
    };
    if host.is_empty() || has_invalid_url_bytes(host) || has_invalid_url_bytes(path) {
        return None;
    }
    Some((use_tls, host.to_ascii_lowercase(), port))
}

#[cfg(test)]
fn parse_https_origin(url: &str) -> Option<(String, u16)> {
    let (use_tls, host, port) = parse_origin(url)?;
    use_tls.then_some((host, port))
}

/// Returns `true` ONLY for plain `http://` loopback mock-CA directories (`127.0.0.1`,
/// `localhost`, or `[::1]` with optional valid port), restricting unauthenticated plain-HTTP
/// `Date:` clock bootstrap strictly to local test harnesses (`Audit #66 MED-01`).
#[cfg(not(all(target_os = "none", not(feature = "insecure-http"))))]
fn is_loopback_http_directory(url: &str) -> bool {
    let Some(rest) = url.strip_prefix("http://") else {
        return false;
    };
    let (authority, path) = match rest.find('/') {
        Some(idx) => (&rest[..idx], &rest[idx..]),
        None => (rest, "/"),
    };
    if authority.is_empty()
        || authority.contains('@')
        || authority.contains('?')
        || has_invalid_url_bytes(authority)
        || has_invalid_url_bytes(path)
    {
        return false;
    }
    let (host, port_opt) = if let Some(after_v6) = authority.strip_prefix("[::1]") {
        if after_v6.is_empty() {
            ("[::1]", None)
        } else if let Some(p) = after_v6.strip_prefix(':') {
            ("[::1]", Some(p))
        } else {
            return false;
        }
    } else {
        match authority.split_once(':') {
            Some((h, p)) => (h, Some(p)),
            None => (authority, None),
        }
    };
    if let Some(p) = port_opt {
        if p.is_empty() || !p.bytes().all(|b| b.is_ascii_digit()) {
            return false;
        }
        let Ok(port) = p.parse::<u16>() else {
            return false;
        };
        if port == 0 {
            return false;
        }
    }
    host == "127.0.0.1" || host == "[::1]" || host.eq_ignore_ascii_case("localhost")
}

fn validate_url_for_origin(
    pinned_origin: &Option<(bool, String, u16)>,
    url: &str,
) -> Result<(), AcmeError> {
    if url.is_empty() || has_invalid_url_bytes(url) {
        return Err(AcmeError::OriginMismatch);
    }
    let Some((pin_tls, pin_host, pin_port)) = pinned_origin else {
        return Err(AcmeError::OriginMismatch);
    };
    let Some((use_tls, host, port)) = parse_origin(url) else {
        return Err(AcmeError::OriginMismatch);
    };
    if use_tls != *pin_tls || host != *pin_host || port != *pin_port {
        return Err(AcmeError::OriginMismatch);
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn retry_wake_ms(resp: &AcmeHttpResponse<'_>, clock: &dyn Clock) -> u64 {
    let delay_ms = resp
        .retry_after_secs
        .map(|s| s.min(MAX_RETRY_AFTER_SECS).saturating_mul(1000))
        .unwrap_or(DEFAULT_POLL_INTERVAL_MS);
    clock.now_ms().saturating_add(delay_ms)
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use p256::ecdsa::SigningKey;
    use sha2::{Digest, Sha256};

    use super::*;
    use crate::SingleChallengeStore;
    use crate::alpn01::{assemble_alpn01_cert, build_alpn01_cert_tbs};

    struct TestSym;
    impl SymCrypto for TestSym {
        fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
            out.fill(0x55);
            Ok(())
        }
        fn sha256(&self, data: &[u8]) -> [u8; 32] {
            Sha256::digest(data).into()
        }
        fn aes128_gcm_encrypt_in_place(
            &self,
            _: &[u8; 16],
            _: &[u8; 12],
            _: &[u8],
            _: &mut [u8],
        ) -> Result<[u8; 16], CryptoError> {
            Err(CryptoError::HardwareFault)
        }
        fn aes128_gcm_decrypt_in_place(
            &self,
            _: &[u8; 16],
            _: &[u8; 12],
            _: &[u8],
            _: &mut [u8],
            _: &[u8; 16],
        ) -> Result<(), CryptoError> {
            Err(CryptoError::HardwareFault)
        }
    }

    struct TestSigner([u8; 65]);
    impl TestSigner {
        fn from_seed(b: u8) -> Self {
            let mut sk_bytes = [0u8; 32];
            sk_bytes[31] = b;
            let sk = SigningKey::from_bytes(&sk_bytes.into()).unwrap();
            let pk: [u8; 65] = sk
                .verifying_key()
                .to_encoded_point(false)
                .as_bytes()
                .try_into()
                .unwrap();
            Self(pk)
        }
    }
    impl AsyncP256Sign for TestSigner {
        fn public_key_sec1(&self) -> [u8; 65] {
            self.0
        }
        fn submit_p256_sign(&mut self, _: &[u8; 32]) -> Result<JobId, CryptoError> {
            Ok(JobId(1))
        }
        fn poll_p256_sign(&mut self, _: JobId) -> CryptoPoll<[u8; 64]> {
            CryptoPoll::Ready(Ok([0x11; 64]))
        }
        fn cancel_p256_sign(&mut self, _: JobId) {}
    }

    struct TestClock(u64, Option<u64>);
    impl Clock for TestClock {
        fn now_ms(&self) -> u64 {
            self.0
        }
        fn unix_time_secs(&self) -> Option<u64> {
            self.1
        }
        fn set_unix_time_secs(&mut self, s: u64) {
            self.1 = Some(s);
        }
    }

    fn pem_wrap_cert(der: &[u8]) -> alloc::string::String {
        const TBL: &[u8; 64] =
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut s = String::from("-----BEGIN CERTIFICATE-----\n");
        let mut i = 0;
        while i < der.len() {
            let b0 = der[i];
            let b1 = der.get(i + 1).copied().unwrap_or(0);
            let b2 = der.get(i + 2).copied().unwrap_or(0);
            let n = ((b0 as u32) << 16) | ((b1 as u32) << 8) | (b2 as u32);
            s.push(TBL[((n >> 18) & 63) as usize] as char);
            s.push(TBL[((n >> 12) & 63) as usize] as char);
            s.push(if i + 1 < der.len() {
                TBL[((n >> 6) & 63) as usize] as char
            } else {
                '='
            });
            s.push(if i + 2 < der.len() {
                TBL[(n & 63) as usize] as char
            } else {
                '='
            });
            i += 3;
        }
        s.push_str("\n-----END CERTIFICATE-----\n");
        s
    }

    fn drive_to_new_order(
        domain: &str,
        acct: &mut TestSigner,
        leaf: &mut TestSigner,
        sym: &TestSym,
        ch: &mut SingleChallengeStore,
        clk: &mut TestClock,
    ) -> AcmeClient {
        let mut c = AcmeClient::new(AcmeConfig {
            directory_url: String::from("https://ca.example.org/dir"),
            domains: vec![String::from(domain)],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: Some(String::from("https://ca.example.org/acct/1")),
        });
        assert!(matches!(
            c.poll(acct, leaf, sym, ch, clk),
            AcmeAction::SendHttp(_)
        ));
        c.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: br#"{"newNonce":"https://ca.example.org/nn","newAccount":"https://ca.example.org/na","newOrder":"https://ca.example.org/no"}"#,
            },
            acct,
            leaf,
            sym,
            ch,
            clk,
        );
        assert!(matches!(
            c.poll(acct, leaf, sym, ch, clk),
            AcmeAction::SendHttp(_)
        ));
        c.on_http_response(
            AcmeHttpResponse {
                status: 204,
                replay_nonce: Some("nonce-1"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: b"",
            },
            acct,
            leaf,
            sym,
            ch,
            clk,
        );
        assert!(matches!(
            c.poll(acct, leaf, sym, ch, clk),
            AcmeAction::SendHttp(_)
        ));
        c
    }

    #[test]
    fn med2_and_low1_config_domain_and_url_validation() {
        let mut acct = TestSigner::from_seed(1);
        let mut leaf = TestSigner::from_seed(2);
        let sym = TestSym;
        let mut ch = SingleChallengeStore::new();
        let clk = TestClock(100, Some(1_798_264_284));

        for bad_domain in ["*.example.org", "bad domain", "-a.example.org", ""] {
            let mut c = AcmeClient::new(AcmeConfig {
                directory_url: String::from("https://ca.example.org/dir"),
                domains: vec![String::from(bad_domain)],
                contact_email: None,
                challenge_kind: ChallengeKind::TlsAlpn01,
                account_url: None,
            });
            assert_eq!(
                c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
                AcmeAction::Failed(AcmeError::InvalidConfig)
            );
        }

        for bad_url in [
            "https://ca.example.org/dir#frag",
            "https://ca.example.org/dir\\evil",
            "https://ca.example.org/dir\u{0080}",
            "https://ca.example.org?evil=1",
        ] {
            let mut c = AcmeClient::new(AcmeConfig {
                directory_url: String::from(bad_url),
                domains: vec![String::from("ok.example.org")],
                contact_email: None,
                challenge_kind: ChallengeKind::TlsAlpn01,
                account_url: None,
            });
            assert_eq!(
                c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
                AcmeAction::Failed(AcmeError::InvalidConfig),
                "bad URL must be rejected: {bad_url}"
            );
        }
    }

    #[test]
    fn med2_new_order_and_fetch_authz_strict_states() {
        let mut acct = TestSigner::from_seed(1);
        let mut leaf = TestSigner::from_seed(2);
        let sym = TestSym;
        let mut ch = SingleChallengeStore::new();
        let mut clk = TestClock(100, Some(1_798_264_284));

        // Missing Location on NewOrder -> MissingLocation
        let mut c = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
        c.on_http_response(
            AcmeHttpResponse {
                status: 201,
                replay_nonce: Some("n2"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: br#"{"status":"ready","authorizations":[],"finalize":"https://ca.example.org/fin"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::MissingLocation)
        );

        // status == "invalid" in NewOrder -> OrderInvalid
        let mut c = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
        c.on_http_response(
            AcmeHttpResponse {
                status: 201,
                replay_nonce: Some("n2"),
                location: Some("https://ca.example.org/ord/1"),
                retry_after_secs: None,
                date_header: None,
                body: br#"{"status":"invalid","authorizations":[],"finalize":"https://ca.example.org/fin"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::OrderInvalid)
        );

        // status == "pending" with empty authorizations MUST NOT jump to BuildCsr -> BadOrder
        let mut c = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
        c.on_http_response(
            AcmeHttpResponse {
                status: 201,
                replay_nonce: Some("n2"),
                location: Some("https://ca.example.org/ord/1"),
                retry_after_secs: None,
                date_header: None,
                body: br#"{"status":"pending","authorizations":[],"finalize":"https://ca.example.org/fin"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::BadOrder)
        );

        // FetchAuthz with unknown status "weird" -> BadAuthz; "deactivated" -> AuthorizationInvalid
        for (st, want) in [
            ("weird", AcmeError::BadAuthz),
            ("deactivated", AcmeError::AuthorizationInvalid),
        ] {
            let mut c = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
            c.on_http_response(
                AcmeHttpResponse {
                    status: 201,
                    replay_nonce: Some("n2"),
                    location: Some("https://ca.example.org/ord/1"),
                    retry_after_secs: None,
                    date_header: None,
                    body: br#"{"status":"pending","authorizations":["https://ca.example.org/az/1"],"finalize":"https://ca.example.org/fin"}"#,
                },
                &acct,
                &mut leaf,
                &sym,
                &mut ch,
                &mut clk,
            );
            assert!(matches!(
                c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
                AcmeAction::SendHttp(_)
            ));
            let body = alloc::format!(
                r#"{{"status":"{st}","identifier":{{"type":"dns","value":"ok.example.org"}},"challenges":[]}}"#
            );
            c.on_http_response(
                AcmeHttpResponse {
                    status: 200,
                    replay_nonce: Some("n3"),
                    location: None,
                    retry_after_secs: None,
                    date_header: None,
                    body: body.as_bytes(),
                },
                &acct,
                &mut leaf,
                &sym,
                &mut ch,
                &mut clk,
            );
            assert_eq!(
                c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
                AcmeAction::Failed(want)
            );
        }
    }

    #[test]
    fn med1_and_med3_download_cert_san_expiry_and_nonce_cap() {
        let mut acct = TestSigner::from_seed(1);
        let mut leaf = TestSigner::from_seed(2);
        let sym = TestSym;
        let mut ch = SingleChallengeStore::new();
        let now = 1_798_264_284u64;
        let mut clk = TestClock(100, Some(now));

        // 1. Oversized Replay-Nonce (> 256 bytes) MUST be ignored (triggers MissingNonce on GetNonce).
        let mut c = AcmeClient::new(AcmeConfig {
            directory_url: String::from("https://ca.example.org/dir"),
            domains: vec![String::from("ok.example.org")],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: Some(String::from("https://ca.example.org/acct/1")),
        });
        assert!(matches!(c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk), AcmeAction::SendHttp(_)));
        c.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: br#"{"newNonce":"https://ca.example.org/nn","newAccount":"https://ca.example.org/na","newOrder":"https://ca.example.org/no"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert!(matches!(c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk), AcmeAction::SendHttp(_)));
        let huge_nonce = "a".repeat(257);
        c.on_http_response(
            AcmeHttpResponse {
                status: 204,
                replay_nonce: Some(&huge_nonce),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: b"",
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::MissingNonce)
        );

        // 2. DownloadCert with SAN mismatch -> Der(InvalidDomain)
        let mut c = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
        c.on_http_response(
            AcmeHttpResponse {
                status: 201,
                replay_nonce: Some("n2"),
                location: Some("https://ca.example.org/ord/1"),
                retry_after_secs: None,
                date_header: None,
                body: br#"{"status":"valid","authorizations":[],"finalize":"https://ca.example.org/fin","certificate":"https://ca.example.org/cert"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert!(matches!(c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk), AcmeAction::SendHttp(_)));
        let wrong_san_tbs =
            build_alpn01_cert_tbs(&leaf.public_key_sec1(), "wrong.example.org", &[0xaa; 32], now)
                .unwrap();
        let wrong_san_pem = pem_wrap_cert(&assemble_alpn01_cert(&wrong_san_tbs, &[0x11; 64]));
        c.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("n3"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: wrong_san_pem.as_bytes(),
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::Der(DerError::InvalidDomain))
        );

        // 3. DownloadCert with already-expired leaf (`not_after_unix <= now_unix`) -> Der(InvalidTime)
        let mut c = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
        c.on_http_response(
            AcmeHttpResponse {
                status: 201,
                replay_nonce: Some("n2"),
                location: Some("https://ca.example.org/ord/1"),
                retry_after_secs: None,
                date_header: None,
                body: br#"{"status":"valid","authorizations":[],"finalize":"https://ca.example.org/fin","certificate":"https://ca.example.org/cert"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert!(matches!(c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk), AcmeAction::SendHttp(_)));
        // alpn01 cert validity is [ts - 3600, ts + 86400]; pick ts 2 days in the past so not_after < now!
        let old_tbs = build_alpn01_cert_tbs(
            &leaf.public_key_sec1(),
            "ok.example.org",
            &[0xaa; 32],
            now - 2 * 86_400,
        )
        .unwrap();
        let old_pem = pem_wrap_cert(&assemble_alpn01_cert(&old_tbs, &[0x11; 64]));
        c.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("n3"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: old_pem.as_bytes(),
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::Der(DerError::InvalidTime))
        );
    }

    #[test]
    fn low1_parse_https_origin_rejects_empty_host_extra_colons_and_port_zero() {
        for bad in [
            "https://:443/dir",
            "https://a:80:443/dir",
            "https://a:0/dir",
            "https://a:/dir",
            "https://a:+443/dir",
            "https://:0/dir",
        ] {
            assert_eq!(parse_https_origin(bad), None, "url={bad} must be rejected");
        }
        assert_eq!(
            parse_https_origin("https://CA.Example.Org:8443/dir"),
            Some((String::from("ca.example.org"), 8443))
        );
        assert_eq!(
            parse_https_origin("https://ca.example.org/dir"),
            Some((String::from("ca.example.org"), 443))
        );
    }

    #[test]
    fn low2_challenge_and_order_status_fail_fast_on_terminal_and_unknown() {
        let clk = TestClock(1_000, Some(1_798_270_000));
        let cfg = AcmeConfig {
            directory_url: String::from("https://ca.example.org/dir"),
            domains: vec![String::from("ok.example.org")],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: Some(String::from("https://ca.example.org/acct/1")),
        };

        // Challenge status checks
        for (body, want) in [
            (br#"{"status":"revoked"}"#.as_slice(), Err(AcmeError::ChallengeInvalid)),
            (br#"{"status":"expired"}"#.as_slice(), Err(AcmeError::ChallengeInvalid)),
            (br#"{"status":"deactivated"}"#.as_slice(), Err(AcmeError::ChallengeInvalid)),
            (br#"{"status":"invalid"}"#.as_slice(), Err(AcmeError::ChallengeInvalid)),
            (br#"{"status":"bogus"}"#.as_slice(), Err(AcmeError::UnexpectedResponse)),
            (br#"{}"#.as_slice(), Err(AcmeError::UnexpectedResponse)),
            (br#"{"status":"pending"}"#.as_slice(), Ok(())),
            (br#"{"status":"processing"}"#.as_slice(), Ok(())),
        ] {
            let mut c = AcmeClient::new(cfg.clone());
            let mut ch = SingleChallengeStore::new();
            let res = c.handle_challenge_response(
                0,
                String::from("https://ca.example.org/ch/1"),
                0,
                AcmeHttpResponse {
                    status: 200,
                    replay_nonce: Some("n"),
                    location: None,
                    retry_after_secs: None,
                    date_header: None,
                    body,
                },
                &mut ch,
                &clk,
            );
            assert_eq!(res, want, "challenge body={}", core::str::from_utf8(body).unwrap());
        }

        // Order status checks
        for (body, want) in [
            (br#"{"status":"revoked"}"#.as_slice(), Err(AcmeError::OrderInvalid)),
            (br#"{"status":"expired"}"#.as_slice(), Err(AcmeError::OrderInvalid)),
            (br#"{"status":"deactivated"}"#.as_slice(), Err(AcmeError::OrderInvalid)),
            (br#"{"status":"invalid"}"#.as_slice(), Err(AcmeError::OrderInvalid)),
            (br#"{"status":"unknown"}"#.as_slice(), Err(AcmeError::UnexpectedResponse)),
            (br#"{}"#.as_slice(), Err(AcmeError::UnexpectedResponse)),
            (br#"{"status":"pending"}"#.as_slice(), Ok(())),
            (br#"{"status":"processing"}"#.as_slice(), Ok(())),
            (br#"{"status":"ready"}"#.as_slice(), Ok(())),
        ] {
            let mut c = AcmeClient::new(cfg.clone());
            let res = c.handle_order_response(
                0,
                AcmeHttpResponse {
                    status: 200,
                    replay_nonce: Some("n"),
                    location: None,
                    retry_after_secs: None,
                    date_header: None,
                    body,
                },
                &clk,
            );
            assert_eq!(res, want, "order body={}", core::str::from_utf8(body).unwrap());
        }
    }

    #[test]
    fn med4_download_cert_rejects_future_leaf_and_invalid_intermediate_validity() {
        let mut acct = TestSigner::from_seed(1);
        let mut leaf = TestSigner::from_seed(2);
        let sym = TestSym;
        let mut ch = SingleChallengeStore::new();
        let now = 1_798_270_000u64;
        let mut clk = TestClock(100, Some(now));

        let drive_to_download = |acct: &mut TestSigner,
                                 leaf: &mut TestSigner,
                                 ch: &mut SingleChallengeStore,
                                 clk: &mut TestClock| {
            let mut c = drive_to_new_order("ok.example.org", acct, leaf, &sym, ch, clk);
            c.on_http_response(
                AcmeHttpResponse {
                    status: 201,
                    replay_nonce: Some("n2"),
                    location: Some("https://ca.example.org/ord/1"),
                    retry_after_secs: None,
                    date_header: None,
                    body: br#"{"status":"valid","authorizations":[],"finalize":"https://ca.example.org/fin","certificate":"https://ca.example.org/cert"}"#,
                },
                acct,
                leaf,
                &sym,
                ch,
                clk,
            );
            assert!(matches!(
                c.poll(acct, leaf, &sym, ch, clk),
                AcmeAction::SendHttp(_)
            ));
            c
        };

        let leaf_pk = leaf.public_key_sec1();
        let make_cert = |domain: &str, ts: u64| -> Vec<u8> {
            // alpn01 cert validity is [ts - 3600, ts + 86400]
            let tbs = build_alpn01_cert_tbs(&leaf_pk, domain, &[0xaa; 32], ts).unwrap();
            assemble_alpn01_cert(&tbs, &[0x11; 64])
        };

        // 1. Leaf not_before > now + 3600 (ts = now + 7201 -> not_before = now + 3601) -> InvalidTime
        let mut c = drive_to_download(&mut acct, &mut leaf, &mut ch, &mut clk);
        let future_leaf_pem = pem_wrap_cert(&make_cert("ok.example.org", now + 7_201));
        c.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("n3"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: future_leaf_pem.as_bytes(),
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::Der(DerError::InvalidTime))
        );

        // 2. Valid leaf + EXPIRED intermediate -> InvalidTime
        let mut c = drive_to_download(&mut acct, &mut leaf, &mut ch, &mut clk);
        let valid_leaf = make_cert("ok.example.org", now);
        let expired_inter = make_cert("inter.example.org", now - 2 * 86_400);
        let mut chain_pem = pem_wrap_cert(&valid_leaf);
        chain_pem.push_str(&pem_wrap_cert(&expired_inter));
        c.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("n3"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: chain_pem.as_bytes(),
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::Der(DerError::InvalidTime))
        );

        // 3. Valid leaf + FUTURE-dated intermediate (not_before > now + 3600) -> InvalidTime
        let mut c = drive_to_download(&mut acct, &mut leaf, &mut ch, &mut clk);
        let future_inter = make_cert("inter.example.org", now + 7_201);
        let mut chain_pem2 = pem_wrap_cert(&valid_leaf);
        chain_pem2.push_str(&pem_wrap_cert(&future_inter));
        c.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("n3"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: chain_pem2.as_bytes(),
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::Der(DerError::InvalidTime))
        );

        // 4. Valid leaf + valid intermediate -> Done!
        let mut c = drive_to_download(&mut acct, &mut leaf, &mut ch, &mut clk);
        let valid_inter = make_cert("inter.example.org", now);
        let mut good_pem = pem_wrap_cert(&valid_leaf);
        good_pem.push_str(&pem_wrap_cert(&valid_inter));
        c.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("n3"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: good_pem.as_bytes(),
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert!(matches!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Done(_)
        ));
    }

    #[test]
    fn med1_and_low2_https_date_2xx_rollback_guard_nonce_b64url_and_valid_authz_id() {
        let mut acct = TestSigner::from_seed(1);
        let mut leaf = TestSigner::from_seed(2);
        let sym = TestSym;
        let mut ch = SingleChallengeStore::new();
        let mut clk = TestClock(100, Some(1_798_286_400)); // 2026-12-26 12:00:00 GMT

        // 1. Non-base64url Replay-Nonce MUST NOT be stored (GetNonce -> MissingNonce)
        //    and non-2xx HTTPS Date: MUST NOT mutate the clock!
        let mut c = AcmeClient::new(AcmeConfig {
            directory_url: String::from("https://ca.example.org/dir"),
            domains: vec![String::from("ok.example.org")],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: Some(String::from("https://ca.example.org/acct/1")),
        });
        assert!(matches!(
            c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::SendHttp(_)
        ));
        c.on_http_response(
            AcmeHttpResponse {
                status: 500,
                replay_nonce: Some("bad nonce+with/chars=="),
                location: None,
                retry_after_secs: None,
                date_header: Some("Sat, 26 Dec 2026 05:51:24 GMT"),
                body: b"err",
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(clk.unix_time_secs(), Some(1_798_286_400), "non-2xx Date must not mutate clock");
        assert!(c.nonce.is_none(), "invalid base64url Replay-Nonce must not be stored");

        // 2. Trusted HTTPS clock must NOT roll back > MAX_BACKWARD_STEP_SECS on subsequent 2xx Date:
        let mut c2 = AcmeClient::new(AcmeConfig {
            directory_url: String::from("https://ca.example.org/dir"),
            domains: vec![String::from("ok.example.org")],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: Some(String::from("https://ca.example.org/acct/1")),
        });
        assert!(matches!(
            c2.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::SendHttp(_)
        ));
        c2.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some("Sat, 26 Dec 2026 12:00:00 GMT"),
                body: br#"{"newNonce":"https://ca.example.org/nn","newAccount":"https://ca.example.org/na","newOrder":"https://ca.example.org/no"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(clk.unix_time_secs(), Some(1_798_286_400));
        assert!(matches!(
            c2.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::SendHttp(_)
        ));
        // Second 2xx response tries to roll clock back 6 hours -> MUST be ignored!
        c2.on_http_response(
            AcmeHttpResponse {
                status: 204,
                replay_nonce: Some("good_nonce-123"),
                location: None,
                retry_after_secs: None,
                date_header: Some("Sat, 26 Dec 2026 05:51:24 GMT"),
                body: b"",
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            clk.unix_time_secs(),
            Some(1_798_286_400),
            "already-trusted HTTPS clock must not roll back > MAX_BACKWARD_STEP_SECS"
        );

        // 3. Even a "valid" FetchAuthz with mismatched identifier MUST fail with BadAuthz (`LOW-2`)
        let mut c3 = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
        c3.on_http_response(
            AcmeHttpResponse {
                status: 201,
                replay_nonce: Some("n2"),
                location: Some("https://ca.example.org/ord/1"),
                retry_after_secs: None,
                date_header: None,
                body: br#"{"status":"pending","authorizations":["https://ca.example.org/az/1"],"finalize":"https://ca.example.org/fin"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert!(matches!(
            c3.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::SendHttp(_)
        ));
        c3.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("n3"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: br#"{"status":"valid","identifier":{"type":"dns","value":"evil.example.org"},"challenges":[]}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c3.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::BadAuthz)
        );
    }

    #[test]
    fn audit66_med01_plain_http_date_loopback_gate_and_min_sane_unix_consistency() {
        let mut acct = TestSigner::from_seed(11);
        let mut leaf = TestSigner::from_seed(12);
        let sym = TestSym;
        let mut ch = SingleChallengeStore::new();

        // 1. Non-loopback plain HTTP directories MUST NEVER bootstrap wall clock from `Date:`.
        assert!(!is_loopback_http_directory("http://127.0.0.1:0/dir"));
        {
            let clk = TestClock(100, None);
            let mut c_zero = AcmeClient::new(AcmeConfig {
                directory_url: String::from("http://127.0.0.1:0/dir"),
                domains: vec![String::from("ok.example.org")],
                contact_email: None,
                challenge_kind: ChallengeKind::TlsAlpn01,
                account_url: None,
            });
            assert_eq!(
                c_zero.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
                AcmeAction::Failed(AcmeError::InvalidConfig)
            );
        }
        for url in [
            "http://ca.example.org/dir",
            "http://10.77.0.1:14000/dir",
            "http://127.0.0.1.evil.org/dir",
            "http://localhost.evil.org:8080/dir",
        ] {
            assert!(!is_loopback_http_directory(url), "url={url}");
            let mut clk = TestClock(100, None);
            let mut c = AcmeClient::new(AcmeConfig {
                directory_url: String::from(url),
                domains: vec![String::from("ok.example.org")],
                contact_email: None,
                challenge_kind: ChallengeKind::TlsAlpn01,
                account_url: None,
            });
            assert!(matches!(
                c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
                AcmeAction::SendHttp(_)
            ));
            c.on_http_response(
                AcmeHttpResponse {
                    status: 200,
                    replay_nonce: None,
                    location: None,
                    retry_after_secs: None,
                    date_header: Some("Sat, 26 Dec 2026 12:00:00 GMT"),
                    body: br#"{"newNonce":"http://ca.example.org/nn","newAccount":"http://ca.example.org/na","newOrder":"http://ca.example.org/no"}"#,
                },
                &acct,
                &mut leaf,
                &sym,
                &mut ch,
                &mut clk,
            );
            assert_eq!(
                clk.unix_time_secs(),
                None,
                "Audit #66 MED-01: non-loopback plain HTTP {url} MUST NOT mutate clock"
            );
        }

        // 2. Loopback plain HTTP directory uses `MIN_SANE_UNIX_SECS` consistently (not `3600`):
        //    a bogus pre-2024 clock (e.g. `4000` > `3600` but `< MIN_SANE_UNIX_SECS`) IS treated as
        //    unsynced and bootstrapped, whereas an already-synced clock (`>= MIN_SANE_UNIX_SECS`)
        //    is NOT overwritten by plain HTTP.
        let mut clk_unsynced = TestClock(100, Some(4000));
        let mut c_lo = AcmeClient::new(AcmeConfig {
            directory_url: String::from("http://127.0.0.1:14000/dir"),
            domains: vec![String::from("ok.example.org")],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: None,
        });
        assert!(matches!(
            c_lo.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk_unsynced),
            AcmeAction::SendHttp(_)
        ));
        c_lo.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some("Sat, 26 Dec 2026 12:00:00 GMT"),
                body: br#"{"newNonce":"http://127.0.0.1:14000/nn","newAccount":"http://127.0.0.1:14000/na","newOrder":"http://127.0.0.1:14000/no"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk_unsynced,
        );
        assert_eq!(clk_unsynced.unix_time_secs(), Some(1_798_286_400));

        // Already synced (`>= MIN_SANE_UNIX_SECS`) -> plain HTTP loopback MUST NOT overwrite it.
        let mut clk_synced = TestClock(100, Some(MIN_SANE_UNIX_SECS + 10));
        let mut c_lo2 = AcmeClient::new(AcmeConfig {
            directory_url: String::from("http://localhost:14000/dir"),
            domains: vec![String::from("ok.example.org")],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: None,
        });
        assert!(matches!(
            c_lo2.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk_synced),
            AcmeAction::SendHttp(_)
        ));
        c_lo2.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some("Sat, 26 Dec 2026 12:00:00 GMT"),
                body: br#"{"newNonce":"http://localhost:14000/nn","newAccount":"http://localhost:14000/na","newOrder":"http://localhost:14000/no"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk_synced,
        );
        assert_eq!(clk_synced.unix_time_secs(), Some(MIN_SANE_UNIX_SECS + 10));
    }

    #[test]
    fn audit77_download_cert_requires_sane_clock_and_http_origin_pinning_and_fail_clears_state() {
        let mut acct = TestSigner::from_seed(21);
        let mut leaf = TestSigner::from_seed(22);
        let sym = TestSym;
        let mut ch = SingleChallengeStore::new();
        let now = 1_798_270_000u64;

        let leaf_pk = leaf.public_key_sec1();
        let valid_tbs = build_alpn01_cert_tbs(&leaf_pk, "ok.example.org", &[0xaa; 32], now).unwrap();
        let valid_pem = pem_wrap_cert(&assemble_alpn01_cert(&valid_tbs, &[0x11; 64]));

        // 1. DownloadCert MUST fail closed (`Der(InvalidTime)`) if clock is unsynced or out of sane bounds!
        for bad_clock in [None, Some(0), Some(100), Some(MIN_SANE_UNIX_SECS - 1), Some(MAX_SANE_UNIX_SECS + 1)] {
            let mut clk = TestClock(100, Some(now));
            let mut c = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
            c.on_http_response(
                AcmeHttpResponse {
                    status: 201,
                    replay_nonce: Some("n2"),
                    location: Some("https://ca.example.org/ord/1"),
                    retry_after_secs: None,
                    date_header: None,
                    body: br#"{"status":"valid","authorizations":[],"finalize":"https://ca.example.org/fin","certificate":"https://ca.example.org/cert"}"#,
                },
                &acct,
                &mut leaf,
                &sym,
                &mut ch,
                &mut clk,
            );
            assert!(matches!(c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk), AcmeAction::SendHttp(_)));
            clk.1 = bad_clock;
            c.on_http_response(
                AcmeHttpResponse {
                    status: 200,
                    replay_nonce: Some("n3"),
                    location: None,
                    retry_after_secs: None,
                    date_header: None,
                    body: valid_pem.as_bytes(),
                },
                &acct,
                &mut leaf,
                &sym,
                &mut ch,
                &mut clk,
            );
            assert_eq!(
                c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
                AcmeAction::Failed(AcmeError::Der(DerError::InvalidTime)),
                "DownloadCert MUST reject bad_clock={bad_clock:?}"
            );
            // Audit #77: `fail()` MUST clear partial in-flight state!
            assert!(c.nonce.is_none());
            assert!(c.order_url.is_none());
            assert!(c.finalize_url.is_none());
            assert!(c.authorizations.is_empty());
        }

        // 2. Plain `http://` test directory still pins `(scheme, host, port)` and rejects cross-origin redirect!
        let mut clk = TestClock(100, Some(now));
        let mut c_http = AcmeClient::new(AcmeConfig {
            directory_url: String::from("http://127.0.0.1:14000/dir"),
            domains: vec![String::from("ok.example.org")],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: None,
        });
        assert!(matches!(c_http.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk), AcmeAction::SendHttp(_)));
        c_http.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: br#"{"newNonce":"http://evil.example.org:14000/nn","newAccount":"http://127.0.0.1:14000/na","newOrder":"http://127.0.0.1:14000/no"}"#,
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk,
        );
        assert_eq!(
            c_http.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
            AcmeAction::Failed(AcmeError::OriginMismatch)
        );
    }

    #[test]
    fn helium104_low5_and_low6_alpn01_requires_sane_clock_and_unexpected_response_does_not_mutate_clock_or_nonce() {
        let mut acct = TestSigner::from_seed(31);
        let mut leaf = TestSigner::from_seed(32);
        let sym = TestSym;
        let mut ch = SingleChallengeStore::new();
        let now = 1_798_270_000u64;

        // 1. LOW-5: FetchAuthz TLS-ALPN-01 MUST fail closed with `Der(InvalidTime)` when
        //    wall clock is unsynced (`None`, `0`, `< MIN_SANE_UNIX_SECS`, `> MAX_SANE_UNIX_SECS`).
        for bad_clock in [None, Some(0), Some(MIN_SANE_UNIX_SECS - 1), Some(MAX_SANE_UNIX_SECS + 1)] {
            let mut clk = TestClock(100, Some(now));
            let mut c = drive_to_new_order("ok.example.org", &mut acct, &mut leaf, &sym, &mut ch, &mut clk);
            c.on_http_response(
                AcmeHttpResponse {
                    status: 201,
                    replay_nonce: Some("n2"),
                    location: Some("https://ca.example.org/ord/1"),
                    retry_after_secs: None,
                    date_header: None,
                    body: br#"{"status":"pending","authorizations":["https://ca.example.org/az/1"],"finalize":"https://ca.example.org/fin"}"#,
                },
                &acct,
                &mut leaf,
                &sym,
                &mut ch,
                &mut clk,
            );
            assert!(matches!(c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk), AcmeAction::SendHttp(_)));
            clk.1 = bad_clock;
            c.on_http_response(
                AcmeHttpResponse {
                    status: 200,
                    replay_nonce: Some("n3"),
                    location: None,
                    retry_after_secs: None,
                    date_header: None,
                    body: br#"{"status":"pending","identifier":{"type":"dns","value":"ok.example.org"},"challenges":[{"type":"tls-alpn-01","url":"https://ca.example.org/ch/1","token":"valid_token-12345"}]}"#,
                },
                &acct,
                &mut leaf,
                &sym,
                &mut ch,
                &mut clk,
            );
            assert_eq!(
                c.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk),
                AcmeAction::Failed(AcmeError::Der(DerError::InvalidTime)),
                "LOW-5: FetchAuthz TLS-ALPN-01 MUST reject bad_clock={bad_clock:?}"
            );
        }

        // 2. LOW-6: Calling `on_http_response` while NOT in an `Await*` state (e.g. `GetDirectory`
        //    or `Failed`) MUST NOT harvest `replay_nonce` or mutate `clock` from `Date:`!
        let mut clk_unexp = TestClock(100, None);
        let mut c_idle = AcmeClient::new(AcmeConfig {
            directory_url: String::from("https://ca.example.org/dir"),
            domains: vec![String::from("ok.example.org")],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: None,
        });
        // State is `GetDirectory` (before `poll()` transitions to `AwaitDirectory`).
        c_idle.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("injected_nonce"),
                location: None,
                retry_after_secs: None,
                date_header: Some("Sat, 26 Dec 2026 12:00:00 GMT"),
                body: b"{}",
            },
            &acct,
            &mut leaf,
            &sym,
            &mut ch,
            &mut clk_unexp,
        );
        assert_eq!(
            clk_unexp.unix_time_secs(),
            None,
            "LOW-6: unexpected-state response MUST NOT mutate clock"
        );
        assert!(
            c_idle.nonce.is_none(),
            "LOW-6: unexpected-state response MUST NOT harvest replay_nonce"
        );
        assert_eq!(
            c_idle.poll(&mut acct, &mut leaf, &sym, &mut ch, &clk_unexp),
            AcmeAction::Failed(AcmeError::UnexpectedResponse)
        );
    }
}
