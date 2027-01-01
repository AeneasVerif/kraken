//! Sans-IO outbound ACME v2 renewal & SNTP v4 wall-clock sync hooks.
//!
//! Designed to run completely non-blockingly alongside the main visitor event loop:
//! - Never stalls `smoltcp` or blocks incoming HTTPS/HTTP connections.
//! - Automatically arms/clears `SingleChallengeStore` (`HTTP-01` & `TLS-ALPN-01`).
//! - Hot-reloads [`CertStore`] and atomically persists `SlotId::CertBundle` +
//!   `SlotId::AcmeAccount` to [`bao_traits::NvStore`] upon successful renewal.

use alloc::string::String;

use acme_min::{
    AcmeAction, AcmeClient, AcmeConfig, AcmeError, AcmeHttpRequest, AcmeHttpResponse,
    RenewalPolicy, RenewalScheduler, SNTP_PACKET_LEN, SingleChallengeStore, SntpError,
    SntpTimestamp, StoredAcmeAccount, build_request, sync_clock_from_http_date,
    sync_clock_from_sntp,
};
use bao_traits::{
    AcmeChallengeStore, AsyncP256Sign, Clock, NvError, NvStore, SlotId, SymCrypto,
};

use crate::cert::CertStore;

/// Events emitted by [`AcmeDriver::poll`] for the caller's outbound HTTP/HTTPS transport.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AcmeDriverEvent {
    /// No renewal is due (or ACME is not configured).
    Idle,
    /// Execute this outbound HTTP/HTTPS request and deliver the response via `on_http_response`.
    SendHttp(AcmeHttpRequest),
    /// Wait until `clock.now_ms() >= wake_ms` before polling again.
    WaitUntilMs(u64),
    /// Waiting on async P-256 signing hardware; yield and poll again next tick.
    PendingCrypto,
    /// Certificate issued/renewed, hot-reloaded into TLS config, and persisted to `NvStore`!
    CertRenewed {
        not_before_unix: u64,
        not_after_unix: u64,
        nv_persisted: bool,
    },
    /// Issuance failed; exponential backoff scheduled (`backoff_ms`).
    Failed { err: AcmeError, backoff_ms: u64 },
}

/// Non-blocking sans-IO ACME renewal coordinator + shared `SingleChallengeStore`.
pub struct AcmeDriver {
    config: Option<AcmeConfig>,
    scheduler: RenewalScheduler,
    client: Option<AcmeClient>,
    challenges: SingleChallengeStore,
    account_url: Option<String>,
    awaiting_http: bool,
}

impl AcmeDriver {
    pub fn new(policy: RenewalPolicy) -> Self {
        Self {
            config: None,
            scheduler: RenewalScheduler::new(policy),
            client: None,
            challenges: SingleChallengeStore::new(),
            account_url: None,
            awaiting_http: false,
        }
    }

    /// Returns `true` when an ACME issuance/renewal state machine is currently active (`MED-3`).
    #[inline]
    pub fn is_acme_active(&self) -> bool {
        self.client.is_some()
    }

    /// Set ACME configuration. Refuses to overwrite `self.config` while an ACME renewal is
    /// currently active (`MED-3`). Clears any cached `account_url` when switching
    /// `directory_url` (`Neon #32 LOW-05`).
    pub fn set_config(&mut self, mut config: AcmeConfig) {
        if self.is_acme_active() {
            return;
        }
        let directory_changed = self
            .config
            .as_ref()
            .is_some_and(|prev| prev.directory_url != config.directory_url);
        if directory_changed {
            self.account_url = None;
        }
        if config.account_url.is_none() {
            config.account_url = self.account_url.clone();
        } else {
            self.account_url = config.account_url.clone();
        }
        self.config = Some(config);
    }

    /// Atomically install `config` and trigger renewal ONLY if no ACME renewal is currently
    /// active (`MED-3`). Returns `false` without modifying `self.config` if already active.
    pub fn try_start_acme_with_config(&mut self, config: AcmeConfig) -> bool {
        if self.is_acme_active() {
            return false;
        }
        self.set_config(config);
        self.trigger_renewal_now()
    }

    pub fn challenges(&self) -> &SingleChallengeStore {
        &self.challenges
    }

    pub fn challenges_mut(&mut self) -> &mut SingleChallengeStore {
        &mut self.challenges
    }

    pub fn account_url(&self) -> Option<&str> {
        self.account_url.as_deref()
    }

    fn set_account_url(&mut self, url: String) {
        if let Some(cfg) = &mut self.config {
            cfg.account_url = Some(url.clone());
        }
        self.account_url = Some(url);
    }

    fn clear_inflight(&mut self) {
        self.client = None;
        self.awaiting_http = false;
        self.challenges.clear_http01();
        self.challenges.clear_alpn01_cert();
    }

    /// Clear any cached or configured ACME account URL (`kid`), forcing `AcmeClient` to
    /// register the active account key via `NewAccount` (`XAUD-02-R3-04`).
    /// Ignored while an ACME renewal is currently active (`Neon #32 LOW-05`).
    pub fn clear_account_url(&mut self) {
        if self.is_acme_active() {
            return;
        }
        self.account_url = None;
        if let Some(cfg) = &mut self.config {
            cfg.account_url = None;
        }
    }

    /// Restore persisted ACME account URL (`kid`) from `SlotId::AcmeAccount`.
    /// Returns `Ok(false)` without mutating state while an ACME renewal is active (`Neon #32 LOW-05`).
    pub fn load_account_from_nv(
        &mut self,
        nv: &dyn NvStore,
        scratch: &mut [u8],
    ) -> Result<bool, NvError> {
        if self.is_acme_active() {
            return Ok(false);
        }
        match nv.load(SlotId::AcmeAccount, scratch)? {
            None => Ok(false),
            Some(len) => {
                let acc = StoredAcmeAccount::decode(&scratch[..len])?;
                self.set_account_url(acc.account_url);
                Ok(true)
            }
        }
    }

    /// Force-start a renewal immediately if ACME is configured and not already active.
    pub fn trigger_renewal_now(&mut self) -> bool {
        if self.client.is_some() {
            return false;
        }
        let Some(cfg) = self.config.clone() else {
            return false;
        };
        self.client = Some(AcmeClient::new(cfg));
        self.awaiting_http = false;
        true
    }

    /// Advance the non-blocking ACME renewal state machine.
    #[allow(clippy::too_many_arguments)]
    pub fn poll<A, L, S, C>(
        &mut self,
        account_signer: &mut A,
        leaf_signer: &mut L,
        sym: &S,
        clock: &C,
        nv: &mut dyn NvStore,
        certs: &mut CertStore,
    ) -> AcmeDriverEvent
    where
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        C: Clock,
    {
        if self.client.is_none()
            && (self.config.is_none()
                || !self
                    .scheduler
                    .should_renew(clock.unix_time_secs(), clock.now_ms(), certs.validity())
                || !self.trigger_renewal_now())
        {
            return AcmeDriverEvent::Idle;
        }

        if self.awaiting_http {
            return AcmeDriverEvent::PendingCrypto;
        }

        self.poll_active(account_signer, leaf_signer, sym, clock, nv, certs)
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn poll_active<A, L, S, C>(
        &mut self,
        account_signer: &mut A,
        leaf_signer: &mut L,
        sym: &S,
        clock: &C,
        nv: &mut dyn NvStore,
        certs: &mut CertStore,
    ) -> AcmeDriverEvent
    where
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        C: Clock,
    {
        let Some(client) = self.client.as_mut() else {
            return AcmeDriverEvent::Idle;
        };
        let action = client.poll(account_signer, leaf_signer, sym, &mut self.challenges, clock);

        match action {
            AcmeAction::SendHttp(req) => {
                self.awaiting_http = true;
                AcmeDriverEvent::SendHttp(req)
            }
            AcmeAction::WaitUntilMs(ms) => AcmeDriverEvent::WaitUntilMs(ms),
            AcmeAction::PendingCrypto => AcmeDriverEvent::PendingCrypto,
            AcmeAction::Done(issued) => {
                // `RA16-H02`: Validate & hot-reload TLS cert chain BEFORE clearing inflight state,
                // recording renewal success, or persisting to `NvStore`, so an oversized chain
                // (`> MAX_SERVER_CERT_MSG_BYTES`) keeps the prior valid cert and backs off cleanly.
                if !certs.set_chain(
                    issued.cert_chain_der,
                    issued.not_before_unix,
                    issued.not_after_unix,
                ) {
                    return AcmeDriverEvent::Failed {
                        err: AcmeError::Der(acme_min::DerError::InvalidLength),
                        backoff_ms: self.on_transport_error(clock.now_ms()),
                    };
                }

                self.clear_inflight();
                self.scheduler.record_success();
                if self.scheduler.should_renew(
                    clock.unix_time_secs(),
                    clock.now_ms(),
                    certs.validity(),
                ) {
                    // `Neon #32 MED-02`: If the newly issued cert is still inside the renewal
                    // window (e.g. short-lived cert or skewed clock), arm backoff to prevent an
                    // unthrottled renewal storm and RRAM flash wearout.
                    let _ = self.scheduler.record_failure(clock.now_ms());
                }

                let cert_ok = certs.persist_to_nv(nv).is_ok();
                let mut acct_ok = true;
                if !issued.account_url.is_empty() {
                    let stored = StoredAcmeAccount {
                        account_url: issued.account_url,
                    };
                    acct_ok = stored
                        .try_encode()
                        .and_then(|bytes| nv.store(SlotId::AcmeAccount, &bytes))
                        .is_ok();
                    self.set_account_url(stored.account_url);
                }

                AcmeDriverEvent::CertRenewed {
                    not_before_unix: issued.not_before_unix,
                    not_after_unix: issued.not_after_unix,
                    nv_persisted: cert_ok && acct_ok,
                }
            }
            AcmeAction::Failed(err) => AcmeDriverEvent::Failed {
                err,
                backoff_ms: self.on_transport_error(clock.now_ms()),
            },
        }
    }

    /// Feed an inbound HTTP/HTTPS response for the previously emitted [`AcmeDriverEvent::SendHttp`].
    #[cold]
    #[inline(never)]
    pub fn on_http_response<A, L, S, C>(
        &mut self,
        resp: AcmeHttpResponse<'_>,
        account_signer: &A,
        leaf_signer: &mut L,
        sym: &S,
        clock: &mut C,
    ) where
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        C: Clock,
    {
        if !self.awaiting_http {
            return;
        }
        self.awaiting_http = false;
        if let Some(client) = self.client.as_mut() {
            client.on_http_response(
                resp,
                account_signer,
                leaf_signer,
                sym,
                &mut self.challenges,
                clock,
            );
        }
    }

    /// Abort an in-flight outbound HTTP request (e.g. transport timeout/disconnect)
    /// and schedule exponential backoff.
    #[cold]
    #[inline(never)]
    pub fn on_transport_error(&mut self, now_ms: u64) -> u64 {
        self.clear_inflight();
        self.scheduler.record_failure(now_ms)
    }
}

/// Maximum lifetime (ms) of an in-flight SNTP transmit-timestamp origin cookie (`Neon #32 LOW-04`).
const SNTP_COOKIE_TTL_MS: u64 = 10_000;

/// Non-blocking sans-IO SNTP v4 wall-clock sync scheduler.
#[derive(Debug, Clone, Copy)]
pub struct SntpDriver {
    interval_ms: u64,
    retry_ms: u64,
    next_poll_ms: u64,
    inflight_cookie: Option<[u8; 8]>,
    cookie_expires_ms: u64,
}

impl SntpDriver {
    pub const fn new(interval_ms: u64, retry_ms: u64) -> Self {
        Self {
            interval_ms,
            retry_ms,
            next_poll_ms: 0,
            inflight_cookie: None,
            cookie_expires_ms: 0,
        }
    }

    fn record_sync(&mut self, now_ms: u64) {
        self.inflight_cookie = None;
        self.cookie_expires_ms = 0;
        self.next_poll_ms = now_ms.saturating_add(self.interval_ms);
    }

    /// Return a ready-to-send 48-byte SNTP v4 UDP request packet when a sync is due.
    pub fn poll_request<C: Clock, S: SymCrypto>(
        &mut self,
        clock: &C,
        sym: &mut S,
    ) -> Option<[u8; SNTP_PACKET_LEN]> {
        let now_ms = clock.now_ms();
        if now_ms < self.next_poll_ms {
            return None;
        }
        let mut cookie = [0u8; 8];
        if sym.fill_random(&mut cookie).is_err() || cookie == [0u8; 8] {
            if sym.fill_random(&mut cookie).is_err() || cookie == [0u8; 8] {
                // Fail closed (`XAUD-02-R2-04` / `Neon #32 LOW-04`): clear any stale
                // `inflight_cookie` and never fall back to predictable `now_ms`.
                self.inflight_cookie = None;
                self.cookie_expires_ms = 0;
                self.next_poll_ms = now_ms.saturating_add(self.retry_ms);
                return None;
            }
        }
        self.inflight_cookie = Some(cookie);
        self.cookie_expires_ms = now_ms.saturating_add(SNTP_COOKIE_TTL_MS);
        // Schedule next retry in case UDP packet is lost; overwritten on valid reply.
        self.next_poll_ms = now_ms.saturating_add(self.retry_ms);
        Some(build_request(cookie))
    }

    /// Validate an incoming 48-byte SNTP v4 UDP reply and update `clock`.
    ///
    /// Fails closed (`Err(SntpError::OriginMismatch)`) whenever no SNTP request is
    /// currently in flight (`inflight_cookie.is_none()`) or the cookie TTL expired
    /// (`Neon #32 LOW-04`), preventing off-path UDP/123 spoofing from stepping the wall clock (`F-08`).
    pub fn on_response<C: Clock>(
        &mut self,
        pkt: &[u8],
        clock: &mut C,
    ) -> Result<SntpTimestamp, SntpError> {
        let Some(expected_cookie) = self.inflight_cookie else {
            return Err(SntpError::OriginMismatch);
        };
        if clock.now_ms() > self.cookie_expires_ms {
            self.inflight_cookie = None;
            self.cookie_expires_ms = 0;
            return Err(SntpError::OriginMismatch);
        }
        let ts = sync_clock_from_sntp(clock, pkt, Some(expected_cookie))?;
        self.record_sync(clock.now_ms());
        Ok(ts)
    }

    /// Fallback wall-clock bootstrap from an HTTP `Date:` header (when UDP/123 is blocked).
    pub fn on_http_date_fallback<C: Clock>(
        &mut self,
        header_val: &str,
        clock: &mut C,
    ) -> Result<u64, SntpError> {
        let unix = sync_clock_from_http_date(clock, header_val)?;
        self.record_sync(clock.now_ms());
        Ok(unix)
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use acme_min::ChallengeKind;

    use super::*;

    fn mk_cfg(domain: &str) -> AcmeConfig {
        AcmeConfig {
            directory_url: String::from("https://ca.example.org/dir"),
            domains: vec![String::from(domain)],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: None,
        }
    }

    #[test]
    fn med3_acme_driver_guards_config_while_active() {
        let mut drv = AcmeDriver::new(RenewalPolicy::default());
        assert!(!drv.is_acme_active());
        assert!(drv.try_start_acme_with_config(mk_cfg("first.example.org")));
        assert!(drv.is_acme_active());

        // Attempting to overwrite config or start another renewal while active MUST be ignored.
        assert!(!drv.try_start_acme_with_config(mk_cfg("second.example.org")));
        drv.set_config(mk_cfg("third.example.org"));
        assert_eq!(
            drv.config.as_ref().unwrap().domains,
            vec![String::from("first.example.org")]
        );

        // Once the active run finishes/aborts, a new config can be started cleanly.
        let _ = drv.on_transport_error(1_000);
        assert!(!drv.is_acme_active());
        assert!(drv.try_start_acme_with_config(mk_cfg("second.example.org")));
        assert!(drv.is_acme_active());
        assert_eq!(
            drv.config.as_ref().unwrap().domains,
            vec![String::from("second.example.org")]
        );
    }
}
