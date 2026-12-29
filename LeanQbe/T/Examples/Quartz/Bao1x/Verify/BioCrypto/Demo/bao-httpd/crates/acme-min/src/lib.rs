#![no_std]
#![forbid(unsafe_code)]
//! Minimal `no_std + alloc` RFC 8555 ACME v2 client, RFC 8737 TLS-ALPN-01 cert builder,
//! PKCS#10 DER CSR builder, SNTP v4 client + HTTP Date fallback, and power-loss-safe
//! dual-slot A/B `NvStore` for `bao-httpd` on Baochip-1x.

extern crate alloc;

pub mod alpn01;
pub mod base64url;
pub mod client;
pub mod csr;
pub mod der;
pub mod json;
pub mod jws;
pub mod nv_ab;
pub mod renew;
pub mod sntp;

use alloc::vec::Vec;
use bao_traits::AcmeChallengeStore;

pub use alpn01::{ACME_TLS_ALPN_PROTO, assemble_alpn01_cert, build_alpn01_cert_sync, build_alpn01_cert_tbs};
pub use client::{
    AcmeAction, AcmeClient, AcmeConfig, AcmeError, AcmeHttpRequest, AcmeHttpResponse,
    ChallengeKind, IssuedCertificate, MAX_AUTHORIZATIONS, MAX_CHALLENGES,
    MAX_ISSUED_CERT_CHAIN_LEN, MAX_REPLAY_NONCE_LEN, MAX_RETRY_AFTER_SECS,
};
pub use csr::{assemble_csr, build_csr_sync, build_csr_tbs};
pub use der::{
    DerError, MAX_SAN_DNS_NAMES, parse_pem_cert_chain, parse_pem_cert_chain_bounded,
    parse_x509_san_dns_names, parse_x509_spki_p256, parse_x509_validity, validate_dns_name,
    validate_non_wildcard_dns_name, validate_p256_pubkey_sec1,
};
pub use jws::{
    JwsAuth, PendingJws, canonical_jwk_p256, jwk_thumbprint_p256, key_authorization,
    validate_acme_token,
};
pub use nv_ab::{
    DualSlotNvStore, FlashStorage, MemFlash, NvLayout, RECORD_OVERHEAD, SlotPartition,
    StoredAcmeAccount, StoredCertBundle, crc32_ieee,
};
pub use renew::{RenewalPolicy, RenewalScheduler};
pub use sntp::{
    MAX_BACKWARD_STEP_SECS, MAX_FORWARD_STEP_SECS, MAX_SANE_UNIX_SECS, MIN_SANE_UNIX_SECS,
    NTP_UNIX_EPOCH_DELTA, SNTP_PACKET_LEN, SNTP_PORT, SntpError, SntpTimestamp, build_request,
    parse_http_date, parse_response, sync_clock_from_http_date, sync_clock_from_sntp,
    sync_clock_from_sntp_after_tls_time_err, sync_clock_from_trusted_http_date,
    validate_clock_resync, validate_clock_update,
};

/// Compact single-slot `AcmeChallengeStore` for `HTTP-01` and `TLS-ALPN-01`.
#[derive(Debug, Default, Clone)]
pub struct SingleChallengeStore {
    http01_token: Vec<u8>,
    http01_key_auth: Vec<u8>,
    alpn01_cert_der: Vec<u8>,
}

impl SingleChallengeStore {
    pub const fn new() -> Self {
        Self {
            http01_token: Vec::new(),
            http01_key_auth: Vec::new(),
            alpn01_cert_der: Vec::new(),
        }
    }
}

impl AcmeChallengeStore for SingleChallengeStore {
    fn set_http01(&mut self, token: &[u8], key_auth: &[u8]) {
        self.http01_token.clear();
        self.http01_token.extend_from_slice(token);
        self.http01_key_auth.clear();
        self.http01_key_auth.extend_from_slice(key_auth);
    }

    fn clear_http01(&mut self) {
        self.http01_token.clear();
        self.http01_key_auth.clear();
    }

    fn get_http01(&self, token: &[u8]) -> Option<&[u8]> {
        if !self.http01_token.is_empty() && self.http01_token.as_slice() == token {
            Some(self.http01_key_auth.as_slice())
        } else {
            None
        }
    }

    fn set_alpn01_cert_der(&mut self, cert_der: &[u8]) {
        self.alpn01_cert_der.clear();
        self.alpn01_cert_der.extend_from_slice(cert_der);
    }

    fn clear_alpn01_cert(&mut self) {
        self.alpn01_cert_der.clear();
    }

    fn get_alpn01_cert_der(&self) -> Option<&[u8]> {
        if self.alpn01_cert_der.is_empty() {
            None
        } else {
            Some(self.alpn01_cert_der.as_slice())
        }
    }
}
