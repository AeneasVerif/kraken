# XAUD-02 — Cross-Boundary Crypto & Trust-Chain Audit: ACME / PKI / Trust-Chain / NV Persistence

- **Auditor**: XAUD-02 (Cross-Boundary Crypto & Trust-Chain Auditor)
- **Date**: 2026-12-26
- **Scope (Strictly Read-Only)**:
  - `crates/bao1x-acme-net/src/{lib,sni_guard,tls_provider,tls_client,http}.rs`, `Cargo.toml`, `certs/isrg_root_x2.der`
  - `crates/acme-min/src/{client,jws,csr,der,alpn01,sntp,nv_ab,renew,json,base64url,lib}.rs`
  - `crates/bao1x-rram-vault/src/{rram,keyvault,nv_store,counter_ring,signer}.rs`, `Cargo.toml`
  - `bins/bao1x-httpd/src/{nv,key_persist,cert,main}.rs`, `Cargo.toml`
  - Cross-boundary wiring in `crates/bao-server/src/{acme_sntp,cert,lib}.rs`
- **Trusted References**: Google BoringSSL (`ssl/ssl_credential.cc`, `ssl/ssl_cert.cc`, `crypto/fipsmodule/ec/{ec,oct,simple}.cc.inc`, `crypto/mem.cc`, `pki/{parse_certificate,parse_values}.cc`), RFC 8555 (ACME v2), RFC 8737 (TLS-ALPN-01), RFC 5280 (X.509), RFC 4330 (SNTP v4), Baochip-1x Silicon Errata (`BLEP-002`/`004`/`005`/`006`).

---

## Executive Summary

| Severity | Count | Findings |
| :--- | :---: | :--- |
| **CRITICAL** | **0** | — |
| **HIGH** | **5** | `XAUD-02-01` .. `XAUD-02-05` |
| **MEDIUM** | **5** | `XAUD-02-06` .. `XAUD-02-10` |
| **LOW** | **2** | `XAUD-02-11` .. `XAUD-02-12` |

### Verified Hardened Controls (No Issues Found)
- **Pinned Root CA (`isrg_root_x2.der`)**: Verified exact 543-byte DER matches genuine `ISRG Root X2` (P-384, valid `2020-09-04..2040-09-17`, SHA-256 fingerprint `69:72:9B:8E:15:A8:6E:FC:17:7A:57:AF:B7:17:1D:FC:64:AD:D2:8C:2F:CA:8C:F1:50:7E:34:45:3C:CB:14:70`).
- **Outbound TLS 1.3 Policy (`tls_client.rs`)**: Restricts protocol to TLS 1.3 only, disables session resumption and cert compression, disables secret extraction, and caps chain depth (`<= 5` certs) and cert DER size (`<= 8 KiB`) via `BoundedChainServerVerifier`.
- **Fail-Closed `DomainPolicy` & `F-09` Rate Limits (`sni_guard.rs`)**: `DomainPolicy::default()` is `AllowList(Vec::new())`, rejecting every domain until explicitly configured; `is_public_unicast_ipv4` blocks RFC 1918, loopback, CGNAT, link-local, multicast, TEST-NET-1/2/3, and reserved blocks; exponential failure backoff and 24-hour daily cap use saturating arithmetic.
- **Baochip-1x Anti-Brick RRAM Commit (`rram.rs`)**: Compile-time + runtime guards reject `boot0`/`boot1` (`< 0x6006_0000`), OWCs/ACLs/Data Slots/deprecated Key Slots (`0x603F_0000`, `BLEP-004`)/IFR (`>= 0x603D_A000`), and RRC MMIO (`0x4000_0000..0x4001_0000`). `commit_word32_icache` never reads `RRC_CR`, runs 2-pass I-cache-prewarmed with `mstatus.MIE = 0`, flushes I+D caches (`fence.i` + `.word 0x500F`), and scrubs stack staging buffers.
- **Dual-Slot A/B Torn-Write & Namespace Isolation (`nv_ab.rs`, `nv.rs`)**: `DualSlotNvStore::store` clears stale `COMMIT_MAGIC` before writing headers on byte-writable RRAM, writes `COMMIT_MAGIC` strictly last, re-verifies CRC on the caller's output buffer against TOCTOU, and `NoOpCountersNvStore` cleanly isolates `PRD1`/`STG1`/`DMO1` and keeps `AppCounters` out of RRAM.

---

## Detailed Findings

### `XAUD-02-01` [HIGH] — Issued ACME Certificate SPKI Is Never Verified Against `leaf_signer`, and Boot Reload Uses a Bypassable Substring Scan
- **Locations**:
  - `crates/acme-min/src/client.rs:761-775` (`PostStep::DownloadCert`)
  - `crates/bao-server/src/acme_sntp.rs:193-201` (`AcmeAction::Done`)
  - `bins/bao1x-httpd/src/cert.rs:116-120` (`cert_contains_pubkey`)
  - `bins/bao1x-httpd/src/main.rs:757-765` (`install_boot_cert`)
  - Unused helper: `crates/acme-min/src/der.rs:404-450` (`parse_x509_spki_p256` has **zero callers** across the workspace)
- **BoringSSL / RFC Reference**:
  - BoringSSL `ssl/ssl_credential.cc:280-316` (`SSLCredential::SetLeafCert`) and `ssl/ssl_cert.cc:318-347` (`ssl_cert_parse_pubkey`, `ssl_compare_public_and_private_key`).
  - RFC 8555 §7.4.2 (Certificate Download).
- **Exploit / Failure Scenario**:
  1. When `PostStep::DownloadCert` receives a PEM chain, `client.rs:765-774` only calls `parse_pem_cert_chain` and `parse_x509_validity(&chain_der[0])`. It never extracts the leaf `SubjectPublicKeyInfo` (`parse_x509_spki_p256`) or checks that it matches `leaf_signer.public_key_sec1()`, never validates that intermediate certs `chain_der[1..]` are well-formed DER, and accepts up to `MAX_PEM_CERTS = 16` certs even though `CertStore::set_chain` (`crates/bao-server/src/cert.rs:38-40`) silently truncates chains `> 4` certs.
  2. `AcmeDriver::poll` (`crates/bao-server/src/acme_sntp.rs:194-200`) immediately hot-reloads the unverified chain into `CertStore` and overwrites RRAM `SlotId::CertBundle`. If a CA returns a mismatched key, reordered chain (intermediate first), or >4-cert chain, the device replaces its working certificate in RAM and RRAM with an unusable chain—breaking every incoming TLS 1.3 handshake (`CertificateVerify` signature mismatch) until renewal or reboot.
  3. On reboot, `install_boot_cert` (`bins/bao1x-httpd/src/main.rs:764`) validates the persisted cert using `cert_contains_pubkey` (`bins/bao1x-httpd/src/cert.rs:116-120`), which performs a naive raw byte scan (`cert_der.windows(65).any(|w| w == pubkey_sec1)`). Any certificate whose SPKI is a different key (or non-P-256 key) but contains those 65 bytes anywhere in an extension/subject field passes this check.
- **Minimal Exact Fix**:
  1. In `crates/acme-min/src/client.rs:765-774`, extract and verify the leaf SPKI and chain bounds before transitioning to `State::Done`:
     ```rust
     let chain_der = parse_pem_cert_chain(resp.body)?;
     if chain_der.len() > 4 {
         return Err(AcmeError::Der(DerError::InvalidPem));
     }
     let leaf_spki = parse_x509_spki_p256(&chain_der[0])?;
     if leaf_spki != leaf_signer.public_key_sec1() {
         return Err(AcmeError::Der(DerError::InvalidPublicKey));
     }
     for inter in &chain_der[1..] {
         let _ = parse_x509_validity(inter)?;
     }
     let (not_before_unix, not_after_unix) = parse_x509_validity(&chain_der[0])?;
     ```
  2. In `bins/bao1x-httpd/src/cert.rs:116-120`, replace the raw substring scan with exact ASN.1 SPKI verification:
     ```rust
     pub fn cert_contains_pubkey(cert_der: &[u8], pubkey_sec1: &[u8; 65]) -> bool {
         acme_min::der::parse_x509_spki_p256(cert_der)
             .is_ok_and(|spki| spki == *pubkey_sec1)
     }
     ```

---

### `XAUD-02-02` [HIGH] — Standalone SNTP Bypasses Clock Sanity/Rollback Bounds, and Unauthenticated SNTP Forward-Jump Causes Permanent Clock Lockout
- **Locations**:
  - `crates/bao1x-acme-net/src/lib.rs:713-717, 995-1002` (`SntpEvent::Synced` bypasses `validate_clock_update`)
  - `crates/acme-min/src/sntp.rs:142-153` (`validate_clock_update`: no forward-step limit + irreversible 300 s backward lock)
  - `crates/bao-server/src/acme_sntp.rs:307-311` (`SntpDriver::poll_request` falls back to predictable `now_ms.to_be_bytes()`)
- **BoringSSL / RFC Reference**:
  - RFC 4330 §5 (SNTP Security Considerations); BoringSSL `pki/verify_certificate_chain.cc` (certificate validity checked strictly against wall clock).
- **Exploit / Failure Scenario**:
  1. **Sanity & Anti-Rollback Bypass**: When `AcmeNetRunner::start_sntp_standalone` is used, `step_sntp` (`lib.rs:995`) calls `parse_response(&pkt, Some(check_cookie))` rather than `sync_clock_from_sntp`, and `drive_server` (`lib.rs:714`) directly runs `clock.set_unix_time_secs(ts.unix_secs)`—completely bypassing `MIN_SANE_UNIX_SECS`, `MAX_SANE_UNIX_SECS`, and `MAX_BACKWARD_STEP_SECS`. A spoofed Era-0 packet (`1970`) disables certificate renewal indefinitely (`now < renewal_threshold_unix`), while an Era-1 packet (`2104`) breaks all TLS verification.
  2. **Permanent Forward-Jump Lockout (DoS)**: Even when `sync_clock_from_sntp` is used, UDP/123 SNTP is unauthenticated. An on-path attacker observing the cleartext 8-byte `tx_cookie` can inject a single reply with `unix_secs = 2041-01-01` (or `MAX_SANE_UNIX_SECS = 2100-01-01`). Because `validate_clock_update` (`sntp.rs:142-153`) enforces **no maximum forward step** while permanently rejecting any later backward step `> 300 s`, the device becomes **permanently wedged** until physical reboot:
     - All subsequent genuine SNTP replies (`2026`) and HTTPS `Date:` headers are rejected as rollback (`TimestampBeforeUnixEpoch`).
     - All outbound ACME TLS 1.3 handshakes fail with `CertificateRejected` (`ISRG Root X2` expires `2040-09-17`, and Let's Encrypt leaf certs expire in ~90 days).
     - `RenewalScheduler::should_renew` sees `now >= renewal_threshold_unix` and enters a permanent renewal failure loop; `TLS-ALPN-01` certs are generated with `2041`/`2100` validity windows.
  3. **Predictable Cookie Fallback**: In `SntpDriver::poll_request` (`crates/bao-server/src/acme_sntp.rs:308-310`), if `sym.fill_random` fails, it falls back to `now_ms.to_be_bytes()`—which is guessable off-path (and `[0; 8]` if `now_ms == 0`, causing `parse_response` to reject every reply).
- **Minimal Exact Fix**:
  1. In `crates/bao1x-acme-net/src/lib.rs:713-717` and `995-1002`, validate `SntpEvent::Synced` via `sync_clock_from_sntp` (or enforce `MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS` and step limits inside `step_sntp` and `drive_server`).
  2. In `crates/acme-min/src/sntp.rs:142-153`, enforce a maximum forward step once synced (e.g. `MAX_FORWARD_STEP_SECS = 86_400` for unauthenticated SNTP) and distinguish unauthenticated SNTP time from TLS-authenticated HTTPS `Date:` (allowing a `Date:` from the pinned `ISRG Root X2` HTTPS origin to supersede an unauthenticated SNTP jump).
  3. In `crates/bao-server/src/acme_sntp.rs:308-310`, fail closed: `if sym.fill_random(&mut cookie).is_err() || cookie == [0u8; 8] { return None; }`.

---

### `XAUD-02-03` [HIGH] — Hardcoded `DEFAULT_FALLBACK_UNIX_SECS` (`2026-12-26`) Enables Expired-Cert MITM and Post-2027 Renewal Deadlock
- **Locations**:
  - `crates/bao1x-acme-net/src/lib.rs:69, 749-753, 907-912`
  - `crates/acme-min/src/alpn01.rs:35-44` & `crates/acme-min/src/client.rs:713`
- **BoringSSL / RFC Reference**:
  - BoringSSL `pki/verify_certificate_chain.cc` (`VerifyTime`); RFC 5280 §6.1.3(a)(2); RFC 8737 §3.
- **Exploit / Failure Scenario**:
  When `clock.unix_time_secs()` is `None` (e.g., UDP/123 SNTP blocked by firewall/attacker, or first ACME request before SNTP completes), `begin_http_tcp` (`lib.rs:908-909`) validates the ACME server's TLS certificate using the hardcoded constant `DEFAULT_FALLBACK_UNIX_SECS = 1_798_270_000` (`2026-12-26`):
  1. **Security (Expired-Certificate Acceptance)**: In 2027+, a network attacker who blocks UDP/123 pins the client's verifier clock to `2026-12-26`, allowing the attacker to present an **expired/compromised 2026 server certificate** that `rustls-webpki` accepts as valid.
  2. **Liveness Deadlock**: Once real time passes ~March 2027 (when Let's Encrypt rotates to server certs with `notBefore > 2026-12-26`), any device behind a UDP/123-blocking firewall rejects Let's Encrypt's live TLS certificate with `NotValidYet` **during the TLS handshake**. The HTTP `Date:` fallback at `lib.rs:749-753` is never reached because no HTTP response can ever be received over a failed TLS handshake.
  3. Similarly, `client.rs:713` passes `0` to `build_alpn01_cert_tbs`, falling back to a hardcoded 4-year window `2026-01-01..2030-01-01` (`alpn01.rs:43`), which expires permanently in 2030.
- **Minimal Exact Fix**:
  - Never validate ACME TLS handshakes against an outdated static fallback timestamp when wall time is unknown. At minimum, advance the floor using `max(fallback_unix_secs, persisted_cert.not_before_unix)`, and wait for SNTP sync before starting outbound ACME HTTPS (rather than silently falling back to a stale 2026 date on the first tick before SNTP finishes). If an unsynced bootstrap mode is explicitly needed when UDP/123 is blocked, use a dedicated NTS/Roughtime check or bootstrap against the pinned `ISRG Root X2` leaf's `notBefore` (strictly `>= max(build_epoch, persisted_not_before)`) followed by immediate re-verification against the TLS-authenticated HTTP `Date:` header.

---

### `XAUD-02-04` [HIGH] — Unvalidated ACME Challenge `token` and Unbound `identifier.value` Signed by Production TLS Leaf Key
- **Locations**:
  - `crates/acme-min/src/client.rs:643-647, 677-715` (`PostStep::NewOrder`, `PostStep::FetchAuthz`)
  - Unused validator: `crates/acme-min/src/jws.rs:9-19` (`validate_acme_token` has **zero callers** in `client.rs`)
- **RFC Reference**:
  - RFC 8555 §8.1, §8.3 (base64url token syntax, `>= 128` bits); RFC 8737 §3 (`TLS-ALPN-01` certificate MUST contain the exact validated `dNSName`).
- **Exploit / Failure Scenario**:
  1. `validate_acme_token(&token)` (`jws.rs:9`) is implemented and re-exported but never called in `client.rs:684`. Arbitrary attacker/CA-controlled bytes (including `/`, `..`, `\r\n`, whitespace, or up to 32 KiB) are accepted as `token` and stored directly in `SingleChallengeStore` via `set_http01`.
  2. In `ChallengeKind::TlsAlpn01` (`client.rs:706-714`), `domain` is taken directly from the JSON response's `identifier.value` without verifying `identifier.type == "dns"` or confirming that `domain` is present in `self.config.domains`. The client then signs a self-signed X.509 certificate for that untrusted `domain` using its **production TLS leaf key (`leaf_signer`)**, exposing `leaf_signer` as a certificate-signing oracle for arbitrary domains (and `authorizations` is unbounded, allowing a single 32 KiB response to trigger hundreds of signed JWS POSTs).
- **Minimal Exact Fix**:
  In `crates/acme-min/src/client.rs`:
  1. Cap `authorizations.len()` in `NewOrder` (e.g. `<= 16`).
  2. Immediately validate `validate_acme_token(&token)?;` in `FetchAuthz`.
  3. For `TlsAlpn01`, require `identifier.type == "dns"` and require `self.config.domains.iter().any(|d| d.eq_ignore_ascii_case(&domain))`, returning `Err(AcmeError::BadAuthz)` otherwise.

---

### `XAUD-02-05` [HIGH] — Outbound TLS 1.3 Ephemeral X25519 Private Key & Shared Secret Are Never Zeroized (`x25519-dalek` Missing `zeroize` Feature)
- **Locations**:
  - `crates/bao1x-acme-net/Cargo.toml:31`
  - `crates/bao1x-acme-net/src/tls_provider.rs:180-190, 222-239, 321-355`
- **BoringSSL Reference**:
  - BoringSSL `crypto/mem.cc:307-317` (`OPENSSL_cleanse`); `ssl/ssl_key_share.cc` (cleanses ECDHE private scalar and shared secret immediately after key schedule extraction).
- **Exploit / Failure Scenario**:
  `crates/bao1x-acme-net/Cargo.toml:31` declares:
  ```toml
  x25519-dalek = { version = "2", default-features = false, features = ["static_secrets"] }
  ```
  In `x25519-dalek` v2, `ZeroizeOnDrop` for `StaticSecret` and `SharedSecret` is gated behind the `zeroize` Cargo feature (confirmed absent in `crates/bao1x-acme-net/Cargo.lock`, where `x25519-dalek` depends only on `curve25519-dalek` and `rand_core`). As a result:
  1. `X25519ActiveKx.secret` (`StaticSecret`) and `shared` (`x25519_dalek::SharedSecret`) in `tls_provider.rs:322, 348` are **never zeroized on drop**—leaving outbound ACME TLS 1.3 ephemeral ECDHE secrets in SRAM/heap and weakening forward secrecy.
  2. In `HmacSha256Key::sign_concat` (`tls_provider.rs:181-190`), `out: [u8; 32]` (containing TLS 1.3 HKDF-Extract/Expand secrets!) and the `RustCryptoHmac<Sha256>` inner key state are never zeroized before return.
  3. In `Aes128GcmCrypter::drop` (`tls_provider.rs:235-239`), `self.key` is zeroized but `self.iv` (secret-derived traffic IV) is not.
- **Minimal Exact Fix**:
  1. Enable `"zeroize"` in `crates/bao1x-acme-net/Cargo.toml:31`:
     ```toml
     x25519-dalek = { version = "2", default-features = false, features = ["static_secrets", "zeroize"] }
     ```
  2. In `tls_provider.rs:188-190`, copy `out` into `HmacTag::new(&out)` and immediately call `out.zeroize()`.
  3. Store raw `iv: [u8; 12]` in `Aes128GcmCrypter` (constructing `Iv::new(self.iv)` as needed) and call `self.iv.zeroize()` in `Drop`.

---

### `XAUD-02-06` [MEDIUM] — Private Key Stack Copies, Non-Constant-Time `BKV1` Hash Comparison, and Missing Barrier in `wipe_bytes`
- **Locations**:
  - `bins/bao1x-httpd/src/key_persist.rs:32-36, 39-48, 53-112`
  - `bins/bao1x-httpd/src/main.rs:614-644, 659-684`
  - `crates/bao1x-rram-vault/src/rram.rs:572-583`
- **BoringSSL Reference**:
  - BoringSSL `crypto/mem.cc:307-317` (`OPENSSL_cleanse` includes `__asm__ __volatile__("" : : "r"(ptr) : "memory")`), `crypto/mem.cc:333-343` (`CRYPTO_memcmp`).
- **Exploit / Failure Scenario**:
  1. `key_persist.rs:64-88` bypasses `KeyVaultMMode::verify_record` (which uses `subtle::ConstantTimeEq`) by reading `BKV1` bytes directly through `kv.region().read_bytes(...)` and comparing `expected_sum != raw[OFF_SUM..OFF_SUM + 32]` with short-circuiting `!=`, while also skipping verification that `raw[OFF_PUB..OFF_PUB + 64]` matches `d * G`.
  2. `generate_random_p256_secret` (`key_persist.rs:39-48`) and `load_or_provision_key_slot` (`key_persist.rs:53-112`) return `[u8; 32]` by value, leaving unwiped copies of the TLS leaf and ACME account private scalars in callee stack frames and in the `key_res` temporary in `main.rs:614, 659`. Additionally, on `from_secret_bytes(&sk)` failure at `main.rs:679`, `teardown_and_reboot` runs before `wipe_bytes(&mut sk)`.
  3. `wipe_bytes` (`key_persist.rs:32-36`) lacks `core::sync::atomic::compiler_fence(Ordering::SeqCst)` after the volatile writes.
  4. In `RramRegion::write_word32` (`rram.rs:574-576`), an early `?` return on `read_raw` failure during retry skips `verify_buf.zeroize()`, potentially leaving a prior retry's key word on the stack.
- **Minimal Exact Fix**:
  - Return `zeroize::Zeroizing<[u8; 32]>` (or write into an out-parameter `&mut [u8; 32]`) across `generate_random_p256_secret` and `load_or_provision_key_slot`; replace `wipe_bytes` with `zeroize::Zeroize` (or add `compiler_fence(Ordering::SeqCst)`).
  - Use constant-time equality (`subtle::ConstantTimeEq`) for `BKV1` checksum comparison in `key_persist.rs:76` and verify the stored public key matches `SwP256Signer::from_secret_bytes(&sk)`'s derived public key.
  - In `rram.rs:574-582`, zeroize `verify_buf` on every exit path before propagating `?`.

---

### `XAUD-02-07` [MEDIUM] — Missing Origin Pinning Inside `acme-min`, Unbounded `Retry-After` Stall, and Ignored `trigger_acme_renewal()` Return Value
- **Locations**:
  - `crates/acme-min/src/client.rs:544-561, 631-653, 827-831, 927-933`
  - `crates/bao1x-acme-net/src/http.rs:322-325`
  - `crates/bao1x-acme-net/src/lib.rs:726-740, 774-788`
- **RFC Reference**: RFC 8555 §6.1, §7.1, §7.5.1 (`Retry-After`).
- **Exploit / Failure Scenario**:
  1. `AcmeClient` performs zero scheme/origin validation on CA-returned URLs (`newNonce`, `newAccount`, `newOrder`, `Location`, `finalize`, `authorizations[*]`, `challenges[*].url`, `certificate`), delegating SSRF and `http://`-downgrade defense entirely to `AcmeNetRunner`. Any caller using `AcmeClient` directly (or calling `AcmeNetRunner::start_http_request` without `pin_https_directory_url`) lacks origin pinning.
  2. `retry_wake_ms` (`client.rs:927-933`) accepts an unbounded `u64` `Retry-After` header (`http.rs:323`). A huge `Retry-After` (e.g. `315360000`) stalls `AcmeClient` in `State::WaitUntil` for years, keeping `SingleChallengeStore` permanently armed and blocking all future certificate renewals.
  3. In `AcmeNetRunner::drive_server` (`lib.rs:726-740`), `let _ = server.trigger_acme_renewal();` discards a `false` return (when an ACME client is already active). `guard.acme_in_flight` stays set to the new `host`, so when the *prior* ACME run completes (`lib.rs:790-793`), `guard.complete_in_flight_acme()` locks `OnDemandSniGuard` to the wrong domain.
- **Minimal Exact Fix**:
  1. When `config.directory_url` begins with `"https://"`, extract its `(lowercase_host, port)` inside `AcmeClient::new` and enforce origin equality on every CA-supplied URL before issuing requests (and on `account_url`).
  2. Clamp `retry_after_secs` in `retry_wake_ms` to `const MAX_RETRY_AFTER_SECS: u64 = 60;` (`s.min(MAX_RETRY_AFTER_SECS)`).
  3. In `crates/bao1x-acme-net/src/lib.rs:735`:
     ```rust
     if server.trigger_acme_renewal() {
         step.on_demand_started_host = Some(host);
         step.made_progress = true;
     } else if let Some(guard) = &mut self.sni_guard {
         guard.clear_in_flight_acme();
     }
     ```

---

### `XAUD-02-08` [MEDIUM] — `validate_p256_pubkey_sec1` Omits Curve-Equation Check and `parse_x509_validity` Omits Outer Certificate Structure Validation
- **Locations**:
  - `crates/acme-min/src/der.rs:40-53` (`validate_p256_pubkey_sec1`)
  - `crates/acme-min/src/der.rs:366-400, 459-488` (`parse_x509_validity`, `parse_asn1_time`)
- **BoringSSL / RFC Reference**:
  - BoringSSL `crypto/fipsmodule/ec/oct.cc.inc:81` -> `ec_point_set_affine_coordinates` (`ec.cc.inc:568`) -> `ec_GFp_simple_is_on_curve` (`simple.cc.inc:114`).
  - BoringSSL `ssl/ssl_cert.cc:259-283`, `pki/parse_values.cc:305-306`; RFC 5280 §4.1.1 & §4.1.2.5.
- **Exploit / Failure Scenario**:
  1. `validate_p256_pubkey_sec1` checks only `pubkey[0] == 0x04`, non-zero `(X, Y)`, and `X < p, Y < p`—never verifying `Y^2 ≡ X^3 - 3X + b (mod p)`. Invalid off-curve points (e.g., `X = 1, Y = 1`) pass `validate_p256_pubkey_sec1`, `parse_x509_spki_p256`, `canonical_jwk_p256`, `build_csr_tbs`, and `build_alpn01_cert_tbs`.
  2. `parse_x509_validity` (`der.rs:366-400`) stops after `validity_seq` inside `tbs_seq` and never verifies that the outer `Certificate` `SEQUENCE` actually contains `signatureAlgorithm` (`0x30`) and `signatureValue` (`0x03`) with no trailing bytes (unlike `parse_x509_spki_p256` at `der.rs:411-416`). Additionally, `parse_asn1_time` accepts `GeneralizedTime` (`0x18`) for years `1970..=2049`, diverging from RFC 5280 §4.1.2.5.1.
- **Minimal Exact Fix**:
  - Add a modular curve-equation check (`y^2 ≡ x^3 - 3x + b (mod p)`) to `validate_p256_pubkey_sec1`.
  - In `parse_x509_validity`, validate `_sig_alg = cert_r.expect_tlv(0x30)?; _sig_val = cert_r.expect_tlv(0x03)?; if !cert_r.data.is_empty() { return Err(DerError::InvalidLength); }`, and enforce `year >= 2050` for `0x18` (`GeneralizedTime`) when strict RFC 5280 mode is desired.

---

### `XAUD-02-09` [MEDIUM] — `SharedNetDemux::classify_split_frame` Ignores IPv4 Fragmentation and Routes Truncated IPv4 Frames to `ServerOnly`
- **Locations**:
  - `crates/bao1x-acme-net/src/lib.rs:1413-1466` (`classify_split_frame`)
- **Reference**: RFC 791 §3.1 (IPv4 Flags / Fragment Offset); RFC 1858.
- **Exploit / Failure Scenario**:
  `classify_split_frame` extracts UDP/TCP ports at `l4_off = 14 + ihl` without inspecting the IPv4 `Flags/Fragment Offset` field (`frame[20..22]`). A non-first IPv4 fragment (`frag_offset != 0`) has payload bytes at `l4_off` rather than a UDP/TCP header: a fragmented UDP packet from a spoofed `dns_servers` IP whose payload starts with `0x00 0x35` (port 53) bypasses `OutboundUdpFilter` and enters `outbound_rx`, while fragmented TCP packets can be misrouted between `ServerOnly` and `OutboundOnly`. Furthermore, truncated IPv4 packets (`frame.len() < l4_off + 4`) return `SplitRoute::ServerOnly` instead of `SplitRoute::Drop`, allowing malformed packets to consume `server_rx` queue slots.
- **Minimal Exact Fix**:
  In `crates/bao1x-acme-net/src/lib.rs:1430-1439`:
  ```rust
  let frag_field = u16::from_be_bytes([frame[20], frame[21]]);
  if (frag_field & 0x3fff) != 0 {
      return SplitRoute::Drop;
  }
  let proto = frame[14 + 9];
  let l4_off = 14 + ihl;
  if frame.len() < l4_off + 4 {
      return SplitRoute::Drop;
  }
  ```

---

### `XAUD-02-10` [MEDIUM] — Compiler-Optimizable `ct_eq_32` and Duplicate-Extension SNI Differential in `OnDemandSniGuard`
- **Locations**:
  - `crates/bao1x-acme-net/src/sni_guard.rs:724-731` (`ct_eq_32`)
  - `crates/bao1x-acme-net/src/sni_guard.rs:681-713` (`parse_client_hello_meta`)
- **BoringSSL / RFC Reference**:
  - BoringSSL `crypto/mem.cc:333-343` (`CRYPTO_memcmp`); RFC 8446 §4.2 (duplicate extensions MUST be rejected).
- **Exploit / Failure Scenario**:
  1. `ct_eq_32` is `#[inline]` with no `core::hint::black_box` or `subtle::ConstantTimeEq` (unlike `acme-min/src/sntp.rs:20-30`). Under `opt-level = "z"` + `lto = true` (`bao1x-acme-net/Cargo.toml:41-42`), LLVM can optimize the loop into a short-circuiting comparison when verifying the 256-bit `ClientHello` self-check nonce.
  2. `parse_client_hello_meta` does not reject duplicate `server_name` (`0x0000`) or `ALPN` (`0x0010`) extensions and does not enforce exact length boundaries (`2 + list_len == edata.len()`, `3 + nlen == list.len()`, `epos == exts.len()`). A crafted `ClientHello` with two SNI extensions causes `parse_client_hello_meta` to overwrite `sni` with the **second** extension while a downstream TLS parser may consume the **first** (or reject), creating a parser differential.
- **Minimal Exact Fix**:
  - Mark `ct_eq_32` `#[inline(never)]` with `core::hint::black_box` (or use `subtle::ConstantTimeEq`).
  - Track `saw_sni` / `saw_alpn` booleans in `parse_client_hello_meta`, returning `None` on duplicate extensions or non-exact inner/outer extension lengths.

---

### `XAUD-02-11` [LOW] — Stale `SlotId::AcmeAccount` URL After `KeyVaultSlot::AcmeAccount` Recovery, and `NoOpCountersNvStore` Buffer Cap Mismatch
- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:663` (`init_acme_account_signer` always passes `allow_corrupt_recovery = true`)
  - `bins/bao1x-httpd/src/nv.rs:76-80` (`min_slot_cap = 1024` vs `BAO_ACME_LAYOUT_16K.acme_account.half_size = 2048` in `crates/bao1x-rram-vault/src/nv_store.rs:54`)
  - `crates/acme-min/src/nv_ab.rs:196-221` (`DualSlotNvStore::new` does not check `offset`/`half_size` alignment)
- **Exploit / Failure Scenario**:
  1. If `KeyVaultSlot::AcmeAccount` becomes `Corrupt`, `init_acme_account_signer` destroys and generates a brand-new P-256 account keypair, while `SlotId::AcmeAccount` in RRAM still contains the old `account_url` (`kid`). Every subsequent ACME POST signed with the new key under the old `kid` fails with HTTP `400`/`403` JWS verification failure indefinitely because `AcmeClient` never clears a stale `account_url` to re-run `NewAccount`.
  2. `NoOpCountersNvStore::load` allocates `min_slot_cap = 1024` for `SlotId::AcmeAccount`, whereas `BAO_ACME_LAYOUT_16K` allocates `2048` bytes per half; probing with a small buffer when a `> 1024 B` record from another namespace is stored returns `Err(BufferTooSmall)` rather than ignoring the foreign tag (`Ok(None)`).
  3. `DualSlotNvStore::new` does not assert that `offset` and `half_size` are multiples of the 32-byte RRAM write unit (`BAO_ACME_LAYOUT_16K` is 4 KiB aligned, so safe today, but custom layouts could RMW across halves).
- **Minimal Exact Fix**:
  - In `bins/bao1x-httpd/src/main.rs:1315-1333`, if `init_acme_account_signer` returns `RecoveredToRram` (or `ProvisionedToRram`), ignore/overwrite any stale `SlotId::AcmeAccount` URL so `AcmeClient` registers the new account key via `NewAccount`.
  - Update `SlotId::AcmeAccount => 2048` in `bins/bao1x-httpd/src/nv.rs:78`.

---

### `XAUD-02-12` [LOW] — Opt-In `AllowAnyPublicFqdn` First-Boot Lock-Hijack Warning, Unchecked `u16` Length Casts, and Unvalidated `ecall` Pubkey
- **Locations**:
  - `crates/bao1x-acme-net/src/sni_guard.rs:48, 118-123` (`DomainPolicy::AllowAnyPublicFqdn`)
  - `crates/acme-min/src/nv_ab.rs:479, 541` (`StoredCertBundle::encode_parts`, `StoredAcmeAccount::encode`)
  - `crates/bao1x-rram-vault/src/keyvault.rs:319-334` (`Sv32KeyVaultClient::connect`)
- **Exploit / Failure Scenario**:
  1. When an operator opts into `DomainPolicy::AllowAnyPublicFqdn`, any remote attacker who points a public domain's DNS `A` record to the device's public IP before first-boot provisioning and sends a single TLS `ClientHello` will pass the port-443 hairpin self-check and **permanently hijack `locked_domain`** (persisted across reboots via RRAM).
  2. `StoredCertBundle::encode_parts` (`chain_der.len() as u16`) and `StoredAcmeAccount::encode` (`account_url.len() as u16`) truncate lengths `> 65535` instead of returning an error.
  3. `Sv32KeyVaultClient::connect` constructs `pub_sec1` from the M-mode `ecall` response without verifying it via `validate_p256_pubkey_sec1`.
- **Minimal Exact Fix**:
  - Document the first-boot domain-squatting risk prominently on `DomainPolicy::AllowAnyPublicFqdn` and recommend `DomainPolicy::AllowList` for all production deployments.
  - Validate `pub_sec1` in `Sv32KeyVaultClient::connect()`, and guard `u16::try_from` in `StoredCertBundle`/`StoredAcmeAccount` encoders.
