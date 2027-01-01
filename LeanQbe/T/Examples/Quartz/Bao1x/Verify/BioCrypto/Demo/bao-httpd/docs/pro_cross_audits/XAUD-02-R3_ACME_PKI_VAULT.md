# XAUD-02-R3 — Wave-3 Final Convergence Audit: ACME / PKI / SNTP / Trust-Chain / Vault

- **Auditor**: XAUD-02-R3 (Cross-Boundary Crypto & Trust-Chain Final Convergence Auditor)
- **Date**: 2026-12-26
- **Baseline**: [XAUD-02-R2_ACME_PKI_VAULT.md](./XAUD-02-R2_ACME_PKI_VAULT.md) (Wave-2: 0 CRITICAL / 2 HIGH / 3 MEDIUM / 1 LOW)
- **Scope (Strictly Read-Only)**:
  - `crates/acme-min/src/{sntp,client,der,alpn01,nv_ab,renew,jws,csr,json,base64url}.rs`
  - `crates/bao1x-acme-net/src/{lib,tls_client,tls_provider,sni_guard,http}.rs`, `tests/e2e_mock_ca_and_guard.rs`
  - `crates/bao-server/src/{acme_sntp,cert,lib}.rs`
  - `crates/bao1x-boot-rt/src/timer.rs`, `crates/bao-sim-host/src/lib.rs`, `crates/tls-slim/src/handshake.rs` (cross-boundary `Clock` / ticket / validity wiring)
  - `crates/bao1x-rram-vault/src/{rram,keyvault,nv_store,signer}.rs`
  - `bins/bao1x-httpd/{Cargo.toml,src/{main,nv,key_persist,cert}.rs}`
- **Trusted References**: Google BoringSSL (`pki/verify_certificate_chain.cc:166-175, 1730`, `ssl/ssl_session.cc:480-493`, `crypto/mem.cc:307-317`), RFC 8555 (ACME v2), RFC 8737 (TLS-ALPN-01), RFC 5280 (X.509), RFC 4330 (SNTP v4), Baochip-1x Silicon Errata (`BLEP-002`/`004`/`005`/`006`).

---

## Convergence Verdict: **NOT CONVERGED**

| Severity | Wave-1 | Wave-2 | Wave-3 Remaining | Finding IDs |
| :--- | :---: | :---: | :---: | :--- |
| **CRITICAL** | 0 | 0 | **0** | — |
| **HIGH** | 5 | 2 | **1** | `XAUD-02-R3-01` |
| **MEDIUM** | 5 | 3 | **2** | `XAUD-02-R3-02`, `XAUD-02-R3-03` *(new regression)* |
| **LOW** | 2 | 1 | **1** | `XAUD-02-R3-04` |

ACME / PKI / SNTP / Vault has **not yet reached CONVERGED (0 CRITICAL / 0 HIGH / 0 significant MEDIUM)**. Three of the six Wave-2 items (`XAUD-02-R2-01` core mechanism, `XAUD-02-R2-04`, `XAUD-02-R2-05`) are closed, and the `min_slot_cap = 2048` half of `XAUD-02-R2-06` is fixed, leaving **1 HIGH**, **2 MEDIUM**, and **1 LOW** issue (all fixable in ~25 lines across 4 files):

1. **`XAUD-02-R3-01` [HIGH]**: `AcmeNetConfig::require_sntp_before_tls` still defaults to `false` (and is not enabled in `bins/bao1x-httpd/src/main.rs`), so a 5-second UDP/123 drop silently fails open to static `2026-12-26` TLS verification — allowing an expired-certificate MITM to forge an HTTPS `Date:` header and escalate `clock_trusted_via_tls = true`! In addition, `SNTP_INITIAL_WAIT_MS` (`5_000 ms`) equals `per_peer_sntp_timeout_ms` (`5_000 ms`), causing 2-server failover/quorum to expire before Peer 2 can finish.
2. **`XAUD-02-R3-02` [MEDIUM]**: The fix for `XAUD-02-R2-03` in `bins/bao1x-httpd/src/main.rs:870` passed `(0, 0)` instead of `(1, 1)` to `server.install_cert_chain(...)`. Because `BaoWebServer::install_cert_chain` (`crates/bao-server/src/lib.rs:245-246`) treats `(0, 0)` as the auto-parse sentinel (`set_chain_auto_validity`), `CertStore` parses the DER boot cert back to `(2026-01-01, 2030-01-01)` — leaving the September-2028 ACME retry deadlock completely intact!
3. **`XAUD-02-R3-03` [MEDIUM]** *(new cross-boundary regression from `XAUD-02-R2-01`)*: `on_untrusted_tls_time_error` (`crates/bao1x-acme-net/src/lib.rs:598`) calls `clock.set_unix_time_secs(0)`. On bare-metal `TickTimer` (`crates/bao1x-boot-rt/src/timer.rs:214-217`, and `HostClock` at `crates/bao-sim-host/src/lib.rs:117-120`), `set_unix_time_secs(0)` stores `Some((0, now_ms))` instead of `None`. One second later, `unix_time_secs()` returns `Some(1..3599)`, bypassing `tls-slim`'s `now_unix_secs == 0` unsynced-clock session ticket guard (`crates/tls-slim/src/handshake.rs:870, 1516, 1914`) and causing `build_alpn01_cert_tbs` (`crates/acme-min/src/alpn01.rs:49-50`) to fail with `DerError::InvalidTime`.
4. **`XAUD-02-R3-04` [LOW]**: Sub-item #2 of `XAUD-02-R2-06` remains unfixed — `init_acme_account_signer` (`bins/bao1x-httpd/src/main.rs:757`) still discards `LeafKeyOrigin`, leaving a stale `SlotId::AcmeAccount` `kid` URL active after account-key recovery/re-provisioning.

---

## Wave-2 Fix Verification Matrix

| Wave-2 ID | Sev | Status | Verification Notes |
| :--- | :---: | :---: | :--- |
| `XAUD-02-R2-01` | HIGH | **RESOLVED** *(1 regression)* | `tls_client.rs:103, 365-370` surfaces `TlsClientError::CertificateTimeInvalid` for `Expired`/`ExpiredContext`/`NotValidYet`/`NotValidYetContext`; `bao1x-acme-net/src/lib.rs:396-403, 589-606, 1050-1054, 1075-1080` tracks `clock_trusted_via_tls`, arms `allow_sntp_resync`, rotates `sntp_server_cursor`, and enforces 2-server initial-boot agreement (`<= 30 s`, `162.159.200.1` + `162.159.200.123`) plus `fallback_floor_unix_secs`; `sntp.rs:175-181, 201-211` adds `validate_clock_resync` / `sync_clock_from_sntp_after_tls_time_err`. **Regression**: `clock.set_unix_time_secs(0)` ticks up from `1970-01-01` on `TickTimer` (`XAUD-02-R3-03`). |
| `XAUD-02-R2-02` | HIGH | **PARTIAL** | Tick-1 race on healthy networks is closed via `deferred_https_req` + `sntp_initial_wait_ms` (`bao1x-acme-net/src/lib.rs:1090-1149`), and `require_sntp_before_tls` (`ClockUnsynced`) was added. **Remaining**: `require_sntp_before_tls` still defaults to `false` (`lib.rs:213`) and is unset in `bins/bao1x-httpd/src/main.rs:942-966`, plus `SNTP_INITIAL_WAIT_MS` (`5 s`) equals Peer 1 timeout (`5 s`) (`XAUD-02-R3-01`). |
| `XAUD-02-R2-03` | MED | **UNFIXED (BROKEN FIX)** | `bins/bao1x-httpd/src/main.rs:869-873` passes `(0, 0)` to `server.install_cert_chain(...)`, which triggers the `if not_before_unix == 0 && not_after_unix == 0` auto-parse branch at `crates/bao-server/src/lib.rs:245-246` -> `CertStore::set_chain_auto_validity` (`cert.rs:48-54`), restoring `(BOOT_CERT_NOT_BEFORE, BOOT_CERT_NOT_AFTER)` = `(2026-01-01, 2030-01-01)` (`XAUD-02-R3-02`). |
| `XAUD-02-R2-04` | MED | **RESOLVED** | `crates/bao-server/src/acme_sntp.rs:307-314` redraws once on RNG failure or `[0u8; 8]` and fails closed returning `None` (no `now_ms` fallback). `crates/bao1x-acme-net/src/lib.rs:725-727, 743, 1407, 1513, 1859-1871` rejects `[0u8; 8]` in both `start_sntp_prebuilt` and `generate_nonzero_sntp_cookie` (`UnseededRng`). Verified by unit test `e2e_mock_ca_and_guard.rs:2387-2460`. *(Note: unused legacy crate `crates/bao1x-outbound/src/sntp_client.rs:106-108` still has the old fallback but is not referenced by any production crate.)* |
| `XAUD-02-R2-05` | MED | **RESOLVED** | `bins/bao1x-httpd/src/key_persist.rs:40-126` wraps `raw` (`line 65`) and all returned P-256 secret scalars in `Zeroizing`. `bins/bao1x-httpd/src/main.rs:626-653, 676-779, 930-935, 1346-1553` makes `construct_p256_signer` fallible, wraps `hedge_seed`/`x25519_seed`/`tcp_seed_bytes`/`tls_seed` in `Zeroizing`, and explicitly drops/zeroizes all secrets and `sym` before every error return and reboot path (`scrub_crypto_state_for_reboot`). |
| `XAUD-02-R2-06` | LOW | **PARTIAL** | `bins/bao1x-httpd/src/nv.rs:78` now correctly sets `SlotId::AcmeAccount => 2048`. **Remaining**: `bins/bao1x-httpd/src/main.rs:757, 1547-1571` still discards `LeafKeyOrigin` and retains any stale `SlotId::AcmeAccount` `kid` URL after key recovery (`XAUD-02-R3-04`). |

---

## Remaining & Newly Identified Findings

### `XAUD-02-R3-01` [HIGH] — `require_sntp_before_tls` Still Defaults to `false` (5 s UDP/123 Drop Fails Open to `2026-12-26` & Promotes MITM `Date:` to `clock_trusted_via_tls = true`)
- **Origin**: Partial fix of `XAUD-02-R2-02`
- **Locations**:
  - `crates/bao1x-acme-net/src/lib.rs:92, 213, 790-798, 1050-1054, 1094-1115, 1344-1357`
  - `bins/bao1x-httpd/src/main.rs:942-966` (`init_acme_stack`)
- **BoringSSL / RFC Reference**:
  - BoringSSL `pki/verify_certificate_chain.cc:166-175, 1730` (`VerifyTimeValidity` strictly enforces `notBefore <= time <= notAfter` against real wall-clock time; RFC 5280 §6.1.3(a)(2)).
- **Exploit / Failure Scenario**:
  1. `AcmeNetConfig::new` (`crates/bao1x-acme-net/src/lib.rs:213`) sets `require_sntp_before_tls: false`, and `init_acme_stack` (`bins/bao1x-httpd/src/main.rs:942-966`) leaves it `false`.
  2. On an unprovisioned boot (or a boot whose persisted cert is >90 days old) in 2027+, an active network attacker simply **drops outbound UDP/123 packets for 5 seconds** (`SNTP_INITIAL_WAIT_MS = 5_000 ms`).
  3. At `t = 5_000 ms`, `drive_server` (`lib.rs:1104-1112`) sees `!synced && !require_sntp_before_tls` and silently dispatches outbound ACME HTTPS via `begin_http_tcp` (`lib.rs:1355`) using the static `fallback_floor_unix_secs` (`2026-12-26`).
  4. The attacker intercepts TCP/443 and presents a compromised, **expired** Dec-2026 certificate. `rustls-webpki` accepts it as valid on `2026-12-26`.
  5. The attacker responds with an HTTP 200 directory carrying `Date: Sat, 26 Dec 2026 06:00:00 GMT`. `drive_server` (`lib.rs:1045-1053`) treats this response as TLS-authenticated, sets `clock = 2026-12-26`, and sets **`self.clock_trusted_via_tls = true`** — permanently disabling `on_untrusted_tls_time_error`!
  6. **Failover timing bug**: Even on a benign network where Peer 1 (`162.159.200.1`) is unreachable or Peer 2 (`162.159.200.123`) is unreachable, `per_peer_sntp_timeout_ms(true)` (`lib.rs:790-798`) is `5_000 ms` (and `10_000 ms` for the final peer), which equals or exceeds `SNTP_INITIAL_WAIT_MS` (`5_000 ms`). Thus `drive_server` gives up waiting at `t = 5_000 ms` before Peer 2 can respond or before a valid Peer-1 sample can degrade, unnecessarily triggering fallback (or `ClockUnsynced` once fail-closed is enabled).
- **Minimal Exact Fix**:
  1. In `crates/bao1x-acme-net/src/lib.rs:213`, change the default to `require_sntp_before_tls: true` (fail closed whenever wall clock is unsynced; callers in UDP/123-blocked test harnesses can explicitly opt into `false`). Also explicitly set `acme_cfg.require_sntp_before_tls = true;` in `bins/bao1x-httpd/src/main.rs:962`.
  2. Align SNTP per-peer timeout and initial wait window so 2-server quorum + failover completes inside `sntp_initial_wait_ms`: e.g., set `SNTP_INITIAL_WAIT_MS: u64 = 12_000` (or cap `per_peer_sntp_timeout_ms` to `3_000 ms` for both peers when `timeout_ms >= 6_000`, so Peer 1 + Peer 2 finish within `6_000 ms < sntp_initial_wait_ms`).

---

### `XAUD-02-R3-02` [MEDIUM] — `(0, 0)` Boot Cert Validity Triggers `install_cert_chain` Auto-Parse Sentinel, Leaving September-2028 ACME Retry Deadlock Unfixed
- **Origin**: Broken fix of `XAUD-02-R2-03`
- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:866-874` (`install_boot_cert`)
  - `crates/bao-server/src/lib.rs:238-255` (`BaoWebServer::install_cert_chain`)
  - `crates/bao-server/src/cert.rs:48-54` (`CertStore::set_chain_auto_validity`)
  - `crates/acme-min/src/renew.rs:59-98` (`RenewalScheduler::should_renew`)
- **BoringSSL / RFC Reference**:
  - RFC 8555 §7.4 (automated certificate lifecycle management).
- **Exploit / Failure Scenario**:
  1. `bins/bao1x-httpd/src/main.rs:869-873` executes:
     ```rust
     #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
     let (nb, na) = (0u64, 0u64);
     ...
     let _ = server.install_cert_chain(vec![cert_der], nb, na, None);
     ```
  2. However, `BaoWebServer::install_cert_chain` (`crates/bao-server/src/lib.rs:245-250`) specifically interprets `(0, 0)` as "auto-extract validity from the X.509 DER leaf":
     ```rust
     if not_before_unix == 0 && not_after_unix == 0 {
         self.certs.set_chain_auto_validity(chain_der);
     } else {
         self.certs.set_chain(chain_der, not_before_unix, not_after_unix);
     }
     ```
  3. `set_chain_auto_validity` (`cert.rs:48-54`) runs `parse_x509_validity(&cert_der)`, which extracts `(BOOT_CERT_NOT_BEFORE, BOOT_CERT_NOT_AFTER)` = `(1_767_225_600, 1_893_456_000)` (`2026-01-01..2030-01-01`).
  4. If the one-shot `trigger_acme_renewal()` (`main.rs:1570`) fails for **any** transient reason (USB-NCM host route not yet up, `ClockUnsynced` once `XAUD-02-R3-01` is enabled, `CertificateTimeInvalid` SNTP recovery from `XAUD-02-R2-01`, DNS timeout, or CA 503), `AcmeDriver::poll` consults `RenewalScheduler::should_renew(..., Some((2026-01-01, 2030-01-01)))`. `renewal_threshold_unix` evaluates to **`2028-09-01`**, so `should_renew` returns `false` and **ACME never retries until September 2028**.
- **Minimal Exact Fix**:
  - In `bins/bao1x-httpd/src/main.rs:870`, change `let (nb, na) = (0u64, 0u64);` to `let (nb, na) = (1u64, 1u64);`.
  - With `(1, 1)`:
    - `install_cert_chain` takes the `else` branch and stores `(1, 1)` directly in `CertStore`.
    - `renewal_threshold_unix(1, 1)` returns `1`, so `RenewalScheduler::should_renew` cleanly waits for `clock.unix_time_secs().is_some()` (never racing SNTP!) and retries automatically with `60 s .. 6 h` exponential backoff until a real CA certificate is installed.
    - `drive_server` (`lib.rs:949`) ignores `not_before = 1 < MIN_SANE_UNIX_SECS`, and `LiveTelemetryState::refresh_1hz` (`main.rs:1049`) reports `cert_days_remaining = None`.
  - Add a regression test asserting that `install_cert_chain(vec![boot_cert], 1, 1, None)` yields `server.certs().validity() == Some((1, 1))` and `should_renew` returns `true` once `clock` is synced and backoff expires.

---

### `XAUD-02-R3-03` [MEDIUM] — `clock.set_unix_time_secs(0)` on `TickTimer` Ticks Up `Some(1..3599)`, Bypassing `tls-slim` Unsynced-Clock Ticket Guard and Breaking `TLS-ALPN-01` Validity
- **Origin**: Newly introduced cross-boundary regression from `XAUD-02-R2-01` fix
- **Locations**:
  - `crates/bao1x-acme-net/src/lib.rs:598` (`AcmeNetRunner::on_untrusted_tls_time_error`)
  - `crates/bao1x-boot-rt/src/timer.rs:195-217` (`TickTimer::set_unix_time_secs`)
  - `crates/bao-sim-host/src/lib.rs:111-120` (`HostClock::set_unix_time_secs`)
  - `crates/bao-server/src/lib.rs:782` (`BaoWebServer::poll_step_inner`) -> `crates/tls-slim/src/handshake.rs:870, 1516, 1914`
  - `crates/acme-min/src/client.rs:562, 788` -> `crates/acme-min/src/alpn01.rs:41-51`
- **BoringSSL Reference**:
  - BoringSSL `ssl/ssl_session.cc:480-493` (`ssl_session_is_time_valid` relies on monotonic, valid wall-clock `now` so session ticket `created_at` / expiry cannot drift into 1970 epoch timestamps).
- **Exploit / Failure Scenario**:
  1. When an outbound ACME TLS handshake fails with `CertificateTimeInvalid` while `!clock_trusted_via_tls`, `on_untrusted_tls_time_error` (`bao1x-acme-net/src/lib.rs:598`) resets the clock via `clock.set_unix_time_secs(0)`.
  2. On real Baochip-1x hardware, `TickTimer::set_unix_time_secs(0)` (`crates/bao1x-boot-rt/src/timer.rs:214-217`) unconditionally stores `self.unix_sync = Some((0, now))` (same in `HostClock` at `bao-sim-host/src/lib.rs:118`).
  3. One second later, `TickTimer::unix_time_secs()` returns **`Some(1)`**, then `Some(2)`, ..., `Some(3599)` instead of `None` or `Some(0)`:
     - **TLS 1.3 session ticket guard bypass**: `crates/bao-server/src/lib.rs:782` computes `let now_unix = clock.unix_time_secs().unwrap_or(0);` -> passes `now_unix_secs = 1, 2, ...` into `tls-slim`, bypassing `config.now_unix_secs > 0` / `== 0` (`crates/tls-slim/src/handshake.rs:870, 1516, 1914`) and issuing/accepting TLS 1.3 `NewSessionTicket`s timestamped at `1970-01-01T00:00:01Z` while the clock is unsynced!
     - **`TLS-ALPN-01` issuance failure**: `crates/acme-min/src/client.rs:788` passes `now_unix = 1..3599` to `build_alpn01_cert_tbs`, which explicitly rejects `1..3599` with `Err(DerError::InvalidTime)` (`crates/acme-min/src/alpn01.rs:49-50`) if no HTTP `Date:` header updated the clock before challenge construction.
     - **Stale plain-HTTP date bootstrap & telemetry corruption**: `client.rs:562` (`clock.unix_time_secs().is_none()`) evaluates to `false`, and `bins/bao1x-httpd/src/main.rs:1048-1051` computes `cert_days_remaining = Some(9999)` instead of `None`.
- **Minimal Exact Fix**:
  1. In `crates/bao1x-boot-rt/src/timer.rs:214-217` (`TickTimer::set_unix_time_secs`) and `crates/bao-sim-host/src/lib.rs:117-120` (`HostClock::set_unix_time_secs`), treat `secs == 0` as clearing the unsynced wall clock:
     ```rust
     fn set_unix_time_secs(&mut self, secs: u64) {
         if secs == 0 {
             self.unix_sync = None;
         } else {
             let now = self.now_ms();
             self.unix_sync = Some((secs, now));
         }
     }
     ```
  2. Defense-in-depth: in `crates/bao-server/src/lib.rs:782` and `crates/acme-min/src/client.rs:788`, map `unix_time_secs().filter(|&t| t >= 3600).unwrap_or(0)` (or `>= MIN_SANE_UNIX_SECS` in `client.rs:788`) so a sub-epoch clock value `1..3599` can never bypass `tls-slim`'s `now_unix_secs == 0` guard or trigger `DerError::InvalidTime` in `build_alpn01_cert_tbs`.

---

### `XAUD-02-R3-04` [LOW] — `init_acme_account_signer` Still Discards `LeafKeyOrigin`, Retaining Stale `SlotId::AcmeAccount` `kid` URL After Account-Key Recovery
- **Origin**: Unfixed sub-item #2 of `XAUD-02-R2-06` (`XAUD-02-11`)
- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:743-779, 1547-1571` (`init_acme_account_signer`, `httpd_main`)
  - `crates/bao-server/src/acme_sntp.rs:66-73` (`AcmeDriver::set_config`)
- **BoringSSL / RFC Reference**:
  - RFC 8555 §6.2, §7.3 (`kid` JWS header must bind to the active account public key).
- **Exploit / Failure Scenario**:
  `init_acme_account_signer` (`bins/bao1x-httpd/src/main.rs:757`) still discards `LeafKeyOrigin` (`let (sk, _) = match key_res { ... }`). When `KeyVaultSlot::AcmeAccount` suffers a torn write (`Corrupt`) and is wiped & re-provisioned (`RecoveredToRram`), or is freshly provisioned (`ProvisionedToRram`) while a previous `SlotId::AcmeAccount` URL persists in RRAM, `server.load_from_nv(nv)` (`main.rs:851`) loads the old `account_url`, and `server.set_acme_config` (`acme_sntp.rs:67-69`) preserves it — causing every ACME JWS POST signed with the new account key under the stale `kid` to fail permanently with HTTP `400`/`403`.
- **Minimal Exact Fix**:
  - Return `Result<(&'static mut AcmeAccountSigner<2>, LeafKeyOrigin), ()>` from `init_acme_account_signer`, add `pub fn clear_acme_account_url(&mut self)` on `BaoWebServer` / `AcmeDriver` (clearing `self.account_url = None` and `cfg.account_url = None`), and call it in `bins/bao1x-httpd/src/main.rs:1562` whenever `acct_origin != LeafKeyOrigin::LoadedFromRram` so `AcmeClient` registers the new account key via `NewAccount` and overwrites `SlotId::AcmeAccount`.

---

## Additional Verified Controls (No Regressions)
- **SNTP Cookie & Anti-Spoofing (`XAUD-02-R2-04`)**: Both `SntpDriver::poll_request` and `AcmeNetRunner::{start_sntp_prebuilt, start_sntp_standalone}` fail closed on RNG error or all-zero cookies (`[0u8; 8]`).
- **Private-Key Zeroization (`XAUD-02-R2-05`)**: All P-256 secret scalars, `BKV1` raw buffers, hedge/DRBG/TCP seeds in `key_persist.rs`, `main.rs`, `rram.rs`, `keyvault.rs`, and `tls_provider.rs` use `Zeroizing` / explicit `zeroize()` + `compiler_fence(SeqCst)` with zero early-return or reboot-before-wipe leaks.
- **Namespace Isolation & RRAM Safety**: `NoOpCountersNvStore` (`nv.rs:78`) now matches `BAO_ACME_LAYOUT_16K` (`CertBundle = 6144`, `AcmeAccount = 2048`), isolates `PRD1`/`STG1`/`DMO1`, and `bao1x-rram-vault/src/rram.rs` preserves all Baochip-1x silicon errata protections (`BLEP-002`/`004`/`005`/`006`, never reads `RRC_CR`).
- **Crypto / DER / ACME State Machine**: Exact P-256 curve equation check in `der.rs:32-153`, `x25519-dalek` `["static_secrets", "zeroize"]` + `was_contributory()`, `subtle/core_hint_black_box` in `sni_guard.rs`, IPv4 fragment drop in `classify_split_frame`, and strict HTTPS origin pinning in `client.rs` & `bao1x-acme-net` remain clean.
