# XAUD-02-R2 — Wave-2 Re-Audit: ACME / PKI / Trust-Chain / NV Persistence

- **Auditor**: XAUD-02-R2 (Cross-Boundary Crypto & Trust-Chain Re-Auditor)
- **Date**: 2026-12-26
- **Baseline**: [XAUD-02_ACME_PKI_VAULT.md](./XAUD-02_ACME_PKI_VAULT.md) (Wave-1: 0 CRITICAL / 5 HIGH / 5 MEDIUM / 2 LOW)
- **Scope (Strictly Read-Only)**:
  - `crates/bao1x-acme-net/{Cargo.toml,Cargo.lock}`, `src/{lib,sni_guard,tls_provider,tls_client,http}.rs`
  - `crates/acme-min/src/{client,jws,csr,der,alpn01,sntp,nv_ab,renew,json,base64url,lib}.rs`
  - `crates/bao1x-rram-vault/Cargo.toml`, `src/{rram,keyvault,nv_store,counter_ring,signer}.rs`
  - `bins/bao1x-httpd/{Cargo.toml,Cargo.lock}`, `src/{nv,key_persist,cert,main}.rs`
  - Cross-boundary wiring in `crates/bao-server/src/{acme_sntp,cert,lib}.rs`
- **Trusted References**: Google BoringSSL (`pki/verify_certificate_chain.cc:166,1730,2079,2147`, `crypto/mem.cc:307-343`, `ssl/ssl_credential.cc`, `ssl/ssl_cert.cc`, `crypto/fipsmodule/ec/{ec,oct,simple}.cc.inc`), RFC 8555 (ACME v2), RFC 8737 (TLS-ALPN-01), RFC 5280 (X.509), RFC 4330 (SNTP v4), Baochip-1x Silicon Errata (`BLEP-002`/`004`/`005`/`006`).

---

## Convergence Verdict: **NOT CONVERGED**

| Severity | Wave-1 | Wave-2 Remaining | Finding IDs |
| :--- | :---: | :---: | :--- |
| **CRITICAL** | 0 | **0** | — |
| **HIGH** | 5 | **2** | `XAUD-02-R2-01`, `XAUD-02-R2-02` |
| **MEDIUM** | 5 | **3** | `XAUD-02-R2-03` *(new)*, `XAUD-02-R2-04`, `XAUD-02-R2-05` |
| **LOW** | 2 | **1** | `XAUD-02-R2-06` |

ACME / PKI / Vault has made strong progress — **8 of 12** Wave-1 findings are completely closed and verified — but it has **not yet reached convergence** due to **2 remaining HIGH** findings (initial-boot SNTP forward-jump lockout reaching TLS before `sync_clock_from_trusted_http_date`, and unsynced stale-floor TLS verification on tick-1 / UDP-123-blocked boots) and **3 MEDIUM** findings (a newly discovered cross-boundary boot-cert renewal deadlock until 2028, unfixed `now_ms` SNTP cookie fallback in `bao-server`, and remaining by-value `[u8; 32]` secret stack copies in `key_persist.rs`/`main.rs`).

---

## Wave-1 Fix Verification Matrix

| Wave-1 ID | Sev | Status | Verification Notes |
| :--- | :---: | :---: | :--- |
| `XAUD-02-01` | HIGH | **RESOLVED** | `crates/acme-min/src/client.rs:840-854` enforces `MAX_ISSUED_CERT_CHAIN_LEN = 4`, verifies `parse_x509_spki_p256(&chain_der[0])? == leaf_signer.public_key_sec1()`, and parses all intermediates `chain_der[1..]`. `bins/bao1x-httpd/src/cert.rs:117-119` uses `parse_x509_spki_p256` instead of `.windows(65)`. |
| `XAUD-02-02` | HIGH | **PARTIAL** | Standalone SNTP now enforces `validate_clock_update` (`bao1x-acme-net/src/lib.rs:749-761, 1054-1061`); `sntp.rs:16, 21, 148-163` caps `MAX_SANE_UNIX_SECS = 2038-01-01` and enforces `MAX_FORWARD_STEP_SECS = 86_400` post-sync; `sync_clock_from_trusted_http_date` (`sntp.rs:249-259`, `lib.rs:802`) added. **Remaining**: initial unsynced SNTP jump still wedges TLS before HTTPS `Date:` is reachable (`XAUD-02-R2-01`), and `SntpDriver::poll_request` still falls back to `now_ms.to_be_bytes()` (`XAUD-02-R2-04`). |
| `XAUD-02-03` | HIGH | **PARTIAL** | `fallback_floor_unix_secs` (`lib.rs:320, 460-471, 720-722, 803`) advances from persisted cert `notBefore` and trusted HTTPS `Date:`; `alpn01.rs:41-51` uses `2025..2038` on `0` and rejects `1..3599`; `client.rs:788` passes `clock.unix_time_secs().unwrap_or(0)`. **Remaining**: outbound ACME TLS still fires on tick 1 before SNTP finishes and still verifies against static `2026-12-26` when UDP/123 is blocked (`XAUD-02-R2-02`); uncovered boot-cert renewal deadlock (`XAUD-02-R2-03`). |
| `XAUD-02-04` | HIGH | **RESOLVED** | `client.rs:27, 237, 700-702` caps `domains` and `authorizations` at `MAX_AUTHORIZATIONS = 8`; `client.rs:739-750` requires `identifier.type == "dns"` and case-insensitive membership in `self.config.domains`; `client.rs:770` calls `validate_acme_token(&token)?`. |
| `XAUD-02-05` | HIGH | **RESOLVED** | `crates/bao1x-acme-net/Cargo.toml:31` enables `x25519-dalek` `["static_secrets", "zeroize"]` (verified in both `crates/bao1x-acme-net/Cargo.lock:913` and `bins/bao1x-httpd/Cargo.lock:1027` plus unit test `tls_provider.rs:559-563`). `tls_provider.rs:194-197` zeroizes `out`; `tls_provider.rs:230-253, 274, 314` zeroizes `key`, `iv`, and per-record `nonce`. |
| `XAUD-02-06` | MED | **PARTIAL** | `rram.rs:611-627, 638, 655` wraps all buffers in `Zeroizing`; `key_persist.rs:34-37` adds `buf.zeroize()` + `compiler_fence(SeqCst)`; `key_persist.rs:75` uses `subtle::ConstantTimeEq`. **Remaining**: by-value `[u8; 32]` secret returns, unwiped `raw` on early `?`, unwiped `key_res` stack copies, and reboot-before-wipe paths (`XAUD-02-R2-05`). |
| `XAUD-02-07` | MED | **RESOLVED** | `client.rs:221, 241-265, 281-283, 604-606, 684, 693, 697, 704, 712, 769, 917, 1019-1062` pins HTTPS `(host, port)` across all ACME URLs; `client.rs:25, 1064-1070` caps `Retry-After` at `60 s`; `lib.rs:779-786` checks `trigger_acme_renewal()` return and clears `acme_in_flight` on `false`. |
| `XAUD-02-08` | MED | **RESOLVED** | `der.rs:32-153` verifies exact P-256 curve equation `Y^2 ≡ X^3 - 3X + b (mod p)` (limb constants and modular arithmetic verified exact); `der.rs:469-512` validates outer `Certificate` SEQUENCE and TBS fields; `der.rs:582-595` enforces `year >= 2050` for `GeneralizedTime` (`0x18`). |
| `XAUD-02-09` | MED | **RESOLVED** | `lib.rs:1485-1516` drops IPv4 fragments (`(frag_field & 0x3fff) != 0`), invalid `total_len`, and truncated Ethernet/IPv4 frames. |
| `XAUD-02-10` | MED | **RESOLVED** | `bao1x-acme-net/Cargo.toml:35` enables `subtle/core_hint_black_box`; `sni_guard.rs:768-771` uses `#[inline(never)]` + `a.ct_eq(b)`; `sni_guard.rs:687-756` rejects duplicate SNI/ALPN extensions and non-exact inner/outer lengths. |
| `XAUD-02-11` | LOW | **UNFIXED** | `bins/bao1x-httpd/src/nv.rs:78` still has `SlotId::AcmeAccount => 1024` vs `2048`; `bins/bao1x-httpd/src/main.rs:722, 1399-1414` still discards `LeafKeyOrigin` and retains stale `SlotId::AcmeAccount` URL after account-key recovery (`XAUD-02-R2-06`). |
| `XAUD-02-12` | LOW | **RESOLVED** | `sni_guard.rs:50-55, 127-129` documents first-boot lock-hijack warning on `AllowAnyPublicFqdn`; `nv_ab.rs:474-519, 577-592` adds fallible `try_encode*` and `u16::try_from`; `keyvault.rs:335-339, 362` validates `pub_sec1` via `validate_p256_pubkey_sec1` + `VerifyingKey::from_sec1_bytes`. |

### Additional Verified Controls (No Regressions)
- **`PRD1`/`STG1`/`DMO1` Namespace Isolation** (`bins/bao1x-httpd/src/nv.rs:7-12, 70-125`; `main.rs:747-766`): Strictly isolates `CertBundle` and `AcmeAccount` per build environment while keeping `AppCounters` in SRAM.
- **Anti-Brick RRAM & Baochip-1x Errata** (`crates/bao1x-rram-vault/src/rram.rs`): Never reads `RRC_CR`; compile-time + runtime guards reject `boot0`/`boot1`, OWCs/ACLs/Data Slots/deprecated Key Slots (`BLEP-004`), IFR, and RRC MMIO; 2-pass I-cache-prewarmed commit with `mstatus.MIE = 0`, `fence.i` + `.word 0x500F`, register scrub (`li {tmp}, 0`), and `Zeroizing` staging buffers.
- **Fail-Closed `DomainPolicy` & `F-09` Rate Limits** (`crates/bao1x-acme-net/src/sni_guard.rs`): Default `DomainPolicy::AllowList(Vec::new())`, saturating exponential failure backoff (`60 s .. 6 h`), and rolling 24 h daily cap (`DEFAULT_MAX_DAILY_ISSUANCES = 5`) all intact.

---

## Remaining & Newly Identified Findings

### `XAUD-02-R2-01` [HIGH] — Initial Unsynced SNTP Forward-Jump Still Permanently Wedges TLS 1.3 and Makes `sync_clock_from_trusted_http_date` Unreachable
- **Origin**: Partial fix of `XAUD-02-02`
- **Locations**:
  - `crates/acme-min/src/sntp.rs:148-163` (`validate_clock_update`)
  - `crates/bao1x-acme-net/src/lib.rs:797-809, 963-967` (`drive_server`, `begin_http_tcp`)
- **BoringSSL / RFC Reference**:
  - BoringSSL `pki/verify_certificate_chain.cc:166, 1730, 2079, 2147` (`VerifyTimeValidity` rejects expired leaf certs strictly during the TLS handshake before any HTTP payload is exchanged).
  - RFC 4330 §5 (unauthenticated SNTP security considerations).
- **Exploit / Failure Scenario**:
  1. On boot, `clock.unix_time_secs()` is `None`. When the first UDP/123 SNTP request is sent, an on-path attacker observing the cleartext 8-byte `tx_cookie` injects a single reply with `unix_secs = 2037-06-01` (or even `real_time + 91 days`, which is within `MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS` = `2025..2038`).
  2. Because `clock.unix_time_secs()` is `None`, `validate_clock_update` (`sntp.rs:152`) skips `MAX_FORWARD_STEP_SECS`, accepting `2037-06-01` as the device's wall clock.
  3. All subsequent genuine UDP/123 SNTP replies (`2026-12-26`) are **permanently rejected** as rollback (`candidate_unix + 300 < 2037-06-01`).
  4. When ACME initiates an outbound HTTPS connection (`begin_http_tcp`, `lib.rs:964-967`), `TlsClient::new` validates Let's Encrypt's ~90-day server certificate at `ts = 2037-06-01`. `rustls-webpki` aborts the TLS 1.3 handshake with `CertificateRejected` (`Expired`).
  5. Because no HTTP response can ever be received over a failed TLS handshake, `sync_clock_from_trusted_http_date` (`lib.rs:802`) is **unreachable** (note that the unit test at `sntp.rs:403-414` invokes `sync_clock_from_trusted_http_date` directly, bypassing the TLS handshake). The unattended device remains permanently wedged until physical reboot.
- **Minimal Exact Fix**:
  1. Track clock provenance (`clock_trusted_by_tls: bool` in `AcmeNetRunner` / `SntpDriver`, defaulting to `false` until a TLS-authenticated HTTPS `Date:` succeeds).
  2. When `clock_trusted_by_tls == false` and an outbound ACME HTTPS handshake fails with `AcmeNetError::Tls(TlsClientError::CertificateRejected)`, clear/unlock the unauthenticated SNTP rollback lock (e.g., reset the unauthenticated clock sample or permit the next SNTP sync from a secondary server to step backward down to `fallback_floor_unix_secs`, while keeping `fallback_floor_unix_secs` as the lower bound).
  3. For additional defense against a single spoofed initial UDP/123 packet, require two consistent SNTP samples (within `<= 10 s` of each other, ideally from two servers) before locking `validate_clock_update`'s rollback floor on an unauthenticated initial boot sync, and never accept an SNTP timestamp earlier than `fallback_floor_unix_secs`.

---

### `XAUD-02-R2-02` [HIGH] — Outbound ACME TLS 1.3 Still Verifies Against Static `fallback_floor_unix_secs` (`2026-12-26`) Before SNTP Completes and When UDP/123 Is Blocked
- **Origin**: Partial fix of `XAUD-02-03`
- **Locations**:
  - `crates/bao1x-acme-net/src/lib.rs:70, 725-731, 828-837, 963-967`
  - `bins/bao1x-httpd/src/main.rs:1415-1417`
- **BoringSSL / RFC Reference**:
  - BoringSSL `pki/verify_certificate_chain.cc:166, 1730` (`VerifyTimeValidity`); RFC 5280 §6.1.3(a)(2).
- **Exploit / Failure Scenario**:
  1. **Tick-1 race on every unprovisioned boot**: `main.rs:1416` calls `server.trigger_acme_renewal()` before entering `run_event_loop_acme`. On the very first tick of `drive_server` (`lib.rs:725-837`), SNTP has only just queued its initial UDP packet (`clock.unix_time_secs() == None`), yet step 6 immediately emits `GET directory_url` and `begin_http_tcp` (`lib.rs:964-967`) verifies Let's Encrypt's TLS certificate against `self.fallback_floor_unix_secs` (`2026-12-26`), not real time.
  2. **Expired-certificate MITM in 2027+**: Whenever UDP/123 is blocked (by a network attacker or firewall) on a fresh boot (or a boot whose persisted cert is >90 days old), `clock.unix_time_secs()` stays `None`. `begin_http_tcp` validates the ACME server certificate against `2026-12-26` (or the stale persisted cert's `notBefore`), allowing an active attacker to present an **expired/compromised server certificate** that `rustls-webpki` accepts as valid.
  3. **Post-March-2027 liveness deadlock**: Once Let's Encrypt rotates to server certificates with `notBefore > 2026-12-26`, any fresh/factory-reset device behind a UDP/123-blocking firewall rejects Let's Encrypt's live certificate with `NotValidYet` during the TLS handshake, preventing the HTTPS `Date:` header at `lib.rs:802` from ever being reached.
- **Minimal Exact Fix**:
  1. In `crates/bao1x-acme-net/src/lib.rs` (and `bins/bao1x-httpd/src/main.rs:1415-1417`), **do not start outbound ACME HTTPS before SNTP has synced** (or completed a bounded wait window). Specifically, gate `server.poll_acme` / `start_http_request` for `https://` URLs on `clock.unix_time_secs().is_some()` by default — failing closed rather than silently verifying TLS certificates against a static `2026-12-26` constant.
  2. If an explicit firewall-traversal mode for UDP/123-blocked networks is required, use an authenticated time source (Roughtime / NTS) rather than validating TLS against a hardcoded build-epoch timestamp.

---

### `XAUD-02-R2-03` [MEDIUM] — Self-Signed Boot Cert (`2026..2030`) Silences ACME Retries Until September 2028 If Tick-1 Issuance Fails
- **Origin**: Newly discovered cross-boundary liveness defect
- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:818-831, 1407-1417` (`install_boot_cert`, `httpd_main`)
  - `bins/bao1x-httpd/src/cert.rs:12-14` (`BOOT_CERT_NOT_BEFORE`, `BOOT_CERT_NOT_AFTER`)
  - `crates/bao-server/src/acme_sntp.rs:153-158` (`AcmeDriver::poll`)
  - `crates/acme-min/src/renew.rs:80-98` (`RenewalScheduler::should_renew`)
- **BoringSSL / RFC Reference**:
  - RFC 8555 §7.4 (automated certificate lifecycle management).
- **Exploit / Failure Scenario**:
  1. On first boot (or after `PRD1`/`STG1` switch when `!loaded_persisted`), `install_boot_cert` (`main.rs:818-831`) installs a self-signed boot certificate into `CertStore` with `not_before = 2026-01-01` (`BOOT_CERT_NOT_BEFORE`) and `not_after = 2030-01-01` (`BOOT_CERT_NOT_AFTER`).
  2. `main.rs:1416` calls `server.trigger_acme_renewal()` once, bypassing `RenewalScheduler`.
  3. If that single tick-1 ACME run fails for **any** transient reason (USB-NCM host route not yet configured, DNS/SNTP timeout, transient CA 503, or `XAUD-02-R2-02` timing race), `AcmeDriver` resets `self.client = None` and schedules exponential backoff.
  4. Once backoff expires, `AcmeDriver::poll` (`acme_sntp.rs:153-158`) calls `scheduler.should_renew(clock.unix_time_secs(), now_ms, certs.validity())`. Because `certs.validity()` returns `Some((2026-01-01, 2030-01-01))`, `renewal_threshold_unix` evaluates to **`2028-09-01`** (2/3 of the 4-year self-signed validity). `should_renew` returns `false`, and **ACME never retries until September 2028** — stranding the server permanently on its untrusted self-signed boot certificate!
- **Minimal Exact Fix**:
  - Track whether the active `CertStore` chain is a placeholder self-signed boot cert (e.g., pass `(1, 1)` validity to `server.install_cert_chain` for the boot cert in ACME builds, or add `is_ephemeral_boot_cert: bool` on `CertStore` so `validity()` returns `None` or `(1, 1)` to `RenewalScheduler`). With `(1, 1)`, `RenewalScheduler::should_renew` waits for `clock.unix_time_secs().is_some()` (also fixing the tick-1 SNTP race!) and then retries with normal exponential backoff (`60 s .. 6 h`) until a real CA certificate is installed — removing the need for the one-shot `trigger_acme_renewal()` at `main.rs:1416`.

---

### `XAUD-02-R2-04` [MEDIUM] — Unfixed Predictable `now_ms` SNTP Cookie Fallback in `SntpDriver::poll_request`
- **Origin**: Unfixed sub-item #3 of `XAUD-02-02`
- **Locations**:
  - `crates/bao-server/src/acme_sntp.rs:307-311` (`SntpDriver::poll_request`)
  - `crates/bao1x-acme-net/src/lib.rs:575-578` (`AcmeNetRunner::start_sntp_standalone`)
- **BoringSSL / RFC Reference**:
  - RFC 4330 §5; BoringSSL `crypto/fipsmodule/rand/` (fail-closed CSPRNG — never substitute deterministic clock values for cryptographic nonces).
- **Exploit / Failure Scenario**:
  `crates/bao-server/src/acme_sntp.rs:308-310` still executes:
  ```rust
  if sym.fill_random(&mut cookie).is_err() {
      cookie = now_ms.to_be_bytes();
  }
  ```
  If `sym.fill_random` returns an error, `SntpDriver` fails open with predictable uptime milliseconds (`now_ms.to_be_bytes()`), enabling off-path UDP/123 spoofing (and if `now_ms == 0`, sets `cookie = [0; 8]`, which `parse_response` then rejects on every reply). Similarly, `start_sntp_standalone` (`lib.rs:575-578`) does not reject an all-zero cookie before transmitting.
- **Minimal Exact Fix**:
  - In `crates/bao-server/src/acme_sntp.rs:307-311`:
    ```rust
    let mut cookie = [0u8; 8];
    if sym.fill_random(&mut cookie).is_err() || cookie == [0u8; 8] {
        return None;
    }
    ```
  - In `crates/bao1x-acme-net/src/lib.rs:575-578`, return `Err(AcmeNetError::UnseededRng)` if `cookie == [0u8; 8]`.

---

### `XAUD-02-R2-05` [MEDIUM] — Remaining Private Key By-Value Stack Copies and Unwiped Early-Exit Paths in `key_persist.rs` & `main.rs`
- **Origin**: Partial fix of `XAUD-02-06`
- **Locations**:
  - `bins/bao1x-httpd/src/key_persist.rs:40-49, 54-129` (`generate_random_p256_secret`, `load_or_provision_key_slot`, `load_or_provision_leaf_secret`, `generate_ephemeral_leaf_secret`)
  - `bins/bao1x-httpd/src/main.rs:605, 615, 666-696, 711-733` (`construct_p256_signer`, `init_p256_signer`, `init_acme_account_signer`)
- **BoringSSL Reference**:
  - BoringSSL `crypto/mem.cc:307-317` (`OPENSSL_cleanse` on all error and return paths).
- **Exploit / Failure Scenario**:
  1. `generate_random_p256_secret` (`key_persist.rs:40`) and `load_or_provision_key_slot` (`key_persist.rs:59`) still return raw `[u8; 32]` by value instead of `zeroize::Zeroizing<[u8; 32]>`. In `main.rs:666-679` and `711-722`, destructuring `let (mut sk, ...) = match key_res { Ok(pair) => pair, ... }` copies the 32-byte private scalar out of `key_res` into `sk`; wiping `sk` leaves the unwiped `key_res` copy (and callee return slot) on the stack.
  2. In `load_or_provision_key_slot` (`key_persist.rs:64-67`), `raw` is a plain `[u8; BKV1_RECORD_LEN]` rather than `Zeroizing::new(...)`, so an early `?` error from `read_bytes` skips `wipe_bytes(&mut raw)`.
  3. In `init_acme_account_signer` (`main.rs:730-732`), if `AcmeAccountSigner::<2>::from_secret_bytes(&sk)` fails, `teardown_and_reboot(usb, clock)` runs before `wipe_bytes(&mut sk)`. Likewise, in `construct_p256_signer` (`main.rs:605, 615`), `soft_reboot_to_boot1()` runs while `sk` and `hedge_seed` remain live and unwiped in `init_p256_signer`'s frame.
- **Minimal Exact Fix**:
  1. Change `generate_random_p256_secret`, `load_or_provision_key_slot`, `load_or_provision_leaf_secret`, and `generate_ephemeral_leaf_secret` to return `Result<Zeroizing<[u8; 32]>, CryptoError>` / `Result<(Zeroizing<[u8; 32]>, LeafKeyOrigin), CryptoError>` (or write into caller-owned `sk_out: &mut Zeroizing<[u8; 32]>`).
  2. Wrap `raw` in `Zeroizing::new([0u8; BKV1_RECORD_LEN])` at `key_persist.rs:64`.
  3. Wrap `hedge_seed` in `Zeroizing::new([0u8; 32])` in `main.rs:688`; have `construct_p256_signer` return `Result<..., CryptoError>` so `init_p256_signer` drops/wipes `sk` and `hedge_seed` before rebooting; and drop/wipe `sk` in `init_acme_account_signer` before `teardown_and_reboot`.

---

### `XAUD-02-R2-06` [LOW] — Unfixed `SlotId::AcmeAccount` Stale `kid` URL After Account-Key Recovery & `min_slot_cap` Mismatch (`1024` vs `2048`)
- **Origin**: Unfixed `XAUD-02-11`
- **Locations**:
  - `bins/bao1x-httpd/src/nv.rs:76-80` (`NoOpCountersNvStore::load`)
  - `bins/bao1x-httpd/src/main.rs:706-737, 1399-1414` (`init_acme_account_signer`, `httpd_main`)
- **Exploit / Failure Scenario**:
  1. `NoOpCountersNvStore::load` (`nv.rs:78`) still allocates `min_slot_cap = 1024` for `SlotId::AcmeAccount`, whereas `BAO_ACME_LAYOUT_16K.acme_account.half_size` (`crates/bao1x-rram-vault/src/nv_store.rs:54`) is `2048`. A foreign-namespace record `> 1024 B` probed with a small buffer returns `Err(NvError::BufferTooSmall)` instead of ignoring the foreign tag (`Ok(None)`).
  2. `init_acme_account_signer` (`main.rs:722`) still discards `LeafKeyOrigin`. When `KeyVaultSlot::AcmeAccount` is `Corrupt` and re-provisioned (`RecoveredToRram`), `server.load_from_nv(nv)` (`main.rs:809`) still loads the old `SlotId::AcmeAccount` `account_url` (`kid`), and `server.set_acme_config` (`acme_sntp.rs:67-69`) preserves it — causing every ACME JWS POST signed by the new account key under the old `kid` to fail permanently with HTTP `400`/`403`.
- **Minimal Exact Fix**:
  1. Change `SlotId::AcmeAccount => 2048` in `bins/bao1x-httpd/src/nv.rs:78`.
  2. Return `(&'static mut AcmeAccountSigner<2>, LeafKeyOrigin)` from `init_acme_account_signer`, and when `acct_origin != LeafKeyOrigin::LoadedFromRram`, clear the stale `account_url` (e.g., via `server.clear_acme_account_url()` or passing `account_url: None` without inheriting stale `self.account_url`) so `AcmeClient` registers the new account key via `NewAccount` and overwrites `SlotId::AcmeAccount`.
