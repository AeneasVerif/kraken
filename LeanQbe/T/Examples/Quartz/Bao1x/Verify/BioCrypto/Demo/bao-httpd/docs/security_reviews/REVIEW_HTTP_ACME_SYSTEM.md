# Security & Design Audit: HTTP/1.1, ACME v2, RRAM Persistence & System Hardening (`REV-3`)

- **Date**: 2026-12-26
- **Scope**:
  1. `crates/http-core/` & `crates/bao-server/` (+ read-only `crates/bao-sim-host/src/net_pool.rs`)
  2. `crates/acme-min/` & `crates/bao1x-acme-net/`
  3. `crates/bao1x-rram-vault/`, `crates/bao1x-boot-rt/`, `bins/bao1x-httpd/` (+ read-only `tools/ravenna-deploy/bao_flash.py`)
- **Mode**: Static source-code, protocol, and silicon-errata audit (read-only on all source files).

---

## Executive Summary

The codebase exhibits strong embedded systems engineering fundamentals: zero-allocation HTTP/1.1 request parsing, clean `HandshakeSlot` pool bounding with BIO job cancellation, zero reads of `RRC_CR`, compile-time + runtime RRAM bounds guards, Instruction-#1 WDT arming with trap/panic isolation, and RFC 7638/8555-compliant ES256 JWS and Y2038/Y2050-safe X.509 time handling.

However, this audit identified **4 CRITICAL**, **9 HIGH**, **9 MEDIUM**, and **4 LOW** findings that must be remediated before exposing `bao-httpd` to public Hacker-News traffic or enabling unattended On-Demand Let's Encrypt issuance on live Baochip-1x silicon.

### Severity Breakdown

| ID | Sev | Component | Summary |
| :--- | :---: | :--- | :--- |
| **F-01** | **CRITICAL** | `bins/bao1x-httpd/src/key_persist.rs` | Fallback private key `d = 1` on RNG failure gets permanently sealed into RRAM Key-Vault |
| **F-02** | **CRITICAL** | `bins/bao1x-httpd/src/{main.rs,crypto.rs}` | Silent TRNG failure falls back to predictable `rdcycle`/`now_ms` seed and persists long-term TLS leaf key |
| **F-03** | **CRITICAL** | `bins/bao1x-httpd/src/ncm_reboot.rs` | Unauthenticated plaintext UDP/9999 `BAO_REBOOT_BOOT1!` trigger accepts any source IP/MAC |
| **F-04** | **CRITICAL** | `crates/bao1x-acme-net/src/sni_guard.rs` | On-Demand SNI hairpin self-check bypassed via plaintext `ClientHello` nonce reflection |
| **F-05** | **HIGH** | `crates/bao-server/src/lib.rs` + `net_pool.rs` | Post-TLS Slowloris & empty TLS record stream pins 100% of HTTPS slots forever (bypasses timeouts & LRU) |
| **F-06** | **HIGH** | `crates/http-core/src/port80.rs` | Port-80 `301` reflects untrusted client `Host` header with `Cache-Control: public, max-age=3600` (Open Redirect / Cache Poisoning) |
| **F-07** | **HIGH** | `crates/bao-server/src/lib.rs` | `handle_decrypted_http` silently drops trailing pipelined HTTP bytes `> 2560 B` without closing connection (HTTP/1.1 desync) |
| **F-08** | **HIGH** | `crates/bao-server/src/acme_sntp.rs` + `sntp.rs` | `SntpDriver::on_response` passes `None` cookie when idle, letting any off-path UDP packet spoof wall-clock time |
| **F-09** | **HIGH** | `crates/bao1x-acme-net/src/sni_guard.rs` | On-Demand SNI TOFU permanent domain-lock hijack & rotating-subdomain Let's Encrypt rate-limit exhaustion |
| **F-10** | **HIGH** | `crates/bao1x-acme-net/src/tls_provider.rs` | `Sha256Drbg` defaults to hardcoded constant seed if caller omits `seed_rng()` (fail-open zero-entropy CSPRNG) |
| **F-11** | **HIGH** | `bins/bao1x-httpd/src/key_persist.rs` | Torn power-loss write during first `"BKV1"` key provision leaves slot `Corrupt`, permanently stranding device in ephemeral key mode |
| **F-12** | **HIGH** | `bao1x.x`, `mkuf2.py`, `bao_flash.py` | UF2 hard ceiling (`0x603D_A000`) overlaps persisted RRAM Vault (`0x603B_0000..0x603D_A000`) during firmware upgrades |
| **F-13** | **HIGH** | `bins/bao1x-httpd/src/{main.rs,crypto.rs}` | Default firmware uses SCE PKE (`pke-x25519`, `BLEP-006`) with no hardware completion timeout in `PkeEphemeralX25519` |
| **F-14** | **MEDIUM** | `crates/bao-server/src/lib.rs` | `drive_established` deadlocks or aborts when complete TLS records sit in `rx_tls` with `rx_queued == 0` or full buffer |
| **F-15** | **MEDIUM** | `crates/bao1x-acme-net/src/http.rs` + `client.rs` | Outbound ACME `ParsedUrl` allows `\r\n`/SP in `path` (HTTP splitting) and does not enforce HTTPS / CA origin pinning |
| **F-16** | **MEDIUM** | `crates/bao1x-acme-net/src/lib.rs` | SNTP UDP receiver ignores source IP/port and aborts in-flight sync on first spoofed packet; weak `smoltcp` `random_seed` |
| **F-17** | **MEDIUM** | `crates/acme-min/src/{alpn01.rs,client.rs}` | `TLS-ALPN-01` CN exceeds RFC 5280 64-char limit on long domains; `QueueFull` aborts ACME; uncapped `Retry-After` |
| **F-18** | **MEDIUM** | `crates/http-core/src/app.rs` | `Connection: keep-alive` header sent on `Connection: close` responses when static asset exceeds 2 KiB `scratch` |
| **F-19** | **MEDIUM** | `crates/bao-sim-host/src/net_pool.rs` + `bao-server` | `CloseWait` with `tx_q == 0` immediately closes socket even with unread `rx_q`; latent TLS record interleaving on short TX write |
| **F-20** | **MEDIUM** | `bins/bao1x-httpd/src/main.rs` | `wdt_feed()` invoked inside `udc.bringup()`/`ncm.bringup()` delay closure; event loop feeds WDT without crypto liveness check |
| **F-21** | **MEDIUM** | `crates/bao1x-boot-rt/tools/mkuf2.py` | `audit_elf_safety` omits `boot0`/`boot1` range, and `--allow-literal-warnings` also suppresses fatal `WFI` errors |
| **F-22** | **MEDIUM** | `crates/http-core/src/app.rs` | Global unauthenticated `POST /ping` token bucket lacks CSRF check; can starve `/ping` or drive 5,400 RRAM writes/day if ring enabled |
| **F-23** | **LOW** | `crates/http-core/src/app.rs` | `format_stats_json` 640 B buffer can overflow (`500`) under large `u64` counters + 32 escaped bytes in `last_ping` |
| **F-24** | **LOW** | `crates/acme-min/src/sntp.rs` + `bao1x-acme-net` | NTP Era 0 rollover fails in 2036; no min-year sanity floor; hardcoded `DEFAULT_FALLBACK_UNIX_SECS` deadlocks HTTPS bootstrap post-2027 |
| **F-25** | **LOW** | `crates/bao-server/src/lib.rs` | Port-80 `step_http_slot` stalls on requests `2048 < len <= 2560` and lacks round-robin fairness cursor |
| **F-26** | **LOW** | `crates/http-core/build.rs` + `bins/bao1x-httpd/src/main.rs` | CSP allows `script-src 'unsafe-inline'` instead of SHA-256 hash; boot diag in `/stats` discloses `t=fb` TRNG failure |

---

## Verified Security Invariants (Audited & Passing)

Before detailing defects, the following high-risk invariants were explicitly verified in source and **passed**:

1. **HTTP/1.1 Smuggling Resistance (`crates/http-core/src/parser.rs:121-288`)**:
   - Rejects `Transfer-Encoding` outright (`400`, line 278), duplicate `Content-Length` (`400`, line 270), bare CR/LF (`400`, lines 137-161), NUL/CTL bytes (`400`, lines 134, 245, 748), obs-fold (`400`, line 230), non-tchar / whitespace before `:` (`400`, line 240), missing/duplicate `Host` on HTTP/1.1 (`400`, lines 250-257, 285), and `..` / `%2e` path segments (lines 451-472).
   - Hard caps enforced with zero heap allocation and zero panics: 2 KiB headers (`431`), 32 headers (`431`), 256 B URI (`414`), 512 B body (`413`).
2. **XSS / JSON / SVG Injection (`crates/http-core/src/app.rs`, `fmt_buf.rs`, `site/index.html`)**:
   - `/badge.svg` (`app.rs:633-668`) formats only integer metrics (`requests_total`, `uptime_ms`) with zero user input.
   - `/stats` (`app.rs:322-324`, `fmt_buf.rs:87-112`) escapes `"`, `\`, controls, and non-ASCII bytes in `last_ping`, and `site/index.html:137` renders exclusively via `.textContent` (immune to DOM XSS).
3. **`HandshakeSlot` & `conn_gen` Lifecycle (`crates/bao-server/src/lib.rs:605-641, 697-936`)**:
   - `reconcile_https_slots` reconciles `SlotPhase::Listening`, `SlotPhase::Closing`, and `conn_gen != slot_gen` on every tick and invokes `handshakes.cancel_and_free(hs_idx, x25519, p256)`.
   - Every error path (`feed_wire` err, `TlsError::CryptoBusy`, `abort_handshake_error`, `Complete`) frees `hs_idx` and cancels in-flight BIO/PKE jobs. Round-robin `rr_cursor` (`lib.rs:521-535`) prevents slot-0 starvation.
   - `SingleChallengeStore` (`acme-min/src/lib.rs:42-95`) is single-threaded (no data race) and cleared on `Done`, `Failed`, `on_transport_error`, and per-authorization `valid`.
4. **RFC 8555 JWS, DER Length Encoding & X.509 Time (`crates/acme-min/src/{jws.rs,der.rs,client.rs}`)**:
   - `canonical_jwk_p256` (`jws.rs:10-23`) emits exact RFC 7638 lexicographical order (`crv,kty,x,y`) with no whitespace; `PendingJws` properly JSON-escapes `kid`/`nonce`/`url` and emits 64-byte raw `(r||s)` ES256 base64url signatures.
   - `badNonce` retries (`client.rs:21, 541-559`) are strictly capped at `MAX_BAD_NONCE_RETRIES = 3`.
   - `write_der_len` (`der.rs:207-223`) properly handles multi-byte lengths (`< 0x80`, `0x81`, `0x82`, `0x83`) for long domains `>= 128 B`; `ecdsa_raw64_to_der` (`bao-traits/src/lib.rs:211-238`) produces minimal positive DER integers.
   - `parse_asn1_time` & `write_x509_time` (`der.rs:164-204, 312-341`) use `u64` Unix seconds (Y2038-safe) and implement RFC 5280 UTCTime (`1950..=2049`) + GeneralizedTime (`>= 2050`) cleanly.
5. **Anti-Brick RRAM & Instruction-#1 WDT Invariants (`crates/bao1x-rram-vault/src/rram.rs`, `crates/bao1x-boot-rt/src/`)**:
   - **Zero `RRC_CR` reads** anywhere in the repository (`grep`-verified); all writes use full constants `0xFC00` / `0xFC02`; `0x4000_00F0` is never touched.
   - Compile-time `const` asserts and runtime checks confine all RRAM writes to `[0x6006_0000..0x603D_A000)`, user data to `[0x603B_0000..0x603D_9000)`, and Key-Vault to `[0x603D_9000..0x603D_A000)`, blocking `boot0`/`boot1`, OWCs, ACLs, Data Slots, deprecated Key Slots (`0x603F_0000`), and IFR.
   - `commit_word32_icache` (`rram.rs:246-350`) disables interrupts (`csrrci mstatus, 0x8`), prewarms the entire commit loop into I-cache using SRAM scratch on Pass 1, commits with zero RRAM fetches on Pass 2, flushes I$/D$ (`fence.i; .word 0x500F`), scrubs stack buffers, and `write_word32` (`rram.rs:553-584`) performs readback verification with 2 retries.
   - `_start` (`start.rs:36-65`) arms `WDT @ 0x4004_1000` (25 s / 50 s `WDOGRES`) before touching RAM/stack/clocks; `_trap_entry`, `bao1x_rt_trap_handler`, `bao1x_panic_handler`, and `soft_reboot_to_boot1()` **never** feed WDT and **never** execute `wfi`.

---

## Detailed Findings

### CRITICAL Findings

#### F-01: Hardcoded Fallback Private Key `d = 1` Permanently Sealed into RRAM Key-Vault
- **Location**: `bins/bao1x-httpd/src/key_persist.rs:37-48`, `bins/bao1x-httpd/src/key_persist.rs:90-98`
- **Root Cause**:
  ```rust
  fn generate_random_p256_secret<S: SymCrypto>(sym: &mut S) -> [u8; 32] {
      for _ in 0..8 {
          let mut sk = [0u8; 32];
          if sym.fill_random(&mut sk).is_ok() && SwP256Signer::<1>::from_secret_bytes(&sk).is_ok() {
              return sk;
          }
          wipe_bytes(&mut sk);
      }
      let mut fallback = [0u8; 32];
      fallback[31] = 1;
      fallback
  }
  ```
  If `sym.fill_random` returns `Err(...)` 8 times, `generate_random_p256_secret` silently returns the constant scalar `d = 1` (public key = basepoint `G`), and `load_or_provision_leaf_secret` immediately seals it into RRAM `0x603D_9000` (`kv.provision(...)`).
- **Impact**: Total compromise of server TLS identity. Any attacker knowing `d = 1` can sign forged TLS 1.3 `CertificateVerify` messages for any Let's Encrypt certificate issued against that persisted key across all future reboots.
- **Concrete Fix**: Change `generate_random_p256_secret` and `load_or_provision_leaf_secret` to return `Result<..., CryptoError>`. On RNG failure, fail closed (log to DUART and call `soft_reboot_to_boot1()` — never generate or seal a constant scalar).

---

#### F-02: Silent Fallback to Predictable Non-Cryptographic Seed Persists Weak Leaf Keys
- **Location**: `bins/bao1x-httpd/src/main.rs:668, 710-732`, `bins/bao1x-httpd/src/crypto.rs:925-951, 1144-1157`
- **Root Cause**: If both `try_trng_fifo5_16w()` and `try_trng_raw_buf_16w()` fail, `collect_trng_seed_512` silently returns `TrngSeedMode::Fallback(last_sr)` derived solely from `cycle_counter()`, `now_ms`, and `reset_reason`. `httpd_main` logs `trng_mode` to DUART and `/stats` (`t=fb`), but proceeds to seed `Aes128CtrDrbg`, generate & **permanently persist** the long-term TLS leaf private key (`0x603D_9000`), rotate the TLS session ticket key, and generate X25519 ephemeral keys.
- **Impact**: Boot cycle counts on deterministic bare-metal silicon have ~10–16 bits of variance. An attacker observing `t=fb` in `GET /stats` can brute-force the seed space offline to recover the server's persisted P-256 private key and session ticket key.
- **Concrete Fix**:
  1. Never provision a new key into `KeyVaultMMode` (`0x603D_9000`) when `matches!(trng_mode, TrngSeedMode::Fallback(_))`.
  2. Retry hardware TRNG initialization (with bounded attempts), and if hardware TRNG still fails in production builds, fail closed via `soft_reboot_to_boot1()` rather than serving TLS with a predictable CSPRNG.

---

#### F-03: Unauthenticated Plaintext UDP/9999 Remote Reboot Trigger (`BAO_REBOOT_BOOT1!`)
- **Location**: `bins/bao1x-httpd/src/ncm_reboot.rs:13-42, 88-97`, `bins/bao1x-httpd/src/main.rs:614-617`
- **Root Cause**: Under `--features transport-ncm`, `RebootInterceptDevice` inspects every inbound IPv4/UDP packet addressed to `DEVICE_IP:9999` whose payload starts with `b"BAO_REBOOT_BOOT1!"` and immediately calls `teardown_and_reboot()`, dropping the board into `boot1` UF2 recovery mode. It does **not** check source IP (`10.77.0.1`), source MAC (`DEFAULT_HOST_MAC`), IPv4 fragmentation (`ip[6..8]`), UDP checksum, or any cryptographic authentication.
- **Impact**: Any network misconfiguration, forwarded UDP packet, or compromised peer on the host link allows a single 59-byte unauthenticated UDP datagram to take the webserver permanently offline into `boot1` mode until manual operator intervention.
- **Concrete Fix**:
  1. Gate `RebootInterceptDevice` behind an explicit non-default `dev-udp-reboot` Cargo feature disabled in production builds (prefer USB control-endpoint vendor requests unreachable from L3).
  2. Where UDP reboot is needed in staging, enforce: `src_mac == DEFAULT_HOST_MAC`, `src_ip == GATEWAY_IP (10.77.0.1)`, IPv4 `frag_offset == 0 && !MF`, valid UDP checksum, AND an HMAC-SHA256 challenge-response or monotonic counter token using a host-provisioned secret.

---

#### F-04: On-Demand SNI Hairpin Self-Check Bypass via Plaintext Nonce Reflection
- **Location**: `crates/bao1x-acme-net/src/sni_guard.rs:151-208`, `crates/bao1x-acme-net/src/lib.rs:1083-1165`
- **Root Cause**: `OnDemandSniGuard::arm_selfcheck` embeds a secret 256-bit `nonce` in the plaintext `client_random` of an outbound TLS `ClientHello` (`ALPN = "acme-tls/1"`) sent to `<A(H)>:443`. Simultaneously, `on_incoming_client_hello` marks `probe.passed = true` whenever **any** incoming port-443 connection presents `sni == probe.host && client_random == probe.nonce`.
- **Attack Mechanics**:
  1. Attacker points `victim.attacker.com` to **attacker's own public server IP** (passes `is_public_unicast_ipv4`).
  2. Attacker sends `ClientHello(SNI = victim.attacker.com)` to Baochip `:443`.
  3. Baochip opens outbound TCP to `<attacker_ip>:443` and transmits the plaintext 32-byte `nonce`.
  4. Attacker's server immediately opens TCP back to `<baochip_ip>:443` and echoes that exact `ClientHello` (`SNI`, `ALPN = acme-tls/1`, `nonce`) within the 5 s timeout.
  5. Baochip sets `probe.passed = true` and initiates Let's Encrypt issuance for a domain that does **not** point to the Baochip!
- **Impact**: Completely defeats the self-check guard designed to prevent outbound ACME abuse and Let's Encrypt rate-limit exhaustion, and allows using the Baochip to probe arbitrary public IPv4 `:443` endpoints (public-IP SSRF).
- **Concrete Fix**:
  1. **Primary defense**: Require an explicit operator-configured hostname or domain allowlist (e.g., `*.my-domain.example` or exact FQDN) in production rather than open-world TOFU SNI discovery.
  2. **Hardening the self-check**: Never treat inbound receipt of a plaintext outbound nonce from an arbitrary source as proof of self-loopback. Either verify the inbound TCP 4-tuple matches the outbound hairpin socket (local ephemeral port + gateway NAT mapping), or bind the check to `SelfCheckPolicy::Port443HairpinOrPublicIpMatch` with a verified `known_public_ipv4` (requiring **both** hairpin pass AND `resolved_ip == known_public_ipv4`).

---

### HIGH Findings

#### F-05: Post-TLS Slowloris & Empty TLS Record Slot Pinning (Bypasses All HN Overload Hygiene)
- **Location**: `crates/bao-server/src/lib.rs:856, 1069-1075`, `crates/bao-sim-host/src/net_pool.rs:412, 447-462, 591-619, 686-708`
- **Root Cause**:
  - Pre-handshake slowloris is properly defeated by the hard 3.0 s `connected_at_ms` deadline while `!slot.handshake_done` (`net_pool.rs:603-610`).
  - However, `mark_handshake_done` (`bao-server/src/lib.rs:856`) immediately transitions the slot to `handshake_done = true` and `SlotPhase::Active`.
  - Thereafter, `net_pool.rs:412` resets `slot.last_activity_at_ms = now_ms` on **every** `recv_slot` call, and `net_pool.rs:687-708` LRU eviction **only** evicts `SlotPhase::KeepAliveIdle`.
  - Furthermore, `bao-server/src/lib.rs:1072` ignores `DecryptEvent::AppData { len: 0 }` (0-byte TLS application-data records) without closing or counting against a limit, while `consume_tls_wire` has already called `recv_slot` and refreshed `last_activity_at_ms`.
- **Impact**: An attacker opening 128 TLS 1.3 connections and sending either a 1-byte HTTP header fragment or a 0-byte TLS AppData record every 4 s keeps **100% of all 128 HTTPS slots** permanently in `SlotPhase::Active`. Neither `handshake_timeout_ms` (3 s), `active_stall_timeout_ms` (5 s), adaptive keep-alive (1.5 s), nor >85% LRU eviction will ever reclaim them — causing total denial of service with ~32 packets/sec.
- **Concrete Fix**:
  1. Track a non-resettable `request_header_deadline_ms` (e.g., 3 s from handshake completion or first byte of a new keep-alive request) in `EstablishedState`; abort the slot if a complete HTTP request is not parsed before the deadline.
  2. Cap consecutive 0-byte `AppData` records (e.g., max 2) and `KeyUpdate` records (e.g., max 4 per connection), aborting on excess.
  3. Add a hard max connection lifetime (e.g., 60 s under normal load, 10 s when pool utilization `> 75%`) and allow >90% emergency LRU eviction to reap oldest idle/slow `Active` slots that haven't completed a request recently.

---

#### F-06: Port-80 `301` Open Redirect & Cache Poisoning via Untrusted `Host` Header
- **Location**: `crates/http-core/src/port80.rs:139-183`
- **Root Cause**:
  ```rust
  let raw_host = match host {
      Some(h) if !h.is_empty() => h,
      _ => default_host,
  };
  ...
  w.push_str("Location: https://")?;
  w.push_str(clean_host)?;
  w.push_str(clean_target)?;
  w.push_str("\r\nContent-Length: 0\r\nCache-Control: public, max-age=3600\r\n")?;
  ```
  Although `validate_host` (`parser.rs:474-534`) blocks CRLF and `@`/`/` injection and `port80.rs:159-161` collapses `//`, any valid attacker-controlled domain or `attacker.example:8443` sent in `Host:` is reflected verbatim into a `301 Moved Permanently` with `Cache-Control: public, max-age=3600`.
- **Impact**: Enables Host-Header Open Redirects (phishing via `http://<baochip-ip>/...` with spoofed `Host`) and persistent shared-cache poisoning if any CDN/proxy sits in front of Port 80.
- **Concrete Fix**:
  1. Always redirect Port-80 traffic to the canonical configured `default_host` (or validate `req.host` strictly against an explicit allowlist matching the active TLS certificate SANs / `default_host`, falling back to `default_host` or returning `421 Misdirected Request`).
  2. Emit `Vary: Host` if multi-host redirects are ever allowed, or use `Cache-Control: no-store` for fallback redirects.

---

#### F-07: Silent Truncation of Pipelined HTTP Requests Causes Keep-Alive Stream Desync
- **Location**: `crates/bao-server/src/lib.rs:1395-1418`
- **Root Cause**: When a single decrypted TLS record contains a complete HTTP request plus trailing pipelined bytes (`consumed < pt_len`), `handle_decrypted_http` executes:
  ```rust
  if consumed < pt_len {
      let rem = &self.record_scratch.buf[consumed..pt_len];
      if rem.len() <= MAX_HTTP_RX_BYTES {
          if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
              state.rx_http.extend_from_slice(rem);
          }
      }
  }
  ```
  Because a single TLS record can be up to `MAX_TLS_RECORD_REASM` (4096 B), `rem.len()` can exceed `MAX_HTTP_RX_BYTES` (2560 B). When `rem.len() > MAX_HTTP_RX_BYTES`, `rem` is **silently discarded** while `close_after` remains `false`!
- **Impact**: The keep-alive connection stays open with the middle of the HTTP byte stream missing. Subsequent TLS records begin mid-request or mid-body, causing HTTP/1.1 framing desync.
- **Concrete Fix**: If `rem.len() > MAX_HTTP_RX_BYTES`, force `close_after = true` (or discard pipelining beyond the first response and send `Connection: close` / `431` on the follow-up).

---

#### F-08: SNTP v4 Off-Path Wall-Clock Spoofing When No Query Is In-Flight
- **Location**: `crates/bao-server/src/acme_sntp.rs:318-328`, `crates/acme-min/src/sntp.rs:64-78`
- **Root Cause**:
  - `SntpDriver::on_response` calls `sync_clock_from_sntp(clock, pkt, self.inflight_cookie)?`.
  - `parse_response` (`sntp.rs:74-78`) only verifies the 64-bit `Origin Timestamp` cookie when `expected_origin` is `Some(...)`:
    ```rust
    if let Some(expected) = expected_origin {
        if pkt[24..32] != expected { return Err(SntpError::OriginMismatch); }
    }
    ```
  - During the 6-hour interval between SNTP syncs, `self.inflight_cookie` is `None`. Any unsolicited 48-byte UDP packet delivered to `on_sntp_response` bypasses cookie verification completely and rewrites the server's wall clock!
  - Additionally, `sntp.rs:64` accepts `mode == 5` (NTP Broadcast) instead of strictly requiring `mode == 4` (Server), and `acme_sntp.rs:308-310` falls back to predictable `now_ms.to_be_bytes()` if `sym.fill_random` fails.
- **Impact**: An off-path attacker sending a single forged UDP packet can set the Baochip's clock to 1970 or 2035, breaking TLS 1.3 session ticket expiration (`now_unix_secs`), causing ACME `rustls-webpki` certificate rejection, and triggering premature/stalled ACME certificate renewals.
- **Concrete Fix**:
  1. In `SntpDriver::on_response`, immediately fail closed if no request is active: `let cookie = self.inflight_cookie.ok_or(SntpError::OriginMismatch)?;` and pass `Some(cookie)`.
  2. In `sntp.rs:64`, require `mode == 4` strictly (reject Mode 5 Broadcast).
  3. In `SntpDriver::poll_request`, return `None` if `sym.fill_random` fails rather than using predictable `now_ms`.

---

#### F-09: On-Demand SNI TOFU Permanent Domain Hijacking & Let's Encrypt Rate-Limit Exhaustion
- **Location**: `crates/bao1x-acme-net/src/sni_guard.rs:132-137, 211-244, 306-308, 324-364`
- **Root Cause**:
  1. **TOFU Hijack**: On a freshly flashed device (`locked_domain == None`), the first visitor whose SNI resolves to the Baochip's public IP triggers Let's Encrypt issuance and permanently locks `locked_domain` (and persists the cert to RRAM). Any internet scanner or opportunistic attacker who creates an A record `hijack.attacker.com -> <baochip_ip>` before the owner visits permanently hijacks the device's domain lock until manual RRAM wipe.
  2. **LE Rate-Limit Exhaustion**: Before `locked_domain` is set, an attacker can point rotating subdomains (`fail1.attacker.com`, `fail2.attacker.com`, ...) with a blocking `CAA 0 issue ";"` record to `<baochip_ip>` (or use F-04 nonce reflection). Each passes the self-check, triggers a real Let's Encrypt order + failed validation, and bypasses the 16-slot per-host negative cache — exhausting Let's Encrypt's account-level Failed Validation and New Order rate limits (60/hr under the 60 s global throttle).
- **Concrete Fix**:
  1. Require an explicit configured domain or suffix allowlist (e.g., `allowed_domains` / `allowed_suffix`) for On-Demand SNI provisioning, OR require an operator-armed provisioning window (e.g., first 10 minutes after physical/console trigger).
  2. Add an exponential global backoff on ACME failures (`60 s -> 120 s -> ... -> 6 h`) inside `OnDemandSniGuard` (not just per-host 15-min cooldown) and enforce a daily ACME attempt cap (e.g., max 5/day).

---

#### F-10: Unseeded `Sha256Drbg` Default Fallback in `bao1x-acme-net` TLS Provider
- **Location**: `crates/bao1x-acme-net/src/tls_provider.rs:56-71, 172-186`
- **Root Cause**: `Sha256Drbg::new()` initializes its internal state to hardcoded SHA-256 IV constants (`0x6a09e667...`) with no `seeded: bool` guard. `BaoSecureRandom::fill` (`tls_provider.rs:182-185`) unconditionally returns `Ok(())` even if `seed_rng()` was never called.
- **Impact**: While `TlsClient::new` calls `seed_rng(&seed)` (`tls_client.rs:123-126`), any caller invoking `acme_crypto_provider()` directly or using `DEFAULT_SYM` before seeding produces 100% deterministic X25519 ephemeral private keys and TLS `client_random` values (fail-open zero-entropy CSPRNG).
- **Concrete Fix**: Add `seeded: bool` to `Sha256Drbg` (default `false`, set `true` in `reseed()`). Return `Err(GetRandomFailed)` from `BaoSecureRandom::fill` and `Err(CryptoError::HardwareFault)` from `DefaultSymCrypto::fill_random` whenever `!seeded`.

---

#### F-11: Torn Power-Loss Write on First `"BKV1"` Key Provisioning Permanently Strands Device in Ephemeral Key Mode
- **Location**: `bins/bao1x-httpd/src/key_persist.rs:54-99`, `crates/bao1x-rram-vault/src/keyvault.rs:199-228`
- **Root Cause**:
  - `KeyVaultMMode::provision` writes 136 bytes (5 × 32-byte RRAM words) in-place at `0x603D_9000` with no A/B backup slot.
  - If power is lost after writing 1–4 words during first-ever provisioning, the next boot reads a half-written record that is neither valid `"BKV1"` nor all-`0x00`/all-`0xFF` -> `kv.status(KeyVaultSlot::TlsLeaf)` returns `Ok(KeyVaultStatus::Corrupt)`.
  - `load_or_provision_leaf_secret` (`key_persist.rs:59, 91-97`) only loads `KeyVaultStatus::Ready` and only provisions `KeyVaultStatus::Empty`. A `Corrupt` slot permanently falls through to `LeafKeyOrigin::EphemeralRam` on **every** future reboot!
  - Additionally, `key_persist.rs:75` compares the SHA-256 checksum with non-constant-time `==` after reading `raw` a second time from RRAM (duplicating `KeyVaultMMode::verify_record` which properly uses `ct_eq`).
- **Impact**: A single brownout/unplug during initial boot permanently disables TLS leaf key persistence, forcing a fresh key + new Let's Encrypt certificate on every reboot until Let's Encrypt's 5-duplicate-certs/week rate limit locks out the domain.
- **Concrete Fix**:
  1. Add a dual-slot A/B scheme inside the 4 KiB Key-Vault page (e.g., `TlsLeafA @ +0x000`, `TlsLeafB @ +0x200` with monotonic generation) OR, if strictly keeping single-slot `dabao-sdk` compatibility at `+0x000`, explicitly recover `KeyVaultStatus::Corrupt` (only when `CertBundle` is also absent or mismatched) by calling `kv.destroy(KeyVaultSlot::TlsLeaf, KEYVAULT_DESTROY_MAGIC)` and re-provisioning.
  2. Use `subtle::ConstantTimeEq` (`ct_eq`) inside `key_persist.rs` (or expose a single verified M-mode helper on `KeyVaultMMode`).

---

#### F-12: Firmware Upgrade UF2 Hard Ceiling (`0x603D_A000`) Overlaps Persisted RRAM Vault & Key-Vault
- **Location**: `crates/bao1x-boot-rt/link/bao1x.x:29, 41, 152`, `crates/bao1x-boot-rt/tools/mkuf2.py:59, 466, 593`, `tools/ravenna-deploy/bao_flash.py:80, 192`
- **Root Cause**: Although `bao1x.x` defaults `_bao1x_program_limit = 0x6016_0000` (1 MiB) and `mkuf2.py` defaults `--max-addr 0x60160000`, the hard ceiling in all three tools is `0x603D_A000` (start of OWCs). Meanwhile, `bao1x-rram-vault` stores persisted Let's Encrypt certs (`0x603B_0000..0x603B_4000`), counter ring (`0x603B_4000..0x603C_4000`), and the `"BKV1"` TLS private key (`0x603D_9000..0x603D_A000`).
- **Impact**: If a firmware image grows past 1 MiB and an operator raises `--max-addr` to `0x603DA000`, flashing a firmware UF2 can silently overwrite persisted certificates and destroy the `"BKV1"` private key.
- **Concrete Fix**: Set the hard firmware UF2 ceiling in `bao1x.x`, `mkuf2.py`, and `bao_flash.py` to `0x603B_0000` (`USER_DATA_MIN_ADDR`), reserving `0x603B_0000..0x603D_A000` strictly for persistent runtime vault partitions (allow overriding only via an explicit `--allow-overwrite-vault` flag).

---

#### F-13: Default Firmware Enables SCE PKE (`BLEP-006`) Without Hardware Hang Timeout
- **Location**: `bins/bao1x-httpd/Cargo.toml:11`, `bins/bao1x-httpd/src/main.rs:56, 675-678`, `bins/bao1x-httpd/src/crypto.rs:100-383, 554-579`
- **Root Cause**:
  1. `Cargo.toml` enables `pke-x25519` by default, invoking `pke_bench_clock_init_unsafe_blep006()` and running `PKE_FN_X25519` on the SCE PKE block. While `MIMMCR = 0` avoids `BLEP-005` and ephemeral single-use scalars reduce multi-trace exposure, official Baochip erratum **`BLEP-006`** states: *"Do not use the PKE block."* Non-constant-time modular arithmetic in SCE PKE can still create handshake timing side-channels and relies on undocumented PLL1 clock surgery (`_unsafe_blep006`).
  2. `PkeEphemeralX25519::reap_if_done` (`crypto.rs:554-579`) has **no timeout** on `ActivePkeOp::Handshake` or `ActivePkeOp::PoolRefill`. If SCE PKE ever stalls (`PKE_FR[0]` stays 0), `self.active` never returns to `Idle`, wedging all future TLS handshakes permanently while `run_event_loop` keeps feeding WDT every 250 ms.
- **Concrete Fix**:
  1. Track `started_ms` on `ActivePkeOp` in `PkeEphemeralX25519` with a hard timeout (e.g., 50 ms vs 1.7 ms nominal); on timeout, abort/reset PKE or fail over cleanly to `SwFallbackX25519` (or stop feeding WDT to force recovery).
  2. Evaluate making 0-jitter constant-time BIO or SW X25519 the default production profile (or explicitly document the accepted ephemeral-only `BLEP-006` risk envelope).

---

### MEDIUM Findings

#### F-14: `drive_established` Deadlocks or Aborts on Multi-Record `rx_tls` Buffers
- **Location**: `crates/bao-server/src/lib.rs:980-1016`
- **Root Cause**:
  1. Line 985 returns early when `rx_queued == 0` **before** checking if `state.rx_tls` already holds a complete remaining TLS record (e.g., Record 2 or `close_notify` left after draining Record 1 from a 4 KiB burst). If the peer is waiting for a reply (or sent TCP FIN), the buffered TLS record in `rx_tls` is stranded until timeout.
  2. Line 1002 checks `avail_room == 0` (`rx_tls.len() == MAX_TLS_RECORD_REASM`) and immediately calls `self.abort_established(idx)` **before** attempting to decrypt the complete record already sitting in `rx_tls`.
- **Concrete Fix**: Compute `use_rx_tls` first; only return early at line 985 when `rx_queued == 0 && !use_rx_tls`. When `use_rx_tls && avail_room == 0`, proceed directly to `decrypt_record(&state.rx_tls, ...)` and only abort if `decrypt_record` returns `NeedMoreData`.

---

#### F-15: Outbound ACME HTTP Request Splitting (`ParsedUrl` Path) & Unvalidated CA URL Redirects
- **Location**: `crates/bao1x-acme-net/src/http.rs:47-76, 112`, `crates/acme-min/src/client.rs:504-516, 604-627, 652-660, 792-793`
- **Root Cause**:
  1. `ParsedUrl::parse` validates `host` against whitespace/CR/LF (`http.rs:67`), but **never** validates `path`. A malformed or MITM'd ACME JSON URL containing `\r\n` or spaces is interpolated directly into `format_acme_http1` (`http.rs:112`), allowing HTTP request splitting.
  2. `AcmeClient` blindly follows `newNonce`, `newAccount`, `newOrder`, `Location`, `authorizations`, `challenge_url`, `finalize`, and `certificate` URLs without requiring `https://` (when `directory_url` is `https://`) or checking against RFC1918/loopback SSRF targets.
- **Concrete Fix**:
  1. In `ParsedUrl::parse`, reject any `path` containing bytes `<= 0x20`, `0x7F`, `#`, or non-ASCII, and cap `path.len() <= 512`.
  2. In `AcmeClient` (or `AcmeNetRunner::start_http_request`), enforce that all follow-up ACME URLs preserve `https://` whenever `directory_url` is `https://` and match the directory host (or reject private IPv4 targets unless `allow_private_ips` is set).

---

#### F-16: Outbound SNTP UDP Receiver Ignores Remote Endpoint & Weak `smoltcp` Seed
- **Location**: `crates/bao1x-acme-net/src/lib.rs:293-302, 472, 515, 917-935`
- **Root Cause**:
  1. `step_sntp` (`lib.rs:919`) ignores `_meta` (source IP/port) and consumes `self.sntp_job` on the first `>= 48 B` UDP datagram received on fixed port `49200`. A single spoofed UDP packet aborts the legitimate SNTP transaction (`SntpEvent::Failed` or `RawReply` -> `OriginMismatch`).
  2. `start_sntp_standalone` (`lib.rs:515`) ignores `sym.fill_random` errors (`let _ = ...`), risking an all-zero cookie.
  3. `iface_cfg.random_seed` (`lib.rs:293-302`) is derived from `now_ms ^ mac_addr` instead of `SymCrypto::fill_random`, making `smoltcp` DNS transaction IDs and TCP ISNs predictable.
- **Concrete Fix**: Verify `meta.endpoint.addr == IpAddress::Ipv4(sntp.server_ip.into()) && meta.endpoint.port == sntp.server_port`; on cookie mismatch, discard the datagram and keep listening until `timeout_ms` instead of aborting `sntp_job`. Pass hardware entropy into `iface_cfg.random_seed`, and return an error if `sym.fill_random` fails.

---

#### F-17: `TLS-ALPN-01` CN Length Violation (> 64 Chars), `QueueFull` ACME Abort & Uncapped `Retry-After`
- **Location**: `crates/acme-min/src/alpn01.rs:42-51`, `crates/acme-min/src/client.rs:704-716, 735-738, 771-774, 800-803, 831-834`
- **Root Cause**:
  1. `build_alpn01_cert_tbs` (`alpn01.rs:47`) writes `domain` (allowed up to 253 bytes by `validate_dns_name`) into Subject/Issuer `CN`, violating RFC 5280 `ub-common-name = 64` for long domains.
  2. In `client.rs:704-716` (`FetchAuthz`), `leaf_signer.submit_p256_sign(&tbs_digest)` treats `Err(CryptoError::QueueFull)` as a fatal error (`self.fail(...)`), unlike `PreparePost` (`client.rs:322`) and `BuildCsr` (`client.rs:423`) which retry on the next tick.
  3. `Retry-After` values from ACME responses are multiplied by 1000 with no upper bound; a huge value stalls renewal indefinitely while leaving `SingleChallengeStore` armed.
- **Concrete Fix**:
  1. Omit `CN` (RFC 8737 §3 requires only SAN `dNSName`) or use a fixed short CN (`"acme-tls"`) when `domain.len() > 64`.
  2. Add a `SubmitAlpnCert` retry state (or handle `QueueFull` in `poll()`) so P-256 contention during HN load spikes never aborts ACME.
  3. Cap `retry_after_secs` to e.g. `1..=60` seconds.

---

#### F-18: `Connection: keep-alive` Header Emitted on `Connection: close` Static Responses (> 2 KiB)
- **Location**: `crates/http-core/src/app.rs:454-470`, `crates/bao-server/src/lib.rs:61`
- **Root Cause**: When `req.keep_alive == false` (e.g. `HTTP/1.0` or explicit `Connection: close`), `handle_static` attempts `rewrite_connection_close(head, body, scratch)` into the 2 KiB `HTTP_SCRATCH_LEN` buffer. For any asset larger than 2 KiB (such as `index.html` in uncompressed/gzip/brotli form), `rewrite_connection_close` returns `Err(BufFull)`, and line 468 falls back to `ResponseBody::Prebaked(full)` — which advertises `Connection: keep-alive` right before the server sends `close_notify` and closes the socket.
- **Concrete Fix**: Stream static responses as two slices `(header, body)` (or rewrite only the ~400 B header slice into `scratch` followed by zero-copy XIP `body` slice) so `Connection: close` is always accurate with zero extra RAM copy.

---

#### F-19: TCP Half-Close (`CloseWait`) Premature Socket Close & Latent TLS Record Interleaving
- **Location**: `crates/bao-sim-host/src/net_pool.rs:640-643`, `crates/bao-server/src/lib.rs:1244-1263, 1618-1628`
- **Root Cause**:
  1. In `net_pool.rs:640`, when a peer sends a request followed immediately by TCP `FIN` (`CloseWait`), `if tcp_state == tcp::State::CloseWait && tx_q == 0 { sock.close(); }` closes our TX half **before** `bao-server` reads the pending request in `rx_q` (`rx_q > 0`), preventing any HTTP response from being sent.
  2. In `bao-server/src/lib.rs:1244-1263` and `1618-1628`, if `send_slot` ever short-writes (`sent < enc_len`), the remainder of the encrypted record is queued in `state.raw_tx`, yet `maybe_send_close_notify` is called immediately — potentially transmitting `close_notify` ahead of the partial record in `raw_tx`.
- **Concrete Fix**:
  1. Guard `net_pool.rs:640` with `&& rx_q == 0` so half-closed clients with buffered requests are served before closing.
  2. Guard `maybe_send_close_notify` with `if state.has_raw_tx() { return true; }`.

---

#### F-20: Watchdog Fed Inside USB Bring-Up Delay Closure & Unconditional Event-Loop Feeding
- **Location**: `bins/bao1x-httpd/src/main.rs:180-183, 222-225, 627-631`
- **Root Cause**:
  1. `init_transport` passes `&mut |ms| { wdt_feed(); clock.delay_ms(ms as u64); }` to `udc.bringup()` and `ncm.bringup()`. Feeding WDT inside a generic delay callback risks masking a wedged bring-up retry loop.
  2. `run_event_loop` feeds WDT unconditionally every 250 ms based solely on `TickTimer`, without verifying that USB or async crypto backends (`PkeEphemeralX25519`) are making forward progress.
- **Concrete Fix**: Remove `wdt_feed()` from the `bringup()` delay closure (feed once immediately before `bringup()`; the 25 s / 50 s WDT window vastly exceeds ~250 ms USB bring-up). In `run_event_loop`, gate `wdt_feed()` on a crypto/USB liveness health check (e.g., no stuck PKE op > 1 s).

---

#### F-21: `mkuf2.py` Static Anti-Brick Audit Gaps (`boot0`/`boot1` Missing, `--allow-literal-warnings` Suppresses `WFI`)
- **Location**: `crates/bao1x-boot-rt/tools/mkuf2.py:344-399, 604-610`
- **Root Cause**:
  1. `audit_elf_safety` (`mkuf2.py:358-362`) checks RRC, EVC, and OWC/ACL/IFR, but **omits `0x6000_0000..0x6006_0000` (`boot0`/`boot1`)** despite the docstring at line 349.
  2. Linking `HardwareRram` legitimately introduces `0x4000_0000` and `0x603D_A000` bounds constants, forcing operators to pass `--allow-literal-warnings` — which at lines 605-610 **also suppresses `wfi_count > 0` failures**!
  3. The scanner does not flag `lw` reads targeting `RRC_CR` (`0x4000_0000`) separately from allowed `sw` writes, nor specifically hard-fail on `0x4000_00F0` (self-destruct).
- **Concrete Fix**:
  1. Always hard-fail if `wfi_count > 0` regardless of `--allow-literal-warnings`.
  2. Add `(0x60000000, 0x60060000, "boot0/boot1")` to `forbidden_ranges` and add an explicit hard-fail check for `0x4000_00F0` (`RRC_AR` self-destruct) and `lw`/`lh`/`lb` using `RRC_CR`.

---

#### F-22: Global Unauthenticated `POST /ping` Rate Limiter & RRAM Wear Amplification Risk
- **Location**: `crates/http-core/src/app.rs:41-46, 197-223, 355-407`
- **Root Cause**: `POST /ping` uses a single global token bucket (16 burst, 1 token / 250 ms = 4 req/s) with no `Origin`/`Sec-Fetch-Site` check. A single remote client (or cross-site HTML form) can permanently exhaust the global bucket (`429` for all visitors) and trigger `nv_flush_every_pings = 64` every 16 seconds (~5,400 RRAM flushes/day if backed by `CounterRingNvStore`; currently mitigated in `bao1x-httpd` by `NoOpCountersNvStore`).
- **Concrete Fix**: Require `Sec-Fetch-Site: same-origin` (when present) or a custom header (e.g., `X-Bao-Ping: 1`) for browser CSRF hygiene, and increase `nv_flush_interval_ms` / cap `nv_flush_every_pings` flushes to at most 1 per 60 s (`now_ms - last_flush_ms >= 60_000`) so worst-case 24/7 `/ping` floods still stay within the 19.5-year `CounterRingNvStore` wear budget.

---

### LOW Findings

#### F-23: `format_stats_json` 640-Byte Stack Buffer Overflow Risk (`500`)
- **Location**: `crates/http-core/src/app.rs:255, 276-327`
- **Details**: Static JSON keys take ~375 B; 11 `u64` fields + 3 `u32` + 4 `u16` + 32 JSON-escaped `last_ping` bytes (up to 64 B if all `"`/`\`) can reach ~709 B, exceeding `body_arr = [0u8; 640]` and returning `500 Internal Server Error`.
- **Fix**: Increase `body_arr` to `[0u8; 800]` (well within stack and 2 KiB `HTTP_SCRATCH_LEN`).

#### F-24: SNTP Year-2036 Era 0 Rollover, No Min-Epoch Floor & Post-2027 Bootstrap Deadlock
- **Location**: `crates/acme-min/src/sntp.rs:80-87`, `crates/acme-min/src/alpn01.rs:34-39`, `crates/bao1x-acme-net/src/lib.rs:67, 817`
- **Details**:
  - `sntp.rs:83` rejects NTP timestamps `< NTP_UNIX_EPOCH_DELTA` without handling Era 1 rollover (Feb 7, 2036) and accepts ancient dates down to 1970-01-01.
  - `alpn01.rs:38` hardcodes fallback validity `(2026-01-01..2027-01-01)` and `bao1x-acme-net/src/lib.rs:67` hardcodes `DEFAULT_FALLBACK_UNIX_SECS = 2026-12-26`; after ~March 2027, if UDP/123 is blocked, `rustls-webpki` will reject Let's Encrypt's live 90-day server cert as `NotValidYet`, preventing HTTP `Date:` bootstrap.
- **Fix**: Support NTP Era 1 (when MSB == 0, add `1u64 << 32`), enforce a minimum build-epoch sanity floor (e.g. `>= 1_767_225_600`), and allow persisting last-known monotonic wall-clock epoch across reboots or updating fallback epoch from `build.rs`.

#### F-25: Port-80 `step_http_slot` Stalls on Requests `2048 < len <= 2560` & Lacks Round-Robin
- **Location**: `crates/bao-server/src/lib.rs:538-543, 1690-1727`, `crates/bao-server/src/config.rs:20`
- **Details**: Port-80 sockets have a 2048 B RX ring (`DEFAULT_HTTP_RX_BUF`) and peek without buffering into `HttpSlotState`, so any request with headers + body between 2049 and 2560 B returns `Incomplete` until timeout. Also `step_http_slot` iterates `0..n_http` without a round-robin cursor.
- **Fix**: Reject `Content-Length > 0` on Port 80 (only `GET`/`HEAD` HTTP-01 + redirects are valid on Port 80) and add a `http_rr_cursor`.

#### F-26: CSP `script-src 'unsafe-inline'` & `/stats` Boot-Diag Info Disclosure
- **Location**: `crates/http-core/build.rs:192`, `bins/bao1x-httpd/src/main.rs:540-596`
- **Details**: `build.rs` already computes SHA-256 and can replace `script-src 'unsafe-inline'` with an exact `'sha256-...'` hash of the inline `<script>` block in `index.html`. Additionally, writing `t=fb` into public `GET /stats` (`last_ping`) advertises TRNG failure to remote attackers (compounding F-02).
- **Fix**: Emit CSP script hash in `build.rs`, and gate detailed boot hardware diagnostics behind DUART or a `diag-stats` feature.

---

## Prioritized Remediation Roadmap

1. **Immediate (Before Any Public / Let's Encrypt Deployment)**:
   - Fix **F-01** (`d = 1` fallback), **F-02** (weak TRNG fallback persisting leaf keys), and **F-03** (unauthenticated UDP/9999 reboot).
   - Fix **F-05** (post-TLS Slowloris / empty TLS record slot pinning), **F-06** (Port-80 Host-header open redirect), **F-07** (pipelined HTTP drop desync), and **F-08** (SNTP `None` cookie bypass).
   - Fix **F-04** & **F-09** before enabling `OnDemandSniGuard` in production (require domain allowlist + fix nonce reflection).
2. **Short-Term (Hardening & Field Reliability)**:
   - Fix **F-10** (`Sha256Drbg` fail-closed `seeded` check), **F-11** (`"BKV1"` torn-write recovery), **F-12** (UF2 ceiling `0x603B_0000`), **F-13** (PKE hang timeout / BIO-SW default), and **F-14..F-22**.
3. **Follow-Up (Hygiene & Longevity)**:
   - Address **F-23..F-26** (`format_stats_json` 800 B buffer, NTP Era 1 + min-epoch floor, CSP script hash, Port-80 `Content-Length > 0` rejection).
