# Wave-2 Security Audit: Patch Verification, Self-Hosting DoS/Leakage & End-to-End Threat Model (`SEC-W2-1`)

- **Date:** 2026-12-26
- **Mode:** Strictly read-only static source audit, test verification, capacity/DoS modeling, and full-tree secret/path leakage scan.
- **Baselines Audited Against:** [`REVIEW_NET_AND_EXT_DEPS.md`](REVIEW_NET_AND_EXT_DEPS.md) (`REV-1`), [`REVIEW_TLS_AND_CRYPTO.md`](REVIEW_TLS_AND_CRYPTO.md) (`REV-2B`), [`REVIEW_HTTP_ACME_SYSTEM.md`](REVIEW_HTTP_ACME_SYSTEM.md) (`REV-3`), plus new self-hosting crate [`crates/src-browser/`](../../crates/src-browser/src/lib.rs).

---

## Executive Summary

Wave-2 remediation closed **13 of 18** previously open `CRITICAL`/`HIGH` findings across `bao1x-httpd`, `bao1x-acme-net`, `bao1x-usb-ncm`, `bao-sim-host` (allocator), `bao-server`, `tls-slim`, `http-core`, and `bao1x-boot-rt`. All five Wave-1 critical/high firmware patches in `bins/bao1x-httpd/` (`F-01`, `F-02`, `F-03`/`USB-01`, `F-11`, `F-13`) and the core `bao1x-acme-net` patches (`NET-01`, `NET-02`, `NET-05`, `F-10`, `F-15`) are **verified closed** in source.

However, **7 launch-blocking `CRITICAL`/`HIGH` gaps remain open** before exposing `bao.andres.systems` (with self-hosted `/src/` + `/src.tar.gz`) to Hacker News traffic:

1. **`SH-01` (`CRITICAL`, NEW — Self-Hosting Slow-Reader Pinning):** `F-05` patched RX slowloris, but TX slow-readers requesting the **`398,221 B` (`388.9 KiB`)** `/src.tar.gz` with a 1-byte TCP receive window reset `last_activity_at_ms` every `4.5 s` and pin **100% of all 128–192 HTTPS slots for up to 20.7 days** using `~1.5–2.3 KB/s`!
2. **`NET-01` (`CRITICAL`, OPEN in `bao-sim-host`/`bao-server`/`bao1x-outbound`):** `TcpPool::new()` (`net_pool.rs:284`) still leaves `smoltcp` `IfaceConfig::random_seed = 0` — deterministic TCP ISNs across every reboot on Port 443/80 (amplified by `NET-04` in-window RSTs).
3. **`F-04` / `F-09` (`CRITICAL`/`HIGH`, PARTIAL):** `OnDemandSniConfig::allowed_domains` closes both issues **when non-empty**, but `Default::default()` leaves `allowed_domains` empty and **fails open (`true`)**, leaving plaintext `ClientHello` nonce reflection and TOFU hijack active if an operator omits the allowlist.
4. **`SH-02` (`HIGH`, NEW — Self-Hosting CPU/TTFB Starvation):** Serving `/src.tar.gz` over `2.88 MB/s` Vex `bmul32` GCM takes **`138.4 ms` pure single-core CPU** (`7,460×` byte amplification; `6.6 dl/s` hard ceiling). `10` concurrent downloads saturate 100% of VexRiscv CPU (`~14.2 ms`/sweep) and starve `/` + `/status` TTFB unless gated (`<= 4–8` streams, `16 KiB`/tick budget, or BIO Shoup GHASH offload).
5. **`F-08` (`HIGH`, OPEN):** `SntpDriver::on_response` still passes `None` cookie when idle and `acme-min/src/sntp.rs:64` still accepts Mode 5 NTP Broadcast.
6. **`NET-03` (`HIGH`, OPEN):** `TcpPool` still lacks `SynReceived` quota/eviction (`85.3 SYNs/s` pins 128 HTTPS slots; `5.3 SYNs/s` pins 8 Port-80 slots) and post-handshake TX/active hard deadlines.
7. **`TLS-03`, `TLS-04` (partial), `ALLOC-02`, `DEP-01` (partial), `F-12` (`bao_flash.py`):** Ticket expiry bypass (`issued_at == 0`), `acme-tls/1` cert disarm TOCTOU fallback, unmasked M-mode spinlocks, `[0u8; 1024]` stack frames in `bao1x-acme-net`, and `bao_flash.py` still allowing `0x603D_A000` (overlapping the `0x603B_0000` Vault).

> **Immediate Build Integration Note (Observed During Audit):**
> `bao1x-zkne-sym` (`SYM-01`) changed `Aes128CtrDrbg::from_entropy(&[u8])` to return `Result<Self, CryptoError>`, which currently breaks compilation of `bins/bao1x-httpd` at `src/main.rs:763`, `src/crypto.rs:565`, `src/cert.rs:133`, and `src/key_persist.rs:177,183,208` until those 6 call sites handle the `Result`. Meanwhile `bao1x-acme-net` (`1/1` lib test), `bao1x-usb-ncm` (`15/15` lib tests), and `src-browser --features embed-source` (`7/7` lib tests; doc-tests have a syntax issue on `src/lib.rs:301`) compile and pass their unit suites.

---

## 1. Wave-1 Security Patch Verification

### 1.1 `bins/bao1x-httpd/` (`main.rs`, `crypto.rs`, `key_persist.rs`, `ncm_reboot.rs`, `Cargo.toml`)

| ID | Sev | Verdict | Exact Verification Evidence & Residual Notes |
|---|---|---|---|
| **F-01** | **CRITICAL** | **CLOSED** | `bins/bao1x-httpd/src/key_persist.rs:39-48`: Hardcoded `d = 1` fallback completely deleted. `generate_random_p256_secret()` retries 16× with `sym.fill_random()` + `is_valid_scalar_be(&sk)`, volatile-wipes on reject, and returns `Err(CryptoError::HardwareFault)`. `main.rs:503-510` fails closed via `teardown_and_reboot`. Unit test `leaf_key_persists_identically_across_reboots_and_fails_closed_on_broken_rng` verifies `BrokenRngSym -> Err`. |
| **F-02 / CRYPTO-01** | **CRITICAL** | **CLOSED** *(minor wipe hygiene)* | `bins/bao1x-httpd/src/crypto.rs:888-914` & `main.rs:722-728`: `TrngSeedMode::Fallback` and `rdcycle` seed completely removed; only `HwFifo5` and `HwRawBuf` exist. `collect_trng_seed_512()` returns `Result<([u8; 64], TrngSeedMode), u32>` and `httpd_main` fails closed to `soft_reboot_to_boot1()` on hardware fault. **Minor hygiene notes:** (1) `main.rs:766,769,773` wipe `sym_seed`/`x25519_seed` with `.fill(0)` (subject to LLVM DSE) instead of `wipe_bytes()`; (2) `crypto.rs:1091-1104` leaves `raw: [u8; 68]` unzeroized on stack; (3) `main.rs:577` ignores `let _ = sym.fill_random(&mut serial_seed)`. |
| **F-03 / USB-01** | **CRITICAL** | **CLOSED (prod)** / **HARDENED (dev)** | `bins/bao1x-httpd/Cargo.toml:11,30` & `main.rs:126-129,283-317`: `dev-udp-reboot` is **OFF by default**; production RRAM UF2 compiles `UsbTransport = CorigineNcm` with **0 bytes** of UDP/9999 reboot code (`transport_reboot_requested` returns `const false`). Under `--features dev-udp-reboot`, `ncm_reboot.rs:37-88` strictly enforces `src_mac == DEFAULT_HOST_MAC`, `src_ip == 10.77.0.1`, `dst_ip == 10.77.0.2`, non-fragmented IPv4 `(flags_frag & 0x3FFF) == 0`, valid RFC 1071 IPv4 header checksum, `dst_port == 9999`, and exact payload `b"BAO_REBOOT_BOOT1!"` (unit-tested at `ncm_reboot.rs:206-244`). **Dev-only residual:** no HMAC or UDP checksum check — keep `dev-udp-reboot` strictly banned from production RRAM UF2 builds. |
| **F-11** | **HIGH** | **CLOSED** *(minor mount check)* | `key_persist.rs:100-113` & `main.rs:447-458,489-501`: On `KeyVaultStatus::Corrupt`, recovers via `kv.destroy(KeyVaultSlot::TlsLeaf, KEYVAULT_DESTROY_MAGIC)` + re-provision **ONLY** when `cert_bundle_empty == true`, failing closed (`Err -> teardown_and_reboot`) if a `CertBundle` exists (verified by unit test `torn_bkv1_recovers_only_when_cert_bundle_is_empty`). `is_nv_cert_bundle_empty` uses `probe = [0u8; 8]` and matches only `Ok(None)` (fails closed on `BufferTooSmall`). **Residual micro-notes:** (1) `main.rs:531-534` falls back to `NoOpCountersNvStore::ram_only()` if `HardwareBaoNvStore::mount_hardware()` returns `Err`, which would falsely report `cert_bundle_empty == true` — fail closed on RRAM mount error in non-`sram-boot` builds; (2) `key_persist.rs:78` compares SHA-256 with `!=` rather than `ct_eq` (benign since `kv.status()` already validated via `ct_eq`). |
| **F-13** | **HIGH** | **CLOSED** *(BLEP-006 risk accepted)* | `crypto.rs:71,532-533,656-690`: `PKE_OP_TIMEOUT_MS = 50` added. `ActivePkeOp::Handshake` and `PoolRefill` record `started_ms`; `reap_or_timeout()` invokes `hw.reset_and_wipe()` (clears `PKE_FR` + runs `pke_sce_prepare`), increments `self.timeouts`, wipes secrets, and fails stalled jobs cleanly with `Err(CryptoError::HardwareFault)` (unit-tested in `pke_hang_timeout_resets_hardware_and_recovers_queue`). **Residual notes:** (1) `pke-x25519` remains default (`BLEP-006` ephemeral-only accepted risk); (2) `CRYPTO-04` bug remains at `crypto.rs:521-523` (`if let PkeSlotState::Completed(Ok(mut ss)) = self.state` copies `ss` by value and wipes the stack copy instead of `ref mut ss`); (3) `F-20` remains open (`main.rs:186,237,292` feed WDT inside USB `bringup()` delay closures and `main.rs:681` feeds WDT without checking `x25519.timeout_count()`). |

---

### 1.2 `crates/bao1x-acme-net/` (`lib.rs`, `sni_guard.rs`, `tls_provider.rs`, `tls_client.rs`, `http.rs`)

| ID | Sev | Verdict | Exact Verification Evidence & Residual Notes |
|---|---|---|---|
| **NET-01** *(outbound)* | **CRITICAL** | **CLOSED in `bao1x-acme-net`** *(OPEN in `bao-sim-host`/`bao-server`!)* | `lib.rs:133,182-191,318-326`: `AcmeNetConfig::random_seed: u64` is now mandatory non-zero (`try_new` fails closed with `AcmeNetError::UnseededRng` if `0`; `from_sym` draws 8 B from `SymCrypto::fill_random`). Passed into `iface_cfg.random_seed`. **Residual:** `next_tcp_port` (`lib.rs:874`) and `local_sntp_port` (`49200`) remain sequential/fixed, and `smoltcp`'s internal PRNG is still non-cryptographic `sPCG32`. |
| **NET-02** | **CRITICAL** | **CLOSED** | `lib.rs:1497-1559`: `classify_split_frame` applies `OutboundUdpFilter`, **explicitly dropping `src_port == 5353`** (`UDP_MDNS_PORT`), accepting `OutboundOnly` strictly from `(dns_servers, 53)` or `active_sntp`, and returning `SplitRoute::Drop` for all other UDP. **Integrator invariant:** caller MUST sync `demux.set_active_sntp(runner.active_sntp_endpoint())` each tick when SNTP runs! |
| **NET-05** | **HIGH** | **CLOSED** | 1. `SharedNetDemux::pump_rx` (`lib.rs:1634-1674`) only halts when `server_rx.is_full()`, NEVER when `outbound_rx.is_full()` — excess outbound frames drop cleanly (`outbound_dropped++`), eliminating Port-443 HOL blocking. 2. `step_sntp` (`lib.rs:1007-1043`) strictly checks `meta.endpoint == expected_remote` and RFC 4330 Origin Timestamp cookie via `parse_response(&pkt, Some(check_cookie))`, ignoring spoofed packets (`continue;`) instead of aborting `sntp_job`. **Minor residual (`F-16`):** `lib.rs:588,965` still ignore `let _ = sym.fill_random(&mut cookie)`. |
| **F-04** | **CRITICAL** | **PARTIAL (Mitigated with allowlist; fail-open default!)** | `sni_guard.rs:50,77,165-174,184,261`: Adding `allowed_domains: Vec<String>` prevents an attacker from triggering probes to attacker-controlled domains **whenever `allowed_domains` is populated** (e.g., `["bao.andres.systems"]`). **HOWEVER**, `OnDemandSniConfig::default()` initializes `allowed_domains: Vec::new()`, and `is_domain_allowed()` returns **`true` (fail-open)** when empty! When empty, `on_incoming_client_hello` (`sni_guard.rs:226-235`) still accepts plaintext `client_random == probe.nonce` from any source IP/port, leaving nonce reflection fully exploitable. |
| **F-09 / NET-06** | **HIGH** | **PARTIAL (Mitigated with allowlist; fail-open default!)** | Same root cause as `F-04`: `OnDemandSniConfig::with_allowed_domains(...)` prevents TOFU domain hijacking and rotating-subdomain Let's Encrypt rate-limit exhaustion, **but** empty `allowed_domains` fails open AND `OnDemandSniGuard` still lacks exponential global failure backoff (`60s -> 120s -> ... -> 6h`) and a daily ACME attempt cap. |
| **F-10 / NET-09** | **HIGH** | **CLOSED** | `tls_provider.rs:1-112` & `tls_client.rs:192-194`: Hardcoded-IV `Sha256Drbg` **completely deleted**! `BaoSecureRandom::fill` and `Aes128GcmCrypter` route directly through registered `ACTIVE_SYM` (`bao_traits::SymCrypto`) and fail closed (`Err(GetRandomFailed)` / `Err(EncryptError)` / `Err(DecryptError)`) when unregistered. Verified by passing unit test `secure_random_fails_closed_without_registered_sym_crypto`. *(See `ALLOC-02` below for `spin::RwLock`/`Mutex` IRQ masking.)* |
| **F-15** | **MEDIUM** | **CLOSED** *(minor hygiene)* | 1. `http.rs:70-75`: `ParsedUrl::parse` now strictly rejects empty `path`, missing leading `/`, and any byte `<= b' '` or `0x7f` (closing HTTP request splitting). 2. `lib.rs:306,388-395,426-436,506-510,815-822`: `AcmeNetRunner` enforces `pinned_https_origin` (both static from `on_demand_directory_url`/`pin_https_directory_url` and auto-pinned on first `https://` directory `GET`), rejecting `http://` downgrade or cross-origin CA URLs with `AcmeNetError::OriginMismatch`. *(Minor residuals: cap `path.len() <= 512` and reject `#`/non-ASCII `> 0x7E`; replace `0\r\n` prepend realloc at `http.rs:431-435` with a `ChunkedTrailers` state.)* |
| **DEP-01** | **HIGH** | **PARTIAL** | 1. `tls_client.rs:31-33,121-175`: `BoundedChainServerVerifier` enforces `intermediates.len() <= 4` (`MAX_CERT_CHAIN_LEN = 5`) and `MAX_SINGLE_CERT_DER_BYTES = 8_192`, bounding `rustls-webpki` recursion depth. 2. `bao1x.x:50` & `bao1x_sram.x:28`: Main stack doubled `32 KiB -> 64 KiB` (`0x10000`), adding `+32 KiB` safety margin over the `~25.5 KiB` P-384 peak! **Still open:** `[0u8; 1024]` stack buffers remain at `bao1x-acme-net/src/lib.rs:1289,1347`; `begin_http_tcp`/`poll_active_http`/`verify_signature` lack `#[inline(never)]`; runtime stack watermark painting (`0xA5A5_A5A5`) is not yet wired; `bao-sim-host` still pulls duplicate SW crypto crates in `no_std`. |

---

## 2. Master Open-Gap Fix Tracker Table (`CRITICAL` & `HIGH`, Plus Key `MEDIUM`)

Every finding from `REV-1`, `REV-2B`, `REV-3`, and this Wave-2 self-hosting audit (`SH-*`) that is **NOT YET FULLY CLOSED** is tracked below, ordered by severity:

| ID | Sev | Status | Owner Crate / File (`line`) | Concrete Remaining Gap & Minimal Fix |
|---|---|---|---|---|
| **SH-01** | **CRITICAL** | **OPEN (NEW)** | `bao-server` (`lib.rs:1525-1606`), `bao-sim-host` (`net_pool.rs:592-619`), `src-browser` (`build.rs:672`) | **Self-Hosting Slow-Reader Slot Exhaustion on `/src.tar.gz` (`388.9 KiB`):** `1 B / 4.5 s` TCP window pins 100% of 128–192 slots for `20.7 days` with `~1.5–2.3 KB/s`! **Fix:** Add `MAX_CONCURRENT_LARGE_STREAMS` (`4`/`8`, returning `503 Retry-After: 5`), non-resettable `tx_stream_started_at_ms` hard deadline (`10 s`) + min-throughput floor (`16 KiB/s` after `2 s`), and force `Connection: close` on `> 32 KiB` assets. |
| **NET-01** | **CRITICAL** | **OPEN** *(in server/pool)* | `bao-sim-host` (`net_pool.rs:284`), `bao-server` (`config.rs`, `lib.rs`), `bao1x-httpd` (`main.rs:540`), `bao1x-outbound` (`lib.rs:190,244`) | `TcpPool::new()` and `OutboundRunner::new()` still leave `smoltcp` `IfaceConfig::random_seed = 0` (deterministic TCP ISNs on every boot!). **Fix:** Add `pub random_seed: u64` to `PoolConfig`/`BaoServerConfig`, seed each pool with distinct 64-bit hardware TRNG entropy from `SymCrypto::fill_random()`, and randomize `OutboundRunner` DNS TXIDs / ports. |
| **F-04 / F-09 / NET-06** | **CRITICAL / HIGH** | **PARTIAL** | `bao1x-acme-net` (`sni_guard.rs:64,165-174,226-235,341-345`) | `OnDemandSniConfig::default()` has empty `allowed_domains` and **fails open (`true`)**, keeping plaintext nonce reflection + TOFU hijack + rotating-subdomain LE exhaustion open if misconfigured. **Fix:** Fail closed (`false`) when `allowed_domains.is_empty()` unless an explicit `allow_any_domain_unsafe_tofu: true` flag is set; add exponential global ACME failure backoff (`60s -> 6h`) + daily attempt cap (`<= 5/day`). |
| **SH-02** | **HIGH** | **OPEN (NEW)** | `bao-server` (`lib.rs:1525-1606`), `bao1x-zkne-sym` (`ghash.rs`) | **Self-Hosting `/src.tar.gz` CPU & `/` TTFB Starvation:** `10` concurrent downloads @ `2.88 MB/s` Vex `bmul32` GCM burn `1.38 s` CPU (`14.2 ms`/sweep), starving `/` & `/status` TTFB. **Fix:** Cap large-stream encryption to `16 KiB/tick` (`<= 5.6 ms`), prioritize `<= 16 KiB` responses ahead of bulk streams, and wire BIO Shoup GHASH (`6.89` / `27.35 MB/s`) for payloads `> 4 KiB`. |
| **F-08** | **HIGH** | **OPEN** | `bao-server` (`acme_sntp.rs:308-328`), `acme-min` (`sntp.rs:64-78`) | `SntpDriver::on_response` passes `self.inflight_cookie` (`None` when idle -> bypasses cookie check); `sntp.rs:64` still accepts Mode 5 NTP Broadcast; `acme_sntp.rs:308` falls back to `now_ms` on RNG error. **Fix:** `let cookie = self.inflight_cookie.ok_or(SntpError::OriginMismatch)?;`, require `mode == 4` strictly, and return `None` from `poll_request` on RNG failure. |
| **NET-03** | **HIGH** | **OPEN** | `bao-sim-host` (`net_pool.rs:556-619,686-708`) | Half-open SYN flood saturates Port 443 at `85.3 SYNs/s` (Port 80 at `5.3 SYNs/s`); `Active` sockets have no hard max wall-clock lifetime and are exempt from Pass 3 eviction. **Fix:** Cap `SynReceived <= 25%` of pool (evicting oldest), tighten `syn_rcvd_timeout_ms` to `350 ms` >75% util, and add `max_active_request_ms` + fallback eviction of oldest `SynReceived`/`Closing` in Pass 3. |
| **NET-04** | **HIGH** | **OPEN** | `smoltcp 0.12.0` (`socket/tcp.rs:1630-1680`) | Upstream `smoltcp` accepts any in-window TCP RST (missing RFC 5961 §3.2 exact-SEQ check), compounding `NET-01` (`random_seed = 0`). **Fix:** Fix `NET-01` immediately; evaluate minimal patched `smoltcp` enforcing `seq_number == window_start` on RST. |
| **TLS-03** | **HIGH** | **OPEN** | `tls-slim` (`handshake.rs:993,1033-1039`, `lib.rs:106`), `bao-server` (`config.rs:102`) | Ticket expiry permanently bypassed when minted at `now_unix_secs == 0` (`issued_at == 0`); no `prev_ticket_key` overlap; no 7-day RFC 8446 lifetime clamp; `allow_psk_ke` defaults `true`. **Fix:** Refuse tickets when `now_unix_secs == 0`, reject `issued_at == 0`, clamp lifetime `<= 604_800`, add `prev_ticket_key` + periodic rotation, default `allow_psk_ke = false`. |
| **TLS-04** | **HIGH** | **PARTIAL** | `tls-slim` (`handshake.rs:901-908`) | App-data prohibition on `AcmeTls1` is now closed in `tls-slim/src/lib.rs:285,307,385`, **but** `write_certificate_message` (`handshake.rs:901-908`) still falls back to `config.cert_chain` if `acme_alpn_cert_der` is disarmed mid-handshake. **Fix:** Return `Err(TlsError::HandshakeFailure)` whenever `self.alpn == SelectedAlpn::AcmeTls1 && config.acme_alpn_cert_der.is_none()`. |
| **ALLOC-02** | **HIGH** | **OPEN** | `bao-sim-host` (`capped_alloc.rs:429-450`), `bao1x-acme-net` (`tls_provider.rs:64-99`) | Bare `AtomicBool` / `spin::RwLock`/`Mutex` without masking `mstatus.MIE` on single-core RV32 M-mode (IRQ allocation deadlocks until 50 s WDT). **Fix:** Save/disable/restore `mstatus.MIE` inside `with_lock` (keep `UnlockGuard` Drop guard) and enforce zero-alloc IRQ discipline. |
| **DEP-01** | **HIGH** | **PARTIAL** | `bao1x-acme-net` (`lib.rs:1289,1347`), `bao-sim-host` (`Cargo.toml`) | Chain cap (`<= 5`) + `64 KiB` stack landed! Remaining: move `[0u8; 1024]` off stack in `poll_active_http`, add `#[inline(never)]` on `begin_http_tcp`/`verify_signature`, add `0xA5A5_A5A5` stack watermark telemetry, and feature-gate `bio_sim_model` SW crypto in `bao-sim-host`. |
| **F-12** | **HIGH** | **PARTIAL** | `tools/ravenna-deploy/bao_flash.py:31,80` | `bao1x.x` & `mkuf2.py` lowered hard ceiling to `0x603B_0000`, **but `bao_flash.py:80` still has `RRAM_SAFE_END = 0x603D_A000`**, allowing UF2 flashing to overwrite persisted RRAM Vault (`0x603B_0000..0x603D_A000`)! **Fix:** Lower `RRAM_SAFE_END = 0x603B_0000` in `bao_flash.py` (with explicit `--allow-overwrite-vault` opt-in). |
| **F-17** | **MEDIUM** | **OPEN** | `acme-min` (`alpn01.rs:42-51`, `client.rs:704-716,736,772`) | `TLS-ALPN-01` CN exceeds 64 chars on long domains; `FetchAuthz` aborts ACME on `CryptoError::QueueFull`; `Retry-After` uncapped. **Fix:** Omit/shorten CN when `domain.len() > 64`; retry `QueueFull`; cap `retry_after_secs <= 60`. |
| **F-18 / SH-03** | **MEDIUM** | **OPEN** | `http-core` (`app.rs:259`), `src-browser` (`src/lib.rs:155-158`, `build.rs:672`) | Static assets `> 2 KiB` (including `/src.tar.gz`) emit `Connection: keep-alive` even when client sent `Connection: close`; `/src.tar.gz` omits `Accept-Ranges: none`. **Fix:** Stream `(header_slice, body_slice)` or bake `Connection: close\r\nAccept-Ranges: none` on `/src.tar.gz`. |
| **F-19** | **MEDIUM** | **OPEN** | `bao-sim-host` (`net_pool.rs:640`), `bao-server` (`lib.rs:1610-1645`) | `CloseWait && tx_q == 0` closes socket even when `rx_q > 0`; `maybe_send_close_notify` lacks `if state.has_raw_tx() { return true; }` guard. |
| **F-20** | **MEDIUM** | **OPEN** | `bins/bao1x-httpd` (`main.rs:186,237,292,681`) | WDT fed inside USB `bringup()` delay closures and unconditionally in `run_event_loop` without crypto/USB liveness check. |
| **CRYPTO-04** | **MEDIUM** | **OPEN** | `bins/bao1x-httpd` (`crypto.rs:521-523`) | `PkeJobSlot::clear()` zeroizes a stack copy (`Ok(mut ss)`) rather than in-place (`Ok(ref mut ss)`). |
| **USB-04** | **MEDIUM** | **OPEN** | `bao1x-usb-ncm` (`ncm.rs:1999-2110`) | `0xC0/0xBA` `wValue = 1..3` dumps raw RX/TX wire bytes over EP0 without debug feature gate; EP0 standard SETUP lacks strict direction/`wLength` checks. |
| **F-22..F-26, NET-07/08, ALLOC-03, DEP-02, TLS-05..07, BIO-01..02** | **MED/LOW** | **OPEN** | Various (`http-core`, `net_pool.rs`, `capped_alloc.rs`, `tls-slim`, `bao1x-p256-bio`) | Tracked for post-launch hardening (no `CRITICAL`/`HIGH` blockers). |

### Newly Confirmed CLOSED Since Wave-1 Audits (Outside Section 1)
- **`ALLOC-01` (`CRITICAL`, `bao-sim-host/src/capped_alloc.rs:430-449`):** Replaced `&mut [u8; CAP]` UB with `core::ptr::addr_of_mut!((*self.buf.get()).0).cast::<u8>()` + `UnlockGuard` Drop guard. *(Recommend running `cargo miri test` on `ArenaState` integer casts.)*
- **`F-05` RX Slowloris (`HIGH`, `bao-server/src/lib.rs:1268-1292,1383-1398`):** Added non-resettable `req_started_at_ms` (`request_header_timeout_ms`) + capped consecutive 0-byte TLS AppData records (`<= 4`). *(TX slow-reader tracked under `SH-01`.)*
- **`F-06` (`HIGH`, `http-core/src/port80.rs:158-203`):** Port-80 `301` now redirects strictly to canonical `default_host` (zero client `Host` reflection).
- **`F-07` (`HIGH`, `bao-server/src/lib.rs:1770,1841`):** `stash_pipelined_tail` forces `close_after = true` on oversized trailing pipelined bytes.
- **`F-14` (`MEDIUM`, `bao-server/src/lib.rs:1294-1320`):** `drive_established` now checks `rx_queued == 0 && !use_rx_tls` and decrypts full `rx_tls` before aborting.
- **`F-21` (`MEDIUM`, `crates/bao1x-boot-rt/tools/mkuf2.py:351-445,660`):** `WFI`, `boot0/boot1` (`< 0x6006_0000`), and Vault/OWC (`>= 0x603B_0000`) are now non-suppressible `fatal_errors` regardless of `--allow-literal-warnings`.
- **`USB-02` & `USB-03` (`HIGH`, `crates/bao1x-usb-ncm/src/ncm.rs:345-352,1047-1062,1832-1906`):** `XferError` reclaims RX/TX/INTR slots; `ready_rx_fifo` overflow frees & re-arms; `check_trb_ptr` validates 16-byte alignment + per-EP ring bounds; `rx_slot_slice`/`tx_slot_slice_mut` enforce release `assert!` (`15/15` tests passing).
- **`TLS-01` & `TLS-02` (`HIGH`, `crates/tls-slim/src/lib.rs:251-253,316-335`):** Plaintext outer `CT_ALERT` rejected on established connections; `KeyUpdate` capped at `MAX_PEER_KEY_UPDATES` with `IllegalParameter` on `req > 1` and secret zeroization.
- **`SYM-01` (`MEDIUM`, `crates/bao1x-zkne-sym/src/{lib.rs,gcm.rs}`):** `Aes128CtrDrbg::from_entropy` rejects empty seeds (`Result`); volatile zeroization + `SeqCst` fence added to DRBG and GCM paths.

---

## 3. Self-Hosting Specific Threat Model (`bao.andres.systems` — `crates/src-browser/`)

### 3.1 Measured Embedded Self-Hosting Footprint (`crates/src-browser --features embed-source`)
Measured directly from `cargo test --manifest-path crates/src-browser/Cargo.toml --features embed-source` (`src_routes.rs` generated output):

| Metric | Exact Measured Value | Notes |
|---|---:|---|
| Embedded source files / directories | **125 files / 41 dirs** | `14` allowlisted crates + `2` bins (`bao1x-httpd`, `bao1x-sram-loader`) |
| **`/src.tar.gz` (`SRC_TARBALL_BYTES`)** | **`398,221 B` (`388.9 KiB`)** | Deterministic gzip-9 POSIX `ustar` (`uid=gid=mtime=0`, `0` heap/SRAM) |
| `/src/...` HTML Brotli-11 (`SRC_HTML_BR_BYTES`) | **`619,502 B` (`605.0 KiB`)** | Pre-baked `HTTP/1.1 200 OK` headers + Brotli-11 body in XIP RRAM |
| `/src/...` HTML Gzip-9 (`SRC_HTML_GZ_BYTES`) | **`733,487 B` (`716.3 KiB`)** | Pre-baked `HTTP/1.1 200 OK` headers + Gzip-9 body in XIP RRAM |
| Total `src-browser` XIP RRAM `.rodata` | **`1,751,210 B` (`1.67 MiB`)** | `0 B` `.bss`, `0 B` `.data`, `0` heap allocs |
| Projected full RRAM UF2 (`httpd` + `acme-net` + `src-browser`) | **`~2.37 MiB` (`~0x602C_0000`)** | Fits safely under `0x603B_0000` Vault ceiling (`3,391 KiB`), **exceeds** Day-1 `0x6016_0000` (`1 MiB`) default -> requires `--max-addr 0x603B0000` & overriding `_bao1x_program_limit`! |

### 3.2 `SH-01` (`CRITICAL`): Large-Asset Slow-Reader Attack Pinning 100% of HTTPS Slots
- **Affected Code:** `crates/bao-server/src/lib.rs:1525-1606` (`flush_established_stream`), `crates/bao-sim-host/src/net_pool.rs:592-619` (`SlotPhase::Active` timeout), `crates/src-browser/src/lib.rs:147-159` (no concurrency cap).
- **Attack Mechanics:**
  1. Attacker opens `128` (`sram-boot`) or `192` (`rram-xip`) TLS 1.3 connections to `bao.andres.systems:443` (under `ravenna`'s `30 SYN/s` per-IP `nftables` limit, a **single IP** establishes all `192` connections in `6.4 s`).
  2. On each connection, attacker sends a `55 B` valid `GET /src.tar.gz HTTP/1.1` request (clears `F-05`'s `request_header_timeout_ms` in `< 1 ms`).
  3. Attacker advertises a **`1-byte`** (or **`512-byte`**) TCP receive window (`RCV.WND`) and ACKs `1 B` (or `512 B`) every **`4.5 s`** — just under `active_stall_timeout_ms = 5,000 ms`.
  4. Every ACK reduces `tx_q`, triggering `tx_q != slot.last_tx_queued` (`net_pool.rs:592`) and **resetting `slot.last_activity_at_ms = now_ms` forever**.
  5. Because the slot remains in `SlotPhase::Active`, neither Pass 2 adaptive keep-alive (`1.5 s`) nor Pass 3 >85% LRU eviction (`KeepAliveIdle`-only) can ever reclaim it.
- **Quantitative Impact:**
  - **Hold duration per single `GET /src.tar.gz`:**
    - At `1 B / 4.5 s`: `398,221 × 4.5 s = 1,791,994 s` ≈ **`20.7 days`** per request!
    - At `512 B / 4.5 s` (`min_chunk` at `lib.rs:1548`): `778 × 4.5 s = 3,501 s` ≈ **`58.3 minutes`** per request!
  - **Total attacker bandwidth to blackhole 100% of `bao.andres.systems`:**
    - `128` slots (`sram-boot`): **`28.4 ACKs/s`** (`~1.5 KB/s`) -> **100% outage for `/` and `/status`**.
    - `192` slots (`rram-xip`): **`42.7 ACKs/s`** (`~2.3 KB/s`) -> **100% outage for `/` and `/status`**.
  - Note: Hosting a `repo.git` packfile (`~300–450 KiB`) exhibits identical mechanics (`15–23 days` per slot).

### 3.3 `SH-02` (`HIGH`): Asymmetric Amplification, VexRiscv CPU Starvation & WDT Analysis
Comparing current production **`VexRiscv Zkne AES-128-CTR + BearSSL bmul32 GHASH` (`2.88 MB/s`)** against verified **BIO Shoup GHASH** kernels (`exploratory/sym-opt/SYMMETRIC_OPT_REPORT.md`):

| AEAD Backend | Measured Rate | Pure AEAD Time / `/src.tar.gz` (`398.5 KiB`) | VexRiscv CPU Share | Hard Ceiling (`/src.tar.gz` / s) | `10` Concurrent Downloads CPU / Sweep Cost |
|---|---:|---:|---:|---:|---|
| **Current: Vex `Zkne` + Vex `bmul32` GHASH** | **`2.88 MB/s`** | **`138.4 ms`** | **100%** | **`~6.6 dl/s`** *(incl. ~11 ms `smoltcp`/NCM)* | **`1.38 s`** total CPU; **`~14.2 ms`** blocking per `4 KiB` TX-ring sweep across 10 slots -> **100% CPU saturation**, starving `/` & `/status` TTFB from `1.2–7.4 ms` to **`> 150–500+ ms`**! |
| **1× BIO `ghash_shoup22_1core` + Vex `Zkne`** | **`6.89 MB/s`** | **`57.8 ms`** wall (**`18.0 ms`** CPU) | **~31%** *(3 BIO cores free for HS!)* | **`~17.3 dl/s`** | `10` streams finish in `0.58 s` wall at `31%` CPU (**`7.7×` less Vex CPU burn**); `/` stays `< 15 ms` p99! |
| **Dynamic 4× BIO `H^4` Shoup + Vex `Zkne`** | **`22.2–24.4 MB/s`** *(GHASH `27.35 MB/s`)* | **`16.3–18.0 ms`** | ~95% during burst | **`~55 dl/s`** *(USB-NCM line-rate limited)* | `10` streams finish in **`~180 ms`** total (**`8×` faster** than Vex `bmul32`)! |

- **Amplification Factor:** `55 B` request -> `~400.7 KiB` encrypted TLS wire payload (`~100` TLS records × `4,074 B` + `22 B` record overhead) = **`7,460×` byte amplification** (`40×` larger than the `~10 KiB` `/` page).
- **WDT Liveness Check (`50,000 ms` `WDOGRES`, `250 ms` `WDT_FEED_INTERVAL_MS`):**
  - At current `HTTPS_TX_BUF = 4,096 B`, a single worst-case `poll_step` encrypting `4 KiB` for all `192` slots concurrently takes `192 × 4,096 / 2.88 MB/s ≈ 273 ms` (just over one `250 ms` feed period, **`183×` below the `50 s` hard WDT** — so `10` concurrent streams will **not** trip WDT directly).
  - **HOWEVER**, if `HTTPS_TX_BUF` is raised (e.g., `16 KiB` -> `1.09 s`/sweep) or if a future loop drains multiple TX refills before returning to `run_event_loop`, WDT jitter and `smoltcp` RX ring drops (stalling USB-NCM RX slots) escalate sharply.

### 3.4 `SH-03` (`MEDIUM`): `src-browser` Self-Hosting Policy & Header Gaps
- **`crates/src-browser/build.rs:672` & `src/lib.rs:147-159`:** `/src.tar.gz` bakes `Connection: keep-alive` and omits `Accept-Ranges: none`, letting one keep-alive connection chain unlimited back-to-back `388.9 KiB` downloads and reproducing `F-18` (wrong `Connection: keep-alive` header on `Connection: close` requests because `398 KiB > 2 KiB` scratch).
- **`crates/src-browser/build.rs:34-45`:** `HARD_REFUSE_PATTERNS` / `POST_GATE_FORBIDDEN` check `b"ravenna.andres.systems"` (full FQDN) but do **not** catch standalone `b"ravenna"`, `b"1046"`, `b"bao@"`, `b"andreser"`, or `b"ssh-ed25519"`/`b"ssh-rsa"` if `ALLOWED_CRATES` or `ALLOWED_EXTS` ever expands.
- **Verified Safe in `src-browser`:** Zero path traversal (strict O(log N) binary search over compile-time `SRC_ROUTES` with `assert_valid_rel_path`), zero XSS (HTML-escaped in `build.rs`, `CSP: default-src 'none'; style-src 'unsafe-inline'`, `X-Content-Type-Options: nosniff`, `X-Frame-Options: DENY`), zero `Range` amplification (ignored by `http-core`), and deterministic `ustar` metadata (`uid=0`, `gid=0`, `mtime=0`, zero local usernames/timestamps).

### 3.5 Concrete 7-Point Self-Hosting Hardening Specification (Required Before Public `/src.tar.gz` Launch)
1. **Large-Asset Concurrency Semaphore (`BaoWebServer`):** Define `LARGE_RESPONSE_THRESHOLD = 16_384` (16 KiB) and `MAX_CONCURRENT_LARGE_STREAMS = 4` (`sram-boot`) / `8` (`rram-xip`). Increment when arming `tx_stream` with `len > 16 KiB`, decrement on completion/abort/reconcile. When full, immediately serve **`503 Service Unavailable`** with `Retry-After: 5` and `Connection: close` — guaranteeing `>= 124–184` slots stay dedicated to `/` and `/status`!
2. **Non-Resettable Transfer Deadline + Throughput Floor (`EstablishedState`):** Record `tx_stream_started_at_ms` and `tx_bytes_at_last_check` when a large stream starts. Abort unconditionally if:
   - `now_ms - tx_stream_started_at_ms >= 10_000 ms` (`MAX_LARGE_STREAM_DURATION_MS = 10 s` — a legit `1 Mbps` client finishes `398 KiB` in `3.2 s`), **OR**
   - After `2,000 ms`, average throughput `< 16 KiB/s` (`< 32 KiB` drained in first `2 s`).
   This eliminates the 20.7-day slow-reader attack completely.
3. **Per-Tick Bulk Encryption Budget + Small-Response Priority (`BaoWebServer`):** Cap aggregate encryption on `> 16 KiB` streams to **`16_384 B` per `poll_step` tick** (`<= 5.6 ms` at `2.88 MB/s`), and sweep small responses (`<= 16 KiB`: `/`, `/status`, `/stats`, `/src/` listings) **before** large streams. Bounds `/` TTFB jitter to **`< 6 ms`** even under 100% `/src.tar.gz` saturation!
4. **Force `Connection: close` + `Accept-Ranges: none` on `/src.tar.gz`:** Bake `Connection: close\r\nAccept-Ranges: none\r\n` directly in `src-browser/build.rs:658-674` (fixes `F-18` for `/src.tar.gz`, prevents keep-alive download chaining, and explicitly advertises no `Range` support — never implement multi-range `multipart/byteranges`).
5. **BIO Shoup GHASH Offload for Bulk Payloads (`> 4 KiB`):** Wire `bao1x-zkne-sym`'s `BioGhashBackend` to `ghash_shoup22_1core` (`6.89 MB/s`, 31% Vex CPU) or dynamic `4× BIO H^4` (`27.35 MB/s`) on large responses so `/src.tar.gz` stops bottlenecking the VexRiscv CPU.
6. **Edge `nftables` Conntrack Hygiene (`tools/ravenna-deploy/net_setup/`):** Set `net.netfilter.nf_conntrack_tcp_timeout_established=120` on the edge host and optionally add a per-source concurrent connection cap (`ct count over 12 drop`) on WAN->`BAO_IP:443`.
7. **Expand `src-browser` Build-Time Secret Gate:** Add `b"andreser"`, `b"ravenna"`, `b"1046"`, `b"bao@"`, `b"ssh-ed25519"`, `b"ssh-rsa"`, and `b"BEGIN "` to `POST_GATE_FORBIDDEN` in `crates/src-browser/build.rs` (using split/constructed byte literals so `src-browser` itself never triggers scanners).

---

## 4. Full-Tree Data, Secret & Internal-Path Leakage Audit

Scanned the entire `bao-httpd` tree (excluding `target/` and `.git/`) for private keys, SSH keys, corp paths/usernames, hostnames, SSH ports, public/LAN IPs, emails, USB serials, and checked-in binaries.

### 4.1 Findings Summary by Tier

| Tier | Category | Result | Exposure Risk if Self-Hosted / Published |
|---|---|---:|---|
| **Tier 1** | **Real Private Keys / PEM / SSH Keys / Passwords** | **0 real secrets found!** | **CLEAN.** Zero `BEGIN .*PRIVATE KEY` blocks, zero SSH private/public keys, zero API tokens/passwords. One mock path `"/home/user/.ssh/id_ed25519"` in `tools/silicon-runner/test_silicon_runner.py:564` (benign fixture). `crates/bao1x-boot-rt/tools/mkuf2.py:108` embeds `DEV_KEY_PKCS8_B64 = "MC4CAQAwBQYDK2VwBCIEIKindlyNoteThisIsADevKeyDontUseForProduction"` — this is the **public upstream `xous-core` Baochip dev signing key** (intentionally public; add a warning comment confirming it is NOT a secret and never used on fused prod boards). `crates/*/certs/isrg_root_x{1,2}.der` are public Let's Encrypt root certs. |
| **Tier 2** | **Internal Google / Corp Paths & Username (`andreser`, `.gemini/jetski`, brain UUIDs)** | **62 hits across 18 files** | **MUST SCRUB BEFORE PUBLIC GIT/TARBALL RELEASE!** Leaks corporate workstation path `/usr/local/google/home/andreser/.gemini/jetski/brain/<uuid>/...` and username `andreser`. Note: `src-browser/build.rs` auto-redacts `/usr/local/google/...` inside the **1** currently embedded file (`crates/bao1x-p256-bio/src/lib.rs:509-510`), so `/src.tar.gz` is currently clean (`zero_secret_or_corp_path_leaks_anywhere` passes), **but the raw workspace files on disk STILL contain all 62 hits!** |
| **Tier 3** | **Live Edge Host (`ravenna.andres.systems`), SSH User (`bao@`), & Custom SSH Port (`1046`)** | **174 hits of `ravenna` / 14 hits of port `1046` across 25+ files** | **MUST SCRUB BEFORE PUBLIC RELEASE!** Exposes the exact management SSH hostname (`bao@ravenna.andres.systems`) and non-standard SSH port (`1046`) of the live host attached to the Dabao board, plus internal operator runbook notes (e.g., "no human finger to hold PROG/RESET"). Currently **0 hits** leak into `src-browser`'s embedded `/src.tar.gz` allowlist, **but publishing `tools/`, `docs/`, `bins/bao1x-ncm-probe/`, `bins/bao1x-bench/`, or `crates/*/tests/` would expose them immediately!** |
| **Tier 4** | **Checked-In Precompiled Binaries (`28.0 MiB`) & `.pyc`/`.o`** | **4 large host ELFs + 1 Verilator binary + `.o`/`.pyc`** | **EXCLUDE FROM PUBLIC REPO / TARBALL.** Includes `tools/hn-loadgen/hn-loadgen` (`10.3 MB`), `tools/ravenna-deploy/net_setup/bin/bao-mock-ca` (`7.6 MB`), `tools/ravenna-deploy/net_setup/bin/hn-loadgen` (`7.0 MB`), `tools/ravenna-deploy/bin/bao-usb-bridge` (`692 KB`), `exploratory/bio-crypto/bio_sim` (`2.4 MB`), plus `.o`/`.dis`/`.pyc`. (Go/Rust host binaries embed absolute build paths `/usr/local/google/home/andreser/...` inside DWARF/Go metadata!) |

> **IPv4 & USB Serial Verification:** Zero private/public host IPs leaked (`10.77.0.1/2` are RFC 1918 USB point-to-point defaults; `1.1.1.1`/`9.9.9.9`/`162.159.200.1` are public DNS/Cloudflare NTP; other dotted quads are X.509 OIDs like `1.3.6.1.5.5.7.1.31`). Zero hardware USB serial numbers leaked (`99-baochip-net.rules` only matches generic VID/PID `1209:01b[01]` and `1d50:6196`).

---

### 4.2 Exact File-by-File Scrub List (Before Any Public Release or Git Mirror)

#### A. MUST SCRUB — Corp Paths (`/usr/local/google/home/andreser/.gemini/jetski/...`) — 18 Files (62 Hits)
1. **`crates/bao1x-p256-bio/src/lib.rs:509-510`** *(PRIORITY 1 — inside `src-browser` allowlist!)* -> Replace hardcoded `/usr/local/google/.../bio_sim` with `env!("BIO_SIM_BIN")` / `std::env::var("BIO_SIM_BIN")` fallback.
2. **`crates/bao1x-x25519-trng/src/lib.rs:586`** -> Replace hardcoded `bio_sim` path with `BIO_SIM_BIN` env var.
3. **`crates/bao-sim-host/src/bio_sim_model.rs:942,945`** -> Replace hardcoded `bio_sim` & `.bin` paths with env vars.
4. **`crates/bao-sim-host/examples/hn_sim_demo.rs:440,443`** -> Same as above.
5. **`crates/src-browser/build.rs:40,42,43,128,374,377` & `crates/src-browser/src/lib.rs:897,899,900`** -> Keep gate active, but avoid embedding literal personal username `andreser` / full corp prefix if `src-browser` itself is ever published (e.g., match generic `b"/usr/local/google/"` or pass custom patterns via env var).
6. **`bins/bao1x-bench/tools/audit_bench_elf.py:186-187`** -> Replace hardcoded `sys.path.insert` paths with `Path(__file__).resolve().parents[...]` / env var.
7. **`exploratory/bio-crypto/bio_harness.py:21`** -> Replace `MLDSA_REF_DIR` hardcoded path with env var.
8. **`exploratory/sym-opt/{bench_chacha20_opt_4core.py:10,bench_poly1305_4core.py:12,sym_harness.py:14}`** -> Replace `BIO_CRYPTO_DIR` with `Path(__file__).resolve().parent.parent / "bio-crypto"`.
9. **`exploratory/sym-opt/{aes128_ctr_zkne.dis:2,vex_sym_bench.dis:2}`** -> Regenerate with relative paths or remove `.dis`/`.o` artifacts.
10. **Markdown ``file:///usr/local/google/home/andreser/...`` links (8 docs):**
    - `docs/audit/CRUFT_AND_DEPENDENCY_AUDIT.md:4`
    - `docs/bsp_recon/BSP_MATRIX.md:9`
    - `docs/errata/BAO1X_ERRATA_AND_ISSUES.md:8,94,108`
    - `docs/telemetry/STATUS_REGISTERS.md:9,17`
    - `docs/transport/TRANSPORT_AND_SECURITY.md:24-26`
    - `exploratory/bio-crypto/BIO_TLS_SCHEDULER.md` (10 hits)
    - `exploratory/sym-opt/SYMMETRIC_OPT_REPORT.md` (15 hits)
    - `tools/ravenna-deploy/README.md` (5 hits) & `tools/ravenna-deploy/net_setup/SETUP_RAVENNA_NET.md` (7 hits)
    -> Convert all `file:///usr/local/google/...` links to repo-relative Markdown links!

#### B. MUST SCRUB — Live Edge Host (`bao@ravenna.andres.systems`) & SSH Port (`1046`)
Replace `bao@ravenna.andres.systems` -> `bao@edge-host.example.com` (or `<user>@<edge-host>`), `1046` -> `22` / `<ssh-port>`, and `DEFAULT_SSH_TARGET`/`DEFAULT_SSH_PORT` defaults -> `None` / `22`:
1. **`tools/silicon-runner/run_silicon_bench.py:5,7,50-51`** (`DEFAULT_SSH_TARGET = "bao@ravenna.andres.systems"`, `DEFAULT_SSH_PORT = 1046`!)
2. **`tools/e2e-silicon-suite/run_ravenna_httpd_e2e.py:3,8-11,91,1882`** (`DEFAULT_SSH_PORT = 1046`!)
3. **`tools/e2e-silicon-suite/{README.md,test_e2e_suite.py:513}`** & **`tools/silicon-runner/{README.md,test_silicon_runner.py:561,567}`**
4. **`tools/ravenna-deploy/{README.md,bao_flash.py,bridge_tap.sh,preflight.sh,test_bao_flash.py}`**
5. **`tools/ravenna-deploy/net_setup/{SETUP_RAVENNA_NET.md,apply_nft.sh:7,nftables-bao-edge.nft:2,9,setup_iface.sh,verify_e2e.sh}`** (explicitly remove `SSH port 1046` comments!)
6. **`bins/bao1x-ncm-probe/{README.md:51-68,test_ncm_throughput.py:4}`** & **`bins/bao1x-bench/{README.md:3,53,src/main.rs:3}`**
7. **`docs/errata/BAO1X_ERRATA_AND_ISSUES.md`**, **`docs/telemetry/STATUS_REGISTERS.md`**, **`docs/audit/CRUFT_AND_DEPENDENCY_AUDIT.md`**, **`docs/security_reviews/REVIEW_*.md`** (replace `ravenna.andres.systems` with `<edge-host>`).
8. **`crates/bao1x-acme-net/tests/e2e_mock_ca_and_guard.rs:752-753,931-1453`**: Decide whether to keep `bao.andres.systems` (public site domain) or replace test fixtures with `bao.example.net` / `admin@bao.example.net` (especially `admin@bao.andres.systems` email at line 753).
9. **`crates/bao1x-usb-hs/src/descriptors.rs:4,12`**, **`crates/bao1x-outbound/src/sntp_client.rs:16`**, **`crates/bao1x-x25519-trng/src/{lib.rs:17,pke_bench.rs:14,156}`** (cosmetic `ravenna` comments).

#### C. MUST EXCLUDE — Compiled Host Binaries & Build Artifacts (`28+ MiB`, may contain Go/Rust host build paths!)
- `tools/hn-loadgen/hn-loadgen` (`10.3 MB`)
- `tools/ravenna-deploy/net_setup/bin/bao-mock-ca` (`7.6 MB`)
- `tools/ravenna-deploy/net_setup/bin/hn-loadgen` (`7.0 MB`)
- `tools/ravenna-deploy/bin/bao-usb-bridge` (`692 KB`)
- `exploratory/bio-crypto/bio_sim` (`2.4 MB`)
- `exploratory/sym-opt/*.o`, `**/__pycache__/*.pyc`, `**/target/`

#### D. Recommended CI / Pre-Release Gate Command
Run before cutting any public git commit, release tarball, or `embed-source` firmware build:
```bash
rg -n --hidden --glob '!target/**' --glob '!.git/**' \
  '(/usr/local/google|/google/|andreser|jetski|ravenna\.andres\.systems|port\s*1046|-p\s*1046|-P\s*1046|BEGIN [A-Z0-9 ]*PRIVATE KEY|ssh-(rsa|ed25519))' .
```

---

## 5. Prioritized Pre-Launch Execution Order (For `bao.andres.systems` Public HN Launch)

1. **P0 — Unbreak Build & Close Remaining `CRITICAL`s (Same-Day):**
   - Fix `Aes128CtrDrbg::from_entropy` `Result` call sites in `bins/bao1x-httpd` (and switch `.fill(0)` -> `wipe_bytes()`).
   - Implement **`SH-01` + `SH-02`** (`MAX_CONCURRENT_LARGE_STREAMS = 4/8`, `10 s` hard transfer deadline + `16 KiB/s` min throughput, `16 KiB/tick` bulk encrypt budget, `Connection: close` + `Accept-Ranges: none` on `/src.tar.gz`).
   - Fix **`NET-01`** in `bao-sim-host`/`bao-server`/`bao1x-httpd` (TRNG-seeded `random_seed` on `TcpPool`).
   - Make **`OnDemandSniConfig`** fail closed when `allowed_domains.is_empty()` (**`F-04`/`F-09`**) and explicitly pin `allowed_domains = ["bao.andres.systems"]` in firmware.
2. **P1 — Close Remaining `HIGH`s Before HN Submission:**
   - Fix **`F-08`** (`SntpDriver::on_response` fail-closed on `None` cookie + reject Mode 5 Broadcast).
   - Fix **`NET-03`** (`SynReceived` cap/fast-reap in `TcpPool`) & **`F-12`** (`RRAM_SAFE_END = 0x603B_0000` in `bao_flash.py`).
   - Fix **`TLS-03`** (ticket expiry bypass + `allow_psk_ke = false` + `prev_ticket_key`), **`TLS-04`** (remove `acme-tls/1` cert disarm fallback in `handshake.rs:901`), and **`ALLOC-02`** (`mstatus.MIE` masking in `CappedSlabArena`).
   - Scrub **Section 4.2 A–C** (`crates/bao1x-p256-bio/src/lib.rs` first, then `tools/`/`docs/`/`exploratory/`, and remove checked-in host binaries) before making any git repository or full tarball public.
3. **P2 — Throughput & Polish:**
   - Wire `ghash_shoup22_1core` (`6.89 MB/s`) or dynamic `4× BIO H^4` (`27.35 MB/s`) for large `/src.tar.gz` responses; finish `DEP-01` stack watermark telemetry & `[0u8; 1024]` removal; close remaining `MEDIUM` items (`F-17..F-20`, `CRYPTO-04`, `USB-04`).
