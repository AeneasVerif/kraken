# XAUD-02-R4 — Wave-4 Final Convergence Audit: ACME / PKI / SNTP / Trust-Chain / Vault

- **Auditor**: XAUD-02-R4 (Cross-Boundary Crypto & Trust-Chain Final Convergence Auditor)
- **Date**: 2026-12-26
- **Baseline**: [XAUD-02-R3_ACME_PKI_VAULT.md](./XAUD-02-R3_ACME_PKI_VAULT.md) (Wave-3: 0 CRITICAL / 1 HIGH / 2 MEDIUM / 1 LOW)
- **Scope (Strictly Read-Only)**:
  - `crates/bao1x-acme-net/src/{lib,tls_client,sni_guard}.rs`, `tests/e2e_mock_ca_and_guard.rs`
  - `crates/acme-min/src/{sntp,client,alpn01,renew}.rs`
  - `crates/bao1x-boot-rt/src/timer.rs` & `crates/bao-sim-host/src/lib.rs`
  - `bins/bao1x-httpd/src/{main,nv,key_persist,cert}.rs`
  - Cross-boundary consumers: `crates/bao-server/src/{lib,acme_sntp,cert}.rs`, `tests/loopback_e2e.rs`
- **Trusted References**: Google BoringSSL (`pki/verify_certificate_chain.cc:166-175`, `ssl/ssl_session.cc:480-493`, `crypto/mem.cc:307-317`), RFC 8555 (ACME v2), RFC 8737 (TLS-ALPN-01), RFC 5280 (X.509), RFC 4330 (SNTP v4), Baochip-1x Silicon Errata (`BLEP-001`..`007`, no `wfi`, tear-free RV32IMAC timers, CDC settle).

---

## Convergence Verdict: **CONVERGED (0 CRITICAL / 0 HIGH / 0 significant MEDIUM)**

| Severity | Wave-1 | Wave-2 | Wave-3 | Wave-4 Remaining | Finding IDs |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **CRITICAL** | 0 | 0 | 0 | **0** | — |
| **HIGH** | 5 | 2 | 1 | **0** | — |
| **MEDIUM** | 5 | 3 | 2 | **0** | — |
| **LOW** | 2 | 1 | 1 | **0** | — |
| **INFO** | — | — | — | **2** | `XAUD-02-R4-I01`, `XAUD-02-R4-I02` |

**ACME / PKI / SNTP / Trust-Chain / Vault has reached CONVERGED (0 CRITICAL / 0 HIGH / 0 significant MEDIUM).** All four Wave-3 findings (`XAUD-02-R3-01`..`04`) are cleanly resolved with targeted regression tests passing, and the new `OPT-2.5` 10 Hz idle-ACME gate in `crates/bao1x-acme-net/src/lib.rs` preserves zero missed ACME renewals, zero missed SNTP resyncs, zero dropped inbound frames, and zero missed outbound packets on `bao1x-httpd`.

---

## Wave-3 Fix Verification Matrix

| Wave-3 ID | Sev | Status | Verification Evidence |
| :--- | :---: | :---: | :--- |
| `XAUD-02-R3-01` | HIGH | **RESOLVED** | `AcmeNetConfig::new` (`crates/bao1x-acme-net/src/lib.rs:214-215`) now defaults to `require_sntp_before_tls: true` and `sntp_initial_wait_ms: SNTP_INITIAL_WAIT_MS` (`12_000 ms`, `lib.rs:92`). `bins/bao1x-httpd/src/main.rs:1009-1010` explicitly sets `acme_cfg.require_sntp_before_tls = true` and `acme_cfg.sntp_initial_wait_ms = 12_000`. All three outbound TLS entry points (`start_http_request` at `lib.rs:745-750`, `begin_http_tcp` at `lib.rs:1444-1450`, and `drive_server` at `lib.rs:1184-1190, 1220-1227`) fail closed with `AcmeNetError::ClockUnsynced` whenever wall-clock time is unsynced, matching BoringSSL's strict `VerifyTimeValidity` (`pki/verify_certificate_chain.cc:166-175`). With default `timeout_ms = 10_000` (`per_peer_sntp_timeout_ms(true) = 5_000 ms`), 2-server failover (`5_000 ms` Peer 1 timeout + Peer 2 reply) and Peer-2-dead degradation (`~50 ms` Peer 1 reply + `10_000 ms` Peer 2 timeout = `~10_050 ms`) complete inside `12_000 ms`. Verified by `xaud02_r2_02_sntp_runs_before_outbound_acme_tls_and_require_sntp_flag` (`e2e_mock_ca_and_guard.rs:2318-2388`). |
| `XAUD-02-R3-02` | MED | **RESOLVED** | `bins/bao1x-httpd/src/main.rs:916-920` now passes `(nb, na) = (1u64, 1u64)` to `server.install_cert_chain(vec![cert_der], nb, na, None)` under `acme-staging` / `acme-prod`. `BaoWebServer::install_cert_chain` (`crates/bao-server/src/lib.rs:257-262`) takes the `else` branch (bypassing the `(0, 0)` DER auto-parse sentinel), storing `Some((1, 1))` in `CertStore`. Consequently: (1) `RenewalScheduler::should_renew` (`crates/acme-min/src/renew.rs:59-98`) waits cleanly for `clock.unix_time_secs().is_some()` and retries automatically with `60 s..6 h` exponential backoff until a real CA certificate is installed; (2) `drive_server` (`lib.rs:1027-1029`) ignores `not_before = 1 < MIN_SANE_UNIX_SECS`; (3) `LiveTelemetryState::refresh_1hz` (`main.rs:1099-1102`) reports `cert_days_remaining = None`. Verified by `xaud02_r3_02_boot_cert_1_1_validity_bypasses_autoparse_and_retries_acme` (`crates/bao-server/tests/loopback_e2e.rs:1931-1998`). |
| `XAUD-02-R3-03` | MED | **RESOLVED** | `TickTimer::set_unix_time_secs(0)` (`crates/bao1x-boot-rt/src/timer.rs:214-221`), `ManualClock::set_unix_time_secs(0)` (`crates/bao-sim-host/src/lib.rs:70-76`), and `HostClock::set_unix_time_secs(0)` (`crates/bao-sim-host/src/lib.rs:121-129`) all explicitly clear `unix_sync = None` / `unix_offset_secs = None`, so elapsed monotonic ticks never synthesize `Some(1..3599)`. Defense-in-depth filters `.filter(\|&s\| s >= 3600).unwrap_or(0)` / `.is_none()` are also enforced at `crates/bao-server/src/lib.rs:847` (protecting `tls-slim` `now_unix_secs == 0` session ticket guard, matching BoringSSL `ssl/ssl_session.cc:480-493`) and `crates/acme-min/src/client.rs:562, 788` (protecting plain-HTTP date bootstrap and `build_alpn01_cert_tbs` at `alpn01.rs:41-51`). Verified by `set_unix_time_secs_zero_clears_sync_even_after_time_advances` (`timer.rs:246-258`) and `host_clock_set_unix_zero_clears_sync_even_after_time_advances` (`bao-sim-host/src/lib.rs:148-161`). |
| `XAUD-02-R3-04` | LOW | **RESOLVED** | `init_acme_account_signer` (`bins/bao1x-httpd/src/main.rs:786-823`) now returns `Result<(&'static mut AcmeAccountSigner<2>, LeafKeyOrigin), ()>`. `BaoWebServer::clear_acme_account` (`crates/bao-server/src/lib.rs:380-382`) -> `AcmeDriver::clear_account_url` (`crates/bao-server/src/acme_sntp.rs:101-106`) clears both `self.account_url` and `cfg.account_url`. `httpd_main` (`bins/bao1x-httpd/src/main.rs:1618-1623`) calls `server.clear_acme_account()` whenever `acct_origin != LeafKeyOrigin::LoadedFromRram` right after `install_boot_cert` (`load_from_nv`) and before `set_acme_config`, forcing fresh `NewAccount` registration (RFC 8555 §7.3) and persisting the new `kid` URL on renewal. Verified by `xaud02_r3_04_clear_acme_account_drops_stale_persisted_kid` (`crates/bao-server/tests/loopback_e2e.rs:2001-2037`). |

---

## `OPT-2.5` 10 Hz Idle-ACME Gate Verification (`crates/bao1x-acme-net/src/lib.rs`)

Line-by-line inspection of `IDLE_POLL_INTERVAL_MS` (`lib.rs:99`), `is_idle()` (`lib.rs:704-714`), `poll_step()` (`lib.rs:911-967`), `drive_server()` (`lib.rs:975-1265`), `poll_smoltcp()` (`lib.rs:1415-1432`), `BorrowedNetDevice::receive()` (`lib.rs:2142-2160`), and `run_event_loop_acme()` (`bins/bao1x-httpd/src/main.rs:1257-1385`) confirms all four invariants:

1. **Zero Missed ACME Renewals**:
   - Even when completely idle (`is_idle() == true`, `last_idle_poll_ms == Some(prev)`), `drive_server` executes its full path every `IDLE_POLL_INTERVAL_MS = 100 ms` (10 Hz). Any scheduled `RenewalScheduler::should_renew` trigger (60-day threshold, `(1, 1)` boot-cert retry after 60 s..6 h backoff, or externally triggered `trigger_acme_renewal()`) runs within `<= 100 ms` and immediately transitions `is_idle()` to `false` (`tcp_job` or `deferred_https_req`).
   - During active ACME order/challenge polling (`AcmeDriverEvent::WaitUntilMs(wake)`), `next_acme_wake_ms = Some(wake)` (`lib.rs:1258-1261`) bypasses the idle gate the exact millisecond `now_ms >= wake` (`lib.rs:1013`), achieving `0 ms` jitter past `Retry-After`.
   - `AcmeDriverEvent::PendingCrypto` (async P-256 BIO signing) and `made_progress == true` never arm the idle gate (`lib.rs:1250-1255`), preserving `0 ms` latency across all handshake/signing steps.
2. **Zero Missed SNTP Resyncs**:
   - Periodic 6-hour / retry-interval `server.poll_sntp_request(clock, sym)` (`lib.rs:1034`) runs every `<= 100 ms` when idle, immediately setting `sntp_job = Some(...)` (`is_idle() == false`) and driving UDP/123 at full speed.
   - Untrusted-clock resync (`on_untrusted_tls_time_error`, `lib.rs:617, 622`) sets `allow_sntp_resync = true` and `last_idle_poll_ms = None`, and `is_idle()` explicitly requires `!self.allow_sntp_resync` (`lib.rs:708`) and `self.deferred_https_req.is_none()` (`lib.rs:707`), preventing the idle gate from ever engaging during initial SNTP wait or TLS-time-error resync.
3. **Zero Dropped Inbound Frames & Immediate On-Demand SNI Wake**:
   - Inside the idle fast-path (`lib.rs:1008-1022`), `net.recv_frame(&mut self.rx_buf[..])` performs an O(1) non-blocking dequeue. Any valid frame (`1..=MAX_FRAME_LEN`) is staged in `self.prefetched_rx_len = Some(len)`, falls through immediately (`0 ms` wake), and is guaranteed to be consumed without copy by `poll_smoltcp` -> `BorrowedNetDevice::receive` (`lib.rs:1425, 2143-2146`) before any `rx_buf` reuse.
   - `on_incoming_client_hello`, `on_incoming_client_hello_record`, and `sni_guard_mut` (`lib.rs:651-699`) all set `sni_candidate_pending = true` and `last_idle_poll_ms = None`, and `is_idle()` checks `!self.sni_candidate_pending && active_probe().is_none()` (`lib.rs:709-713`). `OnDemandSniGuard` holds a single `pending_candidate: Option<String>` slot (`sni_guard.rs:170`), which is only cleared when `tcp_job.is_none()` (`lib.rs:927-934`).
4. **Zero Missed Outbound Packets**:
   - While any outbound DNS, SNTP, TCP/TLS/HTTP, or self-check job is active, `is_idle()` is `false`, so `poll_step` executes BOTH `poll_smoltcp` passes (`lib.rs:951, 962`) every tick.
   - When an outbound HTTP exchange completes (`lib.rs:1848-1853`), `out.made_progress = true` ensures Step 4 flushes the TCP `FIN` immediately on the same tick and prevents the idle gate from arming until a subsequent tick finishes with zero progress. Even if a closing socket later needs a `FIN` retransmit, `smoltcp` runs at 10 Hz (`100 ms` <= TCP RTO) and wakes at `0 ms` on any peer `FIN`/`ACK`.
   - In `bins/bao1x-httpd/src/main.rs:1297-1310`, `flush_transport_tx(demux.inner_mut())` runs immediately when `acme_step.made_progress` is `true` AND runs unconditionally at line 1297 on the very next microsecond-scale loop iteration.
   - Verified by `acme_runner_idle_gate_10hz_and_immediate_rx_and_sni_wake` (`crates/bao1x-acme-net/src/lib.rs:2638-2812`).

---

## Informational Notes (`INFO`, Non-Blocking)

### `XAUD-02-R4-I01` [INFO] — `poll_smoltcp` Only Tracks `PollResult::SocketStateChanged`, Not Raw `BorrowedTx::consume` Transmissions
- **Location**: `crates/bao1x-acme-net/src/lib.rs:1415-1432, 2118-2129`; `bins/bao1x-httpd/src/main.rs:1297-1310`
- **BoringSSL / Architecture Note**: `smoltcp::iface::Interface::poll` can emit an outbound frame (e.g., ARP request, DNS/TCP retransmit, or pure ACK/FIN) via `BorrowedTx::consume` while returning `PollResult::None`. On `bao1x-httpd`, `run_event_loop_acme` is a non-sleeping busy-poll loop that unconditionally invokes `flush_transport_tx(demux.inner_mut())` at `main.rs:1297` on the very next iteration (microseconds later), so zero outbound packets are missed or delayed.
- **Optional Future Hardening**: If a future caller ever gates `flush_tx()` solely on `acme_step.made_progress` before entering a long sleep, adding a `tx_sent: bool` flag inside `BorrowedNetDevice` / `BorrowedTx` and OR-ing it into `poll_smoltcp`'s return value would make `made_progress` exact for all wire transmissions.

### `XAUD-02-R4-I02` [INFO] — Peer-1 Slow-Reply + Peer-2 Dead Corner Case Slightly Exceeds `12_000 ms` (Fail-Closed, Self-Healing)
- **Location**: `crates/bao1x-acme-net/src/lib.rs:92, 845-853`
- **Note**: With default `timeout_ms = 10_000` and `SNTP_INITIAL_WAIT_MS = 12_000`, if Peer 1 succeeds only on its 3rd UDP retransmit (`>= 2_050 ms`) AND Peer 2 is completely unreachable (`per_peer_sntp_timeout_ms(false) = 10_000 ms`), Peer 2's timeout finishes at `>= 12_050 ms > 12_000 ms`. This fails closed cleanly with `ClockUnsynced` (no fallback or MITM window), SNTP still completes ~50 ms later setting the clock, and `RenewalScheduler` retries automatically 60 s later with the clock already synced. If desired in a future cleanup, capping `per_peer_sntp_timeout_ms` to `5_000 ms` per peer when `first_sample.is_some()` guarantees worst-case 2-peer quorum + degradation finishes in `<= 10_000 ms < 12_000 ms`.

---

## Verified Unchanged Controls & Test Execution Summary

- **Zeroization & Reboot Scrub** (BoringSSL `crypto/mem.cc:307-317` equivalence): All P-256 secret scalars, `BKV1` buffers, DRBG/hedge/TCP/TLS seeds in `bins/bao1x-httpd/src/{key_persist.rs,main.rs}` use `Zeroizing` / `wipe_bytes` (`zeroize` + `compiler_fence(SeqCst)`); `scrub_crypto_state_for_reboot` (`main.rs:224-309`) drops heap-owning `SERVER_STORAGE`/`ACME_RUNNER_STORAGE`, volatile-wipes `.bss` crypto slots, halts BIO with 4x `SFR_CFGINFO` CDC settle reads + `fence iorw, iorw`, zeros BIO SRAM, and executes `0x5A` + `0xA5` `SCE_RESETRAM` with bounded `RAMCLR` polling.
- **RRAM Namespace Isolation & Silicon Errata**: `NoOpCountersNvStore` (`bins/bao1x-httpd/src/nv.rs:76-80`) enforces `CertBundle = 6144`, `AcmeAccount = 2048` with `PRD1`/`STG1`/`DMO1` tag isolation; `crates/bao1x-boot-rt/src/timer.rs` uses tear-free 64-bit `TIME1`/`TIME0` and `cycleh`/`cycle` read loops and zero `wfi` instructions.
- **Automated Test Verification (Read-Only Execution)**:
  - `acme-min --lib`: **16/16 passed**
  - `bao1x-boot-rt --lib`: **12/12 passed** (incl. `set_unix_time_secs_zero_clears_sync_even_after_time_advances`)
  - `bao-sim-host --lib`: **20/20 passed** (incl. `manual_clock_set_unix_zero_clears_sync`, `host_clock_set_unix_zero_clears_sync_even_after_time_advances`)
  - `bao1x-acme-net --lib` (`OPT-2.5` idle gate): **1/1 passed** (`acme_runner_idle_gate_10hz_and_immediate_rx_and_sni_wake`)
  - `bao-server --test loopback_e2e` (`XAUD-02-R3-02/04`): **2/2 passed**
  - `bao1x-acme-net --test e2e_mock_ca_and_guard` (`XAUD-02-R2/R3`): **4/4 passed**
  - `bao1x-httpd --lib` (`nv`, `key_persist`, `cert`, `crypto`): **14/14 passed**
