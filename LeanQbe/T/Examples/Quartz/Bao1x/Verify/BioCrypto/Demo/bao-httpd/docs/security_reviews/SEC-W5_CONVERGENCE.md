# Wave-5 Final Security Convergence Re-Audit: Web, HTTP, Self-Hosting DoS, Secret/Path Leaks & OPT-1C Regressions (`SEC-W5`)

- **Date:** 2026-12-26
- **Mode:** Strictly read-only line-by-line source re-audit, adversarial state-machine verification across `bao-server`, `bao-sim-host`, `bao-traits`, and `bao1x-httpd`, and live locked test execution (**89/89 passing**: `26` `bao-server` + `7` `bao-sim-host::net_pool` + `14` `bao1x-httpd` lib + `10` `status-page` + `10` `http-core` + `7` `src-browser --features embed-source` with live `BAO_EXTRA_DENY_PATTERNS` + `15` `bao_flash.py`).
- **Baseline:** [`SEC-W4_CONVERGENCE.md`](SEC-W4_CONVERGENCE.md) (`SEC-W4`)

---

## Final Convergence Verdict

**STATUS: CONVERGED (0 CRITICAL / 0 HIGH / 0 significant MEDIUM)**

Web, HTTP, Self-Hosting DoS, and Secret & Path Leakage security for `bao-httpd` / `bao.andres.systems` has reached **full Wave-5 convergence**:
- **`SEC-W4-01` (`CRITICAL`) is COMPLETELY CLOSED.**
- **`SEC-W4-02` (`MEDIUM`) is COMPLETELY CLOSED.**
- **`OPT-1C`** (`AsyncX25519::ready_for_handshake()` deferral `< 85%` util + `32 KiB` bulk TX budget + 2-record bulk quantum + `is_listening()` fast path) introduces **ZERO slowloris, starvation, livelock, or DoS regressions**.
- All previously closed Wave-3/Wave-4 controls (`SEC-W3-02` zero leaks across `/src/*` + `/src.tar.gz` + `tools/bao_flash.py`, `SEC-W3-03` `6 KiB/s` / `35 s` large-stream bounds, `OPT-1.1`/`1.2`/`1.4`/`1.5`/`2.1`–`2.4`) remain intact and verified by passing locked tests.

Only non-blocking `LOW` / `INFO` residuals remain.

---

## 1. Wave-4 Open Finding Closure Verification

| ID | Wave-4 Sev | Wave-5 Verdict | Exact Line-by-Line Verification Evidence |
|---|---|---|---|
| **`SEC-W4-01`** *(Post-Handshake NST 1 B/ACK `SlotPhase::Active` Pinning & Missing `max_active_request_ms`)* | **CRITICAL** | **CLOSED** | **Layer 1 (Immediate Post-TLS Header Deadline):** In `crates/bao-server/src/lib.rs:1551-1558` (`drive_handshake`, `HandshakePoll::Complete`), `est.req_started_at_ms = Some(now_ms)` is armed immediately whenever `alpn != SelectedAlpn::AcmeTls1` (while `AcmeTls1` arms `est.pending_close_notify = true; est.tx_stream_started_at_ms = now_ms;`).<br>**Layer 2 (Enforced Even While `raw_tx` Stalls):** In `crates/bao-server/src/lib.rs:1637-1661` (`drive_established` Step 1), when `!flush_established_raw_tx(...)` (e.g., NST stalled in `raw_tx` on a 1 B/ACK or 0-window peer), both `check_small_stream_deadline` (line `1640`) AND `state.req_started_at_ms` against `adaptive_request_header_timeout_ms` (`3_000 ms` `< 50%` -> `1_000 ms` `>= 75%`, lines `1645-1659`) are enforced via `abort_established_rst(idx)`. When `raw_tx` is empty and NST sits in `smoltcp`'s TX ring, `drive_established` Step 5 (`lib.rs:1713-1735`) enforces the same adaptive deadline, and `evict_stalled_post_tls_headers` (`lib.rs:1096-1124`) evicts any NST-stalling slot at **`500 ms`** whenever utilization `>= 85%` (because `state.tx_stream.is_idle() == true`). Incoming `KeyUpdate`, `Ignored`, or 0-byte `AppData` records (`lib.rs:1842-1920`) never clear `req_started_at_ms`.<br>**Layer 3 (Non-Resettable `TcpPool` Active Cap):** `crates/bao-sim-host/src/net_pool.rs` adds `HygieneConfig::max_active_request_ms: u64 = 40_000` (`net_pool.rs:75, 96`) and `SocketSlot::active_since_ms: u64` (`net_pool.rs:291`), armed at EVERY transition into `SlotPhase::Active` (`recv_slot:643`, `mark_handshake_done:692`, `poll_hygiene:892`), cleared on every exit (`Listening`, `KeepAliveIdle`, `SynReceived`, `abort_for_rst`, `abort_and_relisten`, `recycle_emitted_rsts`), and unconditionally reaped in `poll_hygiene()` Pass 1 (`net_pool.rs:919-931`) via `abort_for_rst(idx)` (`any_pending_rst = true` preserved at line `968`).<br>**Tests:** `net_pool::tests::sec_w4_01_max_active_request_ms_and_is_listening_fast_path` (`net_pool.rs:1546-1616`) and `bao_server::tests::opt13b_backpressure_and_sec_w4_01_02_hard_deadlines` (`lib.rs:4438-4475`) both PASS. |
| **`SEC-W4-02`** *(`pending_close_notify` with `tx_free < 24` Unbounded `SlotPhase::Active` Pinning)* | **MEDIUM** | **CLOSED** | **All 5 `pending_close_notify = true` sites arm `tx_stream_started_at_ms = now_ms`:**<br>1. `drive_handshake` (`AcmeTls1`, `lib.rs:1551-1553`)<br>2. `drive_established` (`DecryptEvent::CloseNotify`, `lib.rs:1925-1928`)<br>3. `flush_established_stream` (`close_after == true` completion, `lib.rs:2241-2244` — also correctly re-arms for legitimate `6..35 s` large streams finishing right before `close_notify`, while still bounded overall by `max_active_request_ms = 40_000 ms`)<br>4. `begin_borrowed_prebaked_response` fast path (`lib.rs:2817-2822`)<br>5. `begin_dynamic_response_inner` fast path (`lib.rs:2919-2924`)<br>**Deadline enforced on every stalled path:** `check_small_stream_deadline` (`lib.rs:2075-2099`) checks `((!state.tx_stream.is_idle() && !state.tx_stream_is_large) || state.pending_close_notify) && now_ms.saturating_sub(state.tx_stream_started_at_ms) >= DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS` (`5_000 ms`) -> `abort_established_rst(idx)`. Invoked from `drive_established` Step 1 when `raw_tx` stalls (`lib.rs:1640`), `maybe_send_close_notify` when `has_raw` (`lib.rs:2287`), and `maybe_send_close_notify` when `tx_free < 24` (`lib.rs:2305-2308`). Once `tx_free >= 24`, the 24-byte `close_notify` fits atomically, TCP closes (`finish_and_close` / `sock.close()`), and `drop_established_slot(idx)` immediately zeroizes traffic keys.<br>**Test:** `bao_server::tests::opt13b_backpressure_and_sec_w4_01_02_hard_deadlines` (`lib.rs:4476-4497`) PASSES. |

---

## 2. `OPT-1C` Security, Slowloris & DoS Regression Audit

| `OPT-1C` Component | Files Audited | Verdict | Line-by-Line Verification |
|---|---|---|---|
| **`AsyncX25519::ready_for_handshake()` Deferral (`< 85%`) & Shedding (`>= 85%`)** | `crates/bao-traits/src/lib.rs:86-91`, `crates/bao-server/src/lib.rs:1267-1279`, `bins/bao1x-httpd/src/crypto.rs:901-949, 1063-1065` | **PASS (0 regressions)** | - **Zero-slot / zero-heap deferral:** Deferred connections remain `HttpsSlotState::Empty` (0 `HandshakeSlot`s, 0 heap) and have NOT called `mark_handshake_started(idx)` (`slot.handshake_started == false`).<br>- **All pre-CH bounds still apply:** Deferred sockets remain strictly capped by Pass 1c `max_pre_ch_slots = (num_sockets / 4).min(max_handshakes)` (`16` slots = `12.5%` on 128-slot pool, `config.rs:195-197`), Pass 1/2 pre-CH hard deadline (`750 ms` `< 75%` / `400 ms` `>= 75%`), Pass 3 `> 85%` LRU eviction (`>= 250 ms`), AND immediate fail-fast `shed_slot(idx)` wire RST at `utilization_pct() >= 85%` (`lib.rs:1273-1277`).<br>- **Zero livelock / starvation:** In `PkeEphemeralX25519::dispatch_next` (`bins/bao1x-httpd/src/crypto.rs:901-915`), whenever `pool_len == 0` (even when `allow_refill == false` inside `submit_x25519`/`poll_x25519`), a `PoolRefill` starts immediately, guaranteeing `ready_for_handshake()` recovers in **1 PKE op (~1.7 ms)**; below `PKE_LOW_POOL_WATERMARK` (4), it strictly alternates 1 `PoolRefill` with 1 queued `Handshake` DH. `Pass 4a` round-robin (`rr_cursor`, `lib.rs:849-874`) admits deferred connections fairly once ready. All TLS 1.3 handshakes in `tls-slim` are PFS-only (`psk_dhe_ke`), so gating on X25519 readiness is 100% exact.<br>- **Tests:** `bao_server::tests::opt13b_backpressure_and_sec_w4_01_02_hard_deadlines` (`lib.rs:4288-4432`) and `bao1x_httpd::crypto::tests::generate_ephemeral_is_nonblocking_and_alternates_refill_under_load` PASS. |
| **`32 KiB` Bulk TX Budget & 2-Record Bulk Quantum** | `crates/bao-server/src/config.rs:51-52`, `crates/bao-server/src/lib.rs:876-887, 2112-2265` | **PASS (0 regressions)** | - **Interactive isolation (`SH-02`) preserved:** Pass 4a (all handshakes, new requests, and `< 8 KiB` responses `/` & `/status`) completes in full BEFORE Pass 4b (`drive_large_stream_slot`) runs.<br>- **Bounded per-tick latency & fairness:** Each bulk slot has `HTTPS_TX_BUF = 4..8 KiB`, so emitting up to 2 TLS records (`bulk_records_emitted >= 2`, `lib.rs:2257-2263`) caps any single stream to `<= 8 KiB`/tick while sharing the `32 KiB` aggregate budget via rotating `bulk_rr_cursor`. Under `OPT-1C` Shoup GHASH (~4+ MB/s on Baochip-1x), `32 KiB` takes `< 8 ms` worst case, well below watchdog and timeout thresholds.<br>- **Slow-reader checks never starved by budget exhaustion:** `check_large_stream_slow_reader` (`lib.rs:2126-2128`) executes **before** `if **budget == 0 { return false; }` (`lib.rs:2135`), and Pass 4b iterates all `n_https` slots even after `bulk_budget == 0`, so slow readers are always reaped on schedule.<br>- **Overflow/OOB safety:** Uses `saturating_add`/`saturating_sub`/`.min(**budget)`, and `scrub_ifram0_shoup_table()` is invoked on warm reboot (`bins/bao1x-httpd/src/main.rs:259`). |
| **`TcpPool::is_listening()` Fast-Path Skip** | `crates/bao-sim-host/src/net_pool.rs:500-503`, `crates/bao-server/src/lib.rs:851-855` | **PASS (0 regressions)** | Skips `step_https_slot` only when `HttpsSlotState::Empty && pool_slot.phase == SlotPhase::Listening` — strictly identical to `step_https_slot`'s own early return (`lib.rs:1222-1225`). Whenever ingress completes a 3-way handshake, `poll_ingress` returns `https_state_changed == true` (`lib.rs:702, 790`), immediately running `poll_hygiene` (`lib.rs:811-812`) to transition `Listening -> Handshaking` before Pass 4a. |

---

## 3. Non-Blocking Residuals (`LOW` / `INFO` Only)

No `CRITICAL`, `HIGH`, or `MEDIUM` findings remain open. The following non-blocking items are documented for completeness:

- **`SEC-W4-03` (`LOW`, carried over):** `crates/bao-sim-host/src/net_pool.rs:1001-1032` Pass 1c does not guard `effective_max_pre_ch_slots` with `if hyg.pre_clienthello_timeout_ms > 0`. Zero impact on current builds (`DEFAULT_MAX_HTTP_CONNS = 8 < 16`; `bao1x-httpd` uses `0` or `8`).
- **`SEC-W3-04`..`08` (`LOW`/`INFO`, carried over):** Unchanged non-blocking items from Wave-3 (`F-18` `Connection: keep-alive` header on `> 3 KiB` static assets when client sends `Connection: close`; unused `bao1x-outbound`; workspace-only files outside `/src/` allowlist; `max_bulk_tx_bytes_per_tick == 0` config guard; optional CSP directives).
- **`SEC-W5-I1` (`INFO`, new observation):** `SharedCrypto` (`crates/bao-server/src/lib.rs:3208-3232`) does not forward `AsyncX25519::ready_for_handshake(&self)` (falls back to default `queue_depth() < queue_capacity()`). Zero impact on `bao1x-httpd`, which calls `poll_step_with_app` directly with `PkeEphemeralX25519`; only relevant if a future caller passes a custom `ready_for_handshake()` backend through `poll_step_unified`.
- **`SEC-W5-I2` (`INFO`, new observation):** When an HTTP/1.1 client pipelines two requests inside a single TLS record and the first completes as `keep-alive`, `mark_keepalive_idle` transitions `slot.phase` to `KeepAliveIdle` while the second pipelined request sits in `state.rx_http`. Because `KeepAliveIdle` is strictly *more* evictable than `Active` (and `req_started_at_ms` + `check_small_stream_deadline` / `check_large_stream_slow_reader` all remain enforced), this creates zero DoS or security regression.

---

## 4. Live Test & Verification Log

| Suite / Check | Command | Result |
|---|---|---|
| `bao-server` (unit + loopback E2E, incl. `opt13b_backpressure_and_sec_w4_01_02_hard_deadlines`) | `cargo test --locked --manifest-path crates/bao-server/Cargo.toml` | **26/26 PASS** (`9` unit + `17` E2E) |
| `bao-sim-host` (`net_pool`, incl. `sec_w4_01_max_active_request_ms_and_is_listening_fast_path`) | `cargo test --locked --manifest-path crates/bao-sim-host/Cargo.toml net_pool` | **7/7 PASS** |
| `bao1x-httpd` host lib (incl. `PkeEphemeralX25519` `OPT-1.3b` refill/ready tests) | `cargo test --locked --manifest-path bins/bao1x-httpd/Cargo.toml --lib --target x86_64-unknown-linux-gnu` | **14/14 PASS** |
| `status-page` (unit + zero-alloc) | `cargo test --locked --manifest-path crates/status-page/Cargo.toml` | **10/10 PASS** (`9` integration + `1` zero-alloc) |
| `http-core` | `cargo test --locked --manifest-path crates/http-core/Cargo.toml` | **10/10 PASS** |
| `src-browser` (`--features embed-source` + live `BAO_EXTRA_DENY_PATTERNS`) | `BAO_EXTRA_DENY_PATTERNS="ravenna,bao@,andreser,jetski,gemini,/usr/local/google" cargo test --locked --manifest-path crates/src-browser/Cargo.toml --features embed-source` | **7/7 PASS** (`0` leaks) |
| `tools/bao_flash.py` safety interlocks & parity | `python3 -m unittest discover -s tools/ravenna-deploy -p "test_bao_flash.py"` + `diff -u tools/bao_flash.py tools/ravenna-deploy/bao_flash.py` | **15/15 PASS** (byte-identical) |
| **TOTAL** | All 7 suites | **89/89 PASS** |
