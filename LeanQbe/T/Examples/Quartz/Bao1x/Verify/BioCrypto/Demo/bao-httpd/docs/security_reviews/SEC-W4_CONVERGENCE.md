# Wave-4 Security Convergence Re-Audit: Web, HTTP, Self-Hosting DoS, Secret/Path Leaks & OPT-1.x/2.x Regressions (`SEC-W4`)

- **Date:** 2026-12-26
- **Mode:** Strictly read-only line-by-line source re-audit, live locked test execution (`58` Rust tests across `bao-server`, `bao-sim-host`, `status-page`, `http-core`, `src-browser --features embed-source` + `15` Python tests for `bao_flash.py` = `73/73` passing), byte-level leak scan across all `247` baked `/src/*` routes and `/src.tar.gz` (including live `BAO_EXTRA_DENY_PATTERNS` verification), and DoS state-machine / capacity modeling.
- **Baseline:** [`SEC-W3_WEB_SELFHOST_LEAKS.md`](SEC-W3_WEB_SELFHOST_LEAKS.md) (`SEC-W3`)

---

## Convergence Verdict

**STATUS: NOT CONVERGED** — **1 CRITICAL / 0 HIGH / 1 MEDIUM** (+ 1 new `LOW`, plus carried-over `LOW`/`INFO` residuals) remain open before public `bao.andres.systems` launch.

### Executive Summary

- **`SEC-W3-02` (`HIGH`) is CLOSED:** All `join_parts(...)` personal/edge-host/SSH-port/corp-path literals have been completely purged from `crates/src-browser/{build.rs,src/lib.rs}`, `tools/bao_flash.py` has been promoted out of `tools/ravenna-deploy/` (`15/15` tests pass, `RRAM_SAFE_END = 0x603B_0000` intact), and `BAO_EXTRA_DENY_PATTERNS` build-time filtering is live and verified with **0 leaks** across all `247` baked `/src/*` routes and `/src.tar.gz`.
- **`SEC-W3-03` (`MEDIUM`) is CLOSED:** `DEFAULT_LARGE_STREAM_MIN_BPS` was raised `3×` (`2 KiB/s -> 6 KiB/s`), `DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS` tightened (`60 s -> 35 s`), and all `config.rs` doc comments are now synchronized.
- **`OPT-1.1` / `1.2` / `1.4` / `1.5` / `2.1` (+ `2.2`/`2.3`/`2.4`) introduce ZERO security or DoS regressions** across `crates/src-browser/`, `crates/bao-server/`, `crates/bao-sim-host/src/net_pool.rs`, `crates/status-page/`, and `crates/http-core/` (strictly strengthening slowloris, shedding, and TX-backpressure defenses).
- **HOWEVER, `SEC-W3-01` (`CRITICAL`) is only PARTIALLY CLOSED:** Lowering `LARGE_STREAM_THRESHOLD` to `8 KiB` and adding a `5 s` hard deadline (`check_small_stream_deadline`) closes slow-reader pinning while `state.tx_stream` is non-idle, **but `TcpPool` still lacks `max_active_request_ms`** AND two `SlotPhase::Active` windows where `tx_stream.is_idle() == true` remain exploitable:
  1. **`SEC-W4-01` (`CRITICAL`) — Post-Handshake `NewSessionTicket` 1-Byte-ACK Pinning of `SlotPhase::Active` (9.5-Minute Full-Pool Blackhole):** Completing a TLS 1.3 handshake places the slot in `SlotPhase::Active` (`net_pool.rs:675`), leaves `req_started_at_ms = None`, leaves `tx_stream = TxStream::Idle`, and queues a `127 B` `NewSessionTicket` (`lib.rs:1533-1537`, enabled at boot in `bins/bao1x-httpd/src/main.rs:924`). An attacker sending **0 HTTP bytes** and ACKing `1 B / 4.5 s` pins each slot in un-evictable `SlotPhase::Active` for **`571.5 s` (`9.5 minutes`)** — blackholing **100% of all 128 HTTPS slots indefinitely** at just **`0.22 HS/s`** (`~1.5 KB/s`).
  2. **`SEC-W4-02` (`MEDIUM`) — `pending_close_notify` (`tx_free < 24`) Unbounded `SlotPhase::Active` Pinning:** When a `< 8 KiB` `Connection: close` response fits into `HTTPS_TX_BUF` leaving `< 24 B` free (verified on real baked routes `src_route_171.http` = `8,155 B` and `src_route_119.http` = `8,151 B`), `tx_stream` becomes `Idle` while `pending_close_notify = true` and `slot.phase` remains `Active`, bypassing `check_small_stream_deadline` for up to `108 s` (`24 × 4.5 s`).

Both remaining findings require only a ~15-line surgical fix + unit test to reach **CONVERGED (0 CRITICAL / 0 HIGH / 0 significant MEDIUM)**.

---

## 1. Wave-3 Finding Verification Matrix

| ID | Wave-3 Sev | Wave-4 Verdict | Exact Verification Evidence |
|---|---|---|---|
| **`SEC-W3-01`** | **CRITICAL** | **PARTIAL -> `SEC-W4-01` (`CRITICAL`) + `SEC-W4-02` (`MEDIUM`)** | `LARGE_STREAM_THRESHOLD = 8 * 1024` (`crates/bao-server/src/config.rs:39`) now governs all `39` baked routes `>= 8 KiB` (`0` routes remain in `[8 KiB, 16 KiB)` outside Pass 4b). `DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS = 5_000` (`config.rs:42`) + `check_small_stream_deadline` (`crates/bao-server/src/lib.rs:1630, 2044-2068, 2097`) armed on all `TxStream` entry points (`lib.rs:2661, 2674, 2712, 2796, 2899`) + unit test `opt12_adaptive_header_timeout_and_sec_w3_01_small_stream_5s_deadline` pass. **Still open:** `net_pool.rs` omitted `max_active_request_ms`, and `SlotPhase::Active` with `tx_stream == Idle` can be pinned for **`9.5 min`** via post-handshake `NewSessionTicket` 1-byte ACKs (`SEC-W4-01`) or up to **`108 s`** via stalled `pending_close_notify` (`SEC-W4-02`). |
| **`SEC-W3-02`** | **HIGH** | **CLOSED** | All personal/edge-host/SSH-port/corp-path `join_parts(...)` patterns deleted from `crates/src-browser/build.rs:92-128` and `crates/src-browser/src/lib.rs:954-1009`. Generic markers (`BEGIN PRIVATE KEY`, `AKIA`, `ghp_`, `xoxb-`, `ssh-ed25519 `, `ssh-rsa `, `/home/`, `/Users/`, `C:\Users\`) retained via `concat!`, plus `BAO_EXTRA_DENY_PATTERNS` (`cargo:rerun-if-env-changed=BAO_EXTRA_DENY_PATTERNS`). `tools/bao_flash.py` moved cleanly out of `tools/ravenna-deploy/` (`diff` confirms byte-identical to `F-12`-hardened version; `RRAM_SAFE_END = 0x603B_0000`; `15/15` Python tests pass; referenced at `build.rs:244`). Live `BAO_EXTRA_DENY_PATTERNS="ravenna,bao@,andreser,jetski,gemini,/usr/local/google"` run of `src-browser --features embed-source` (`7/7` tests) + workspace allowlist grep confirmed **0 leaks** across all `247` routes and `/src.tar.gz`. |
| **`SEC-W3-03`** | **MEDIUM** | **CLOSED** | `DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS = 35_000` (`config.rs:46`), `DEFAULT_LARGE_STREAM_MIN_BPS = 6 * 1024` (`config.rs:48`), `DEFAULT_LARGE_STREAM_GRACE_MS = 3_000` (`config.rs:50`), and field doc comments (`config.rs:119-128`) are all synchronized. `6 KiB/s` / `35 s` triples attacker bandwidth cost (`~49 KiB/s` across 8 slots) while preserving `/src.tar.gz` (`705.2 KiB`) usability on `~200 kbps` mobile links (`28.2 s < 35 s`), and `/` + `/status` remain completely isolated. |

---

## 2. OPT-1.1 / 1.2 / 1.4 / 1.5 / 2.1 (+ 2.2 / 2.3 / 2.4) Security & DoS Regression Audit

| Optimization | Files Audited | Verdict | Line-by-Line Verification |
|---|---|---|---|
| **`OPT-1.1`** *(Zero-`HandshakeSlot` pre-CH gating, garbage wire RST, stalled-HS eviction, `750 ms -> 400 ms` pre-CH timeout, 25% `max_pre_ch_slots` cap)* | `crates/bao-server/src/{lib.rs,conn.rs,config.rs}`, `crates/bao-sim-host/src/net_pool.rs` | **PASS (0 regressions)** *(1 minor `LOW`: `SEC-W4-03`)* | `step_https_slot` (`lib.rs:1217-1306`) peeks 5-byte TLS record header before allocating any `HandshakeSlot`, rejects `hdr[0] != CT_HANDSHAKE || hdr[1] != 0x03` immediately with `abort_for_rst(idx)`, defers classic `< rx_cap` partial ClientHellos until `rx_q >= 5 + rec_len`, and requires `rx_q >= min(1024, rx_cap)` for `> 2 KiB` PQ ClientHellos. Pre-admission X25519 queue check (`lib.rs:1266-1274`) avoids burning keygen when saturated. `try_evict_stalled_handshake` (`lib.rs:1124-1183`) cancels BIO jobs before freeing/resetting stalled (`>= 250 ms`) slots. Pass 1c (`net_pool.rs:975-1004`), Pass 2 (`1029-1049`), and Pass 3 (`1111-1123`) bound pre-CH occupancy cleanly. Unit tests `opt11_pre_ch_slowloris_deferral_garbage_rst_and_stalled_eviction` and `opt11_pre_clienthello_hygiene_and_opt15_wire_rst_emission` pass. *(Note vs BoringSSL: `hdr[0] != 0x16 || hdr[1] != 0x03` emits TCP RST instead of a plaintext TLS `unexpected_message`/`protocol_version` alert; intentional public-internet DoS hardening; `tls-slim` BoGo conformance unaffected.)* |
| **`OPT-1.2`** *(Adaptive `3 s -> 1 s` post-TLS header timeout & `>= 85%` `500 ms` partial-header eviction)* | `crates/bao-server/src/{config.rs,lib.rs}` | **PASS (0 regressions)** *(does not cover 0-byte post-TLS NST pin -> `SEC-W4-01`)* | `adaptive_request_header_timeout_ms` (`config.rs:175-189`) is overflow-safe and clamps cleanly at `start`/`full`. `evict_stalled_post_tls_headers` (`lib.rs:1091-1119`) terminates cleanly in `<= n_https` iterations because `abort_established_rst` sets `pending_rst = true`, which `active_conns()` excludes (`net_pool.rs:1175`), monotonically lowering `utilization_pct()`. `EstablishedConn` traffic keys are zeroized immediately on drop. |
| **`OPT-1.4`** *(`DirectDemuxDevice` & `DirectNetDevice` `tx_ready()` backpressure)* | `crates/bao-server/src/{demux.rs,lib.rs}` | **PASS (0 regressions)** | Both `DirectDemuxDevice::transmit()` (`demux.rs:249-258`) and `DirectNetDevice::transmit()` (`demux.rs:329-338`) return `None` when `!net.tx_ready()`, preventing `smoltcp` from silently advancing TCP sequences into a full USB-NCM ring. `DemuxTxToken::consume` clamps `len.min(MAX_FRAME_LEN)` (zero OOB panic). `DirectNetDevice::receive` bounds RX work to `MAX_RX_FRAMES_PER_STEP = 32` and safely discards `len == 0 || len > MAX_FRAME_LEN` while decrementing `rx_remaining` (zero livelock). Unit test `opt14_tx_ready_backpressure_and_opt21_burst_caps` passes. |
| **`OPT-1.5`** *(Fail-fast wire `RST` via `abort_for_rst()` & `1,000 ms -> 200 ms` `Closing` recycle)* | `crates/bao-sim-host/src/net_pool.rs`, `crates/bao-server/src/lib.rs` | **PASS (0 regressions)** | `abort_for_rst()` (`net_pool.rs:723-735`) sets `pending_rst = true` and `has_pending_rst = true`; `poll_egress_burst()` emits wire RSTs and immediately calls `recycle_emitted_rsts()` (`net_pool.rs:582-605`) to re-arm `Listen`. `poll_hygiene` Pass 1 (`net_pool.rs:790-797`) enforces a `closing_timeout_ms` safety net so wedged ARP/TX can never strand a `pending_rst` slot. `reconcile_https_slots` (`lib.rs:1043`) and `reconcile_http_slots` (`lib.rs:1079`) both check `pool_slot.is_pending_rst()`, immediately cancelling BIO jobs and scrubbing `EstablishedState` keys. |
| **`OPT-2.1` + `2.2` / `2.3` / `2.4`** *(`ack_delay(None)`, `max_burst_size=Some(4)`, `poll_egress_burst(..., 4)`, 1-MSS `/` HTML, 1-ms gated hygiene + `DirectNetDevice`)* | `crates/bao-sim-host/src/net_pool.rs`, `crates/bao-server/src/{lib.rs,demux.rs}`, `crates/status-page/src/*`, `crates/http-core/src/*` | **PASS (0 regressions)** | `set_ack_delay(None)` (`net_pool.rs:435`) does not introduce 1:1 ACK amplification because `poll_ingress` drains up to 32 frames before `poll_egress_burst` emits 1 cumulative ACK per socket. `max_burst_size = Some(4)` + `poll_egress_burst(..., 4)` bounds per-tick egress cleanly and respects `tx_ready()`. `status-page/src/{html,http,cache,buf,json,text}.rs`: 100% zero-alloc, zero-panic (`ScratchBuf` sticky overflow, checked `frame_in_place` bounds, all dynamic strings HTML/JSON/plain-escaped, zero `TSMC`/`CrossBar`, strict CSP + `no-store`). `http-core/src/*`: strictly read-only (`GET`/`HEAD` only, `POST -> 405`, `MAX_BODY_BYTES = 0`, canonical Port-80 redirect, `/robots.txt` `Disallow: /`). |

---

## 3. Open Findings (`SEC-W4`)

### `SEC-W4-01` — `CRITICAL`: Post-Handshake `NewSessionTicket` 1-Byte-ACK Pinning of `SlotPhase::Active` (9.5-Minute Full-Pool Blackhole)

- **Locations:**
  - `crates/bao-server/src/lib.rs:1520-1554, 1684-1706, 2044-2068` (`drive_handshake`, `drive_established`, `check_small_stream_deadline`)
  - `crates/bao-server/src/conn.rs:299-315` (`EstablishedState::new` leaves `req_started_at_ms: None`)
  - `crates/bao-sim-host/src/net_pool.rs:668-684, 864-904, 1072-1166` (`mark_handshake_done` sets `SlotPhase::Active`; `tx_q` delta resets `last_activity_at_ms`; no `max_active_request_ms`)
  - `bins/bao1x-httpd/src/main.rs:924` (enables stateless session tickets via `server.rotate_ticket_key(sym)`)
- **BoringSSL / Server DoS Reference:** BoringSSL's TLS 1.3 handshake (`ssl/tls13_server.cc`, `do_send_new_session_ticket`) emits `NewSessionTicket` immediately upon handshake completion and delegates connection/idle/write deadlines to the server event loop. Production TLS servers must arm an application-level idle/first-request deadline immediately upon handshake completion and enforce a non-resettable wall-clock cap on non-evictable `Active` connections.
- **Concrete Exploit Scenario:**
  1. On live `bao.andres.systems` (where `ticket_key` is rotated at boot in `main.rs:924` and SNTP syncs `now_unix > 0`), every full TLS 1.3 handshake offering `psk_dhe_ke` causes `tls-slim` to emit a **`127 B` encrypted `NewSessionTicket` record** (`NST_MSG_LEN = 105 B` + `22 B` record overhead, `crates/tls-slim/src/handshake.rs:45, 1513-1540`).
  2. Attacker opens `128` TLS 1.3 connections to port 443, completes `ClientFinished` while advertising `RCV.WND = 1`, and sends **0 HTTP request bytes**.
  3. In `BaoWebServer::drive_handshake` (`lib.rs:1525-1554`):
     - The transient `HandshakeSlot` is freed immediately (`handshakes.free(hs_idx)`).
     - `https_pool.mark_handshake_done(idx, resumed, now_ms)` transitions the TCP slot to **`SlotPhase::Active`** (`net_pool.rs:675`).
     - `https_pool.send_slot(idx, nst_127B, now_ms)` enqueues `127 B` into `smoltcp`'s TX buffer (`tx_q = 127`).
     - `EstablishedState::new(conn)` sets `req_started_at_ms = None`, `tx_stream = TxStream::Idle`, `pending_close_notify = false`.
  4. Attacker ACKs **`1 byte` of the `NewSessionTicket` every `4.5 s`** (`< active_stall_timeout_ms = 5_000 ms`):
     - Every ACK decrements `tx_q` (`127 -> 126 -> ... -> 0`), causing `net_pool.rs:865-872` to **reset `slot.last_activity_at_ms = now_ms`**, defeating `active_stall_timeout_ms` indefinitely.
     - Because `slot.phase == SlotPhase::Active`, the slot is **completely exempt** from Pass 2 `KeepAliveIdle` timeout (`net_pool.rs:1073`) AND Pass 3 `> 85%` LRU eviction (`net_pool.rs:1096-1166`).
     - Because `rx_queued == 0 && rx_tls.is_empty() && rx_http.is_empty()`, `state.req_started_at_ms` stays **`None`** (`lib.rs:1689-1693`), bypassing `F-05`, `OPT-1.2` (`1 s` high-load timeout), AND `evict_stalled_post_tls_headers` (`500 ms` at `>= 85%`, `lib.rs:1097`).
     - Because `state.tx_stream.is_idle() == true`, `check_small_stream_deadline` (`SEC-W3-01`, `lib.rs:2052`) returns **`false`**.
     - `TcpPool` still lacks `max_active_request_ms`.
  5. **Impact:** Each handshake pins 1 HTTPS slot for **`127 × 4.5 s = 571.5 seconds` (`9.5 minutes`)**. At just **`0.22 HS/s`** (`~1.5 KB/s` of ACKs), an attacker pins **100% of all 128 HTTPS slots indefinitely** -> complete outage of `/`, `/status`, `/status.json`, `/status.txt`, and `/src/`. *(Even without `NewSessionTicket`, e.g., resumed handshakes or unsynced clock, a silent post-TLS connection sending 0 bytes still holds un-evictable `SlotPhase::Active` for `5 s` instead of `500 ms`/`1 s`, allowing `26 HS/s` to pin all 128 slots.)*
- **Minimal Exact Fix:**
  1. In `crates/bao-server/src/lib.rs:1530` (on `HandshakePoll::Complete`): immediately arm `est.req_started_at_ms = Some(now_ms);` whenever `alpn != SelectedAlpn::AcmeTls1` (so the first HTTP request after TLS completion MUST finish within `adaptive_request_header_timeout_ms` (`3 s -> 1 s`) and is eligible for `OPT-1.2`'s `500 ms` overload eviction at `>= 85%` regardless of `NewSessionTicket` 1-byte ACKs!).
  2. In `crates/bao-sim-host/src/net_pool.rs`: add `active_since_ms: u64` to `SocketSlot` (armed when entering `SlotPhase::Active` from `Handshaking` or `KeepAliveIdle`, cleared on `KeepAliveIdle`/`Listening`) and `pub max_active_request_ms: u64` (default `40_000`, `> DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS = 35_000`) to `HygieneConfig`, reaping any `SlotPhase::Active` slot unconditionally via `abort_for_rst(idx)` when `hyg.max_active_request_ms > 0 && now_ms.saturating_sub(slot.active_since_ms) >= hyg.max_active_request_ms`.
  3. Add a unit regression test in `bao-server` verifying that a post-handshake connection with a `127 B` `NewSessionTicket` in `smoltcp` TX and 0 HTTP bytes is aborted at `header_timeout_ms` (and evicted at `500 ms` under `>= 85%` load) even while ACKing 1 byte every `500 ms`.

---

### `SEC-W4-02` — `MEDIUM`: `pending_close_notify` (`tx_free < 24`) Unbounded `SlotPhase::Active` Pinning on `< 8 KiB` `Connection: close` Routes

- **Locations:**
  - `crates/bao-server/src/lib.rs:2044-2068, 2207-2214, 2265-2267, 2775-2780, 2877-2881` (`check_small_stream_deadline`, `flush_established_stream`, `maybe_send_close_notify`, `begin_borrowed_prebaked_response`, `begin_dynamic_response_inner`)
- **BoringSSL / Server DoS Reference:** TLS shutdown (`SSL_shutdown`, `ssl/ssl_lib.cc`) requires the server loop to bound the time spent waiting for socket write buffer space to emit `close_notify`.
- **Concrete Exploit Scenario:**
  1. On `rram-xip` (`HTTPS_TX_BUF = 8,192 B`), baked routes just under `LARGE_STREAM_THRESHOLD = 8,192 B` include `src_route_171.http` (`8,155 B`) and `src_route_119.http` (`8,151 B`).
  2. Attacker requests `src_route_171.http` with `Connection: close` and `RCV.WND = 1`.
  3. Because `8,155 < 8,192`, `is_large == false`. `flush_established_stream` encrypts all `8,155 B` into one `8,177 B` TLS record and writes it into `smoltcp`'s `8,192 B` TX ring, leaving **`tx_free = 15 B < 24 B`**.
  4. `state.tx_stream.advance(8155)` sets `state.tx_stream = TxStream::Idle`, sets `state.pending_close_notify = true`, and calls `maybe_send_close_notify`, which sees `tx_free = 15 < 24` (`lib.rs:2265`) and returns `true` without calling `finish_and_close`.
  5. `slot.phase` remains **`SlotPhase::Active`** (exempt from Pass 3 LRU and `Closing` `200 ms` recycle), while `check_small_stream_deadline` returns `false` because `state.tx_stream.is_idle() == true`.
  6. Trickling `1 B / 4.5 s` pins `SlotPhase::Active` for `9 × 4.5 s = 40.5 s` (or up to `24 × 4.5 s = 108 s` when `tx_free == 0`, e.g., with an un-ACKed `NewSessionTicket` + `8,038 B` route or dynamic response).
- **Minimal Exact Fix:**
  - In `crates/bao-server/src/lib.rs:2044-2068` (`check_small_stream_deadline`) and `drive_established` (`lib.rs:1639-1642`): enforce `DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS` (`5_000 ms`) whenever `(!state.tx_stream.is_idle() || state.pending_close_notify) && !state.tx_stream_is_large`, arming `state.tx_stream_started_at_ms = now_ms` whenever `pending_close_notify` is set on a previously idle stream (e.g., `AcmeTls1`, peer `CloseNotify`, or fast-path `begin_dynamic_response_inner` / `begin_borrowed_prebaked_response`).

---

### `SEC-W4-03` — `LOW`: `net_pool.rs` Pass 1c Enforces `max_pre_ch_slots` Even When `pre_clienthello_timeout_ms == 0` (Non-TLS / Port 80 Callers)

- **Locations:** `crates/bao-sim-host/src/net_pool.rs:163-177, 975-1004`; `crates/bao-server/src/config.rs:224-225`
- **Details:** `BaoServerConfig::http_pool_config()` sets `hygiene.pre_clienthello_timeout_ms = 0; hygiene.max_pre_ch_slots = 0;` to disable TLS pre-CH logic on Port 80. However, `effective_max_pre_ch_slots(n)` returns `n / 4` whenever `max_pre_ch_slots == 0 && n >= 16`, and Pass 1c runs without checking `hyg.pre_clienthello_timeout_ms > 0`. Because Port 80 never calls `mark_handshake_started`, configuring `max_http_conns >= 16` would erroneously cap concurrent Port-80 `Handshaking` slots to `25%` (`n / 4`). No current impact because `DEFAULT_MAX_HTTP_CONNS = 8` (`< 16`) and `bao1x-httpd` uses `0` or `8`.
- **Minimal Exact Fix:** Guard Pass 1c (`net_pool.rs:975`) with `if hyg.pre_clienthello_timeout_ms > 0 { ... }` (matching Pass 2 at line 1031).

---

### Carried-Over `LOW` / `INFO` Residuals (Unchanged from Wave-3, Non-Blocking)

- `SEC-W3-04` (`LOW`): `F-18` residual `Connection: keep-alive` header on `> 3 KiB` static assets when client sends `Connection: close` (TCP still closes cleanly; RFC 9112 §9.6 safe).
- `SEC-W3-05` (`LOW`): Unused `crates/bao1x-outbound/src/lib.rs` (not linked by `bao1x-httpd`).
- `SEC-W3-06` (`LOW`): Non-embedded workspace-only paths/binaries outside the `/src/` allowlist (must scrub only before any full git repo publication; 0 hits in `/src/` or `/src.tar.gz`).
- `SEC-W3-07` (`INFO`): `max_bulk_tx_bytes_per_tick == 0` stalls large streams; `begin_borrowed_prebaked_response` encrypts initial chunks in Pass 4a (no current caller returns `>= 8 KiB` borrowed slices).
- `SEC-W3-08` (`INFO`): `src-browser` unconditional gzip + optional CSP `; base-uri 'none'; frame-ancestors 'none'` hardening.

---

## 4. Live Test & Compliance Verification Log

| Suite / Check | Command / Scope | Result |
|---|---|---|
| `bao-server` (unit + loopback E2E) | `cargo test --locked --manifest-path crates/bao-server/Cargo.toml` | **25/25 PASS** (`8` unit + `17` E2E) |
| `bao-sim-host` (`net_pool`) | `cargo test --locked --manifest-path crates/bao-sim-host/Cargo.toml net_pool` | **6/6 PASS** |
| `status-page` (unit + zero-alloc) | `cargo test --locked --manifest-path crates/status-page/Cargo.toml` | **10/10 PASS** (`9` integration + `1` zero-alloc) |
| `http-core` | `cargo test --locked --manifest-path crates/http-core/Cargo.toml` | **10/10 PASS** |
| `src-browser` (`--features embed-source` + `BAO_EXTRA_DENY_PATTERNS`) | `BAO_EXTRA_DENY_PATTERNS="ravenna,bao@,andreser,jetski,gemini,/usr/local/google" cargo test --locked --manifest-path crates/src-browser/Cargo.toml --features embed-source` | **7/7 PASS** (`247` routes, `39` routes `>= 8 KiB`, `0` leaks) |
| `tools/bao_flash.py` safety tests | `python3 -m unittest discover -s tools/ravenna-deploy -p "test_bao_flash.py"` + `diff -u tools/bao_flash.py tools/ravenna-deploy/bao_flash.py` | **15/15 PASS** (byte-identical, `RRAM_SAFE_END = 0x603B_0000`) |
| `TSMC` / `CrossBar` / leak grep across all 18 allowlisted crates + 2 bins + `tools/bao_flash.py` | `grep -rn -i ...` (excluding `target/`, `tests/`, `examples/`) | **0 real hits** (only 2 `Cargo.lock` SHA-256 hashes incidentally containing `1046`) |
| `POST -> 405`, `/robots.txt` `Disallow: /` | Verified in `http-core/src/{parser,app,port80}.rs`, `status-page/src/http.rs`, `src-browser/src/lib.rs`, `http-core/site/robots.txt` | **PASS** |

---

## 5. Exact Minimal Checklist to Reach Wave-4 Convergence

1. **Close `SEC-W4-01` (`CRITICAL`):**
   - Arm `est.req_started_at_ms = Some(now_ms)` on `HandshakePoll::Complete` (`crates/bao-server/src/lib.rs:1530`, when `alpn != SelectedAlpn::AcmeTls1`).
   - Add `active_since_ms: u64` + `HygieneConfig::max_active_request_ms: u64` (default `40_000 ms`) in `crates/bao-sim-host/src/net_pool.rs` to unconditionally reap `SlotPhase::Active` wall-clock overruns via `abort_for_rst`.
2. **Close `SEC-W4-02` (`MEDIUM`):**
   - Extend `check_small_stream_deadline` (`crates/bao-server/src/lib.rs:2044-2068`) to enforce `DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS` (`5 s`) while `state.pending_close_notify == true` (arming `tx_stream_started_at_ms = now_ms` whenever `pending_close_notify` is set on an idle stream).
3. *(Optional `LOW`)* Guard `net_pool.rs:975` Pass 1c with `if hyg.pre_clienthello_timeout_ms > 0` (`SEC-W4-03`).
