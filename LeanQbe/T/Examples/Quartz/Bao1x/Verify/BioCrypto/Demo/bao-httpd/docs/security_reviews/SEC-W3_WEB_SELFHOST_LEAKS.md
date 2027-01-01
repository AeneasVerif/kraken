# Wave-3 Security Re-Audit: Web, HTTP, Self-Hosting DoS & Secret/Path Leakage (`SEC-W3`)

- **Date:** 2026-12-26
- **Mode:** Strictly read-only line-by-line source re-audit, live locked test execution (`37` Rust tests + `15` Python tests), capacity/DoS modeling, and exhaustive byte-level scan of all `247` baked `/src/*` HTTP routes (`188` files in `/src.tar.gz`), served HTML/JSON/TXT, and workspace files.
- **Baseline:** [`WAVE2_AUDIT_NET_ACME.md`](WAVE2_AUDIT_NET_ACME.md) (`SEC-W2-1`)

---

## Convergence Verdict

**STATUS: NOT CONVERGED** — **1 CRITICAL / 1 HIGH / 1 MEDIUM** (+ 3 LOW, 2 INFO) remain open before public `bao.andres.systems` launch.

Wave-3 remediation successfully closed the vast majority of Wave-2 Web/Net/Self-Host/Flash findings (`NET-01` in `TcpPool`/`bao-server`/`bao1x-httpd`, `NET-03` half-open `SynReceived` cap & 350 ms fast-reap, `SH-01`/`SH-02` for `/src.tar.gz` `>= 16 KiB`, `SH-03` `/src.tar.gz` `Connection: close` + `Accept-Ranges: none`, `F-05` RX slowloris + empty TLS records, `F-06` canonical redirect, `F-07` pipelined tail close, `F-12` `bao_flash.py` `RRAM_SAFE_END = 0x603B_0000`, `F-14` `rx_tls` drain, `F-19` `CloseWait` + `close_notify` ordering, `F-21` `mkuf2.py` non-suppressible fatal errors, and `DIFF-5-01` `try_reserve_exact` OOM safety).

However, **two launch-blocking gaps and one medium DoS tightening gap** were discovered during Wave-3 re-audit:

1. **`SEC-W3-01` (`CRITICAL`) — Sub-16 KiB Multi-Record Slow-Reader Bypass of `SH-01` & `NET-03` (Plus Pass-4a CPU Burst):** `SH-01`'s slow-reader deadline, concurrency cap, and `SH-02`'s per-tick bulk encryption budget only apply when `data.len() >= 16,384 B`. **27 baked `/src/` routes** are between `8,192 B` and `16,383 B` (largest: `/src/crates/bao1x-x25519-trng/src/lib.rs` at `16,115 B`), exceeding `HTTPS_TX_BUF` (`8 KiB` RRAM-XIP / `4 KiB` SRAM-boot). Because `TcpPool` still lacks `max_active_request_ms` (`NET-03`) and `bao-server` omits `tx_stream_started_at_ms` on `< 16 KiB` streams, a `1 B / 4.5 s` slow-reader requesting `/src/crates/bao1x-x25519-trng/src/lib.rs` (or pipelining two `GET /status` requests) pins **100% of all 128 HTTPS slots for `> 10 hours` per request** (`∞` over keep-alive) at `~1.5 KB/s`, completely blackholing `/` and `/status`!
2. **`SEC-W3-02` (`HIGH`) — Public Self-Hosted `/src/` & `/src.tar.gz` Disclose Live Edge Hostname, SSH User, Non-Standard SSH Port `1046`, Corp Path, & Personal Username via `join_parts(...)` Literals:** Because `src-browser` embeds itself (`ALLOWED_CRATES`), `crates/src-browser/build.rs` and `crates/src-browser/src/lib.rs` are served verbatim at `/src/crates/src-browser/{build.rs,src/lib.rs}` and inside `/src.tar.gz`. Splitting forbidden tokens via `join_parts(&[b"rav", b"enna"])`, `join_parts(&[b"ba", b"o@"])`, `join_parts(&[b"10", b"46"])`, `join_parts(&[b"and", b"reser"])`, `join_parts(&[b"/usr/", b"local/", b"goo", b"gle/"])`, and `join_parts(&[b".gem", b"ini/", b"jet", b"ski"])` fools automated substring checks while disclosing the exact management SSH endpoint (`ssh -p 1046 bao@ravenna.andres.systems`) and corporate identity directly to every Hacker News visitor.
3. **`SEC-W3-03` (`MEDIUM`) — Large-Stream Slot Lockout on `/src.tar.gz` via Relaxed `2 KiB/s` / `60 s` Defaults & Stale Config Comments:** At `DEFAULT_LARGE_STREAM_MIN_BPS = 2 KiB/s` and `DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS = 60 s`, an attacker can lock out all `8` large-stream slots (`503` for legitimate `/src.tar.gz` users) for `60 s` per connection using only `16.8 KiB/s` total (`0.13 conn/s`).

---

## 1. Wave-2 Remediation Verification Matrix

| ID | Sev | Wave-3 Verdict | Exact Verification Evidence |
|---|---|---|---|
| **SH-01** | **CRITICAL** | **PARTIAL (`SEC-W3-01` CRITICAL bypass)** | Closed for `/src.tar.gz` and all `>= 16 KiB` routes (`crates/bao-server/src/lib.rs:1738-1819, 2361-2395`; `config.rs:36-44`; `bins/bao1x-httpd/src/main.rs:835`). **Bypassed** by 27 baked `/src/` routes in `[8 KiB, 16 KiB)` and pipelined `TxStream::Dynamic` responses (see `SEC-W3-01`). |
| **SH-02** | **HIGH** | **PARTIAL (`SEC-W3-01` Pass-4a burst)** | Two-pass scheduler (`Pass 4a` interactive, `Pass 4b` bulk capped to `16 KiB/tick`, round-robin `bulk_rr_cursor`) verified in `crates/bao-server/src/lib.rs:783-828, 1718-1733, 1897-1937` + unit test `sh02_small_response_priority_and_bulk_tx_encrypt_budget`. **Bypassed** by concurrent `8..16 KiB` `/src/` requests executing uncapped in Pass 4a (`~1 MiB` / `~355 ms` burst across 128 slots). |
| **SH-03** | **MEDIUM** | **CLOSED (tarball) / OPEN (`SEC-W3-02` leak)** | `/src.tar.gz` now bakes `Connection: close\r\n` and `Accept-Ranges: none\r\n` (`crates/src-browser/build.rs:898,903`), honored by `response_declares_connection_close` (`bao-server/src/lib.rs:2378,2841-2850`). Build-time secret gate expanded, **but** split `join_parts(...)` patterns inside `src-browser/{build.rs,src/lib.rs}` leak the exact sensitive strings into `/src/` and `/src.tar.gz` (`SEC-W3-02`). |
| **NET-01** | **CRITICAL** | **CLOSED (prod)** *(residual `LOW` in unused crate)* | `PoolConfig::random_seed` (`net_pool.rs:151,328`), `BaoServerConfig::random_seed` (`config.rs:71,174,187`, `Drop`-zeroized + `Debug`-redacted), and TRNG seeding in `bins/bao1x-httpd/src/main.rs:1376-1386` (fail-closed reboot on RNG error). Unit test `net01_random_seed_varies_tcp_isn` passes. Unused `crates/bao1x-outbound/src/lib.rs:191,244` remains unseeded (`SEC-W3-05`). |
| **NET-03** | **HIGH** | **PARTIAL (SYN cap CLOSED; `Active` cap OPEN -> `SEC-W3-01`)** | `HygieneConfig::effective_max_syn_received` (25% cap), Pass 1b oldest-SYN eviction (`net_pool.rs:702-729`), Pass 2 `350 ms` high-load SYN reap (`net_pool.rs:738-752`), and Pass 3 fallback eviction of `SynReceived`/`Closing` (`net_pool.rs:783-834`) verified + tested (`net03_syn_rcvd_cap_and_fast_reap`). **Still open:** `SlotPhase::Active` has no `max_active_request_ms` wall-clock cap (`net_pool.rs:635-663`). |
| **F-05** | **HIGH** | **CLOSED** | Non-resettable `req_started_at_ms` (`3,000 ms`) enforced on both Port 443 (`bao-server/src/lib.rs:1429-1450`) and Port 80 (`lib.rs:2767-2778`); consecutive 0-byte TLS `AppData` records capped at `<= 4` (`lib.rs:1557-1575`); `tls-slim` caps `DecryptEvent::Ignored` warning alerts and fragmented `KeyUpdate`s (`tls-slim/src/lib.rs:501-598`). |
| **F-06** | **HIGH** | **CLOSED** | `crates/http-core/src/port80.rs:43-49,158-203` ignores client `Host` header, redirects strictly to canonical `default_host`, collapses leading `//`, and rejects `\`/CTLs. |
| **F-07** | **HIGH** | **CLOSED** | `crates/bao-server/src/lib.rs:2197-2227` (`stash_pipelined_tail`) forces `*close_after = true` on oversized pipelined tail (`> MAX_HTTP_RX_BYTES`) or OOM. |
| **F-12** | **HIGH** | **CLOSED** | `tools/ravenna-deploy/bao_flash.py:80-83,203,258` enforces non-bypassable `RRAM_SAFE_END = RRAM_VAULT_START = 0x603B_0000` (even `--max-addr` cannot exceed it). `15/15` unit tests pass including `test_rejects_vault_owc_acl_ifr_and_straddling_end`. |
| **F-14** | **MEDIUM** | **CLOSED** | `crates/bao-server/src/lib.rs:1452-1528` checks `rx_queued == 0 && !use_rx_tls` and decrypts buffered `rx_tls` before aborting on full buffer (`f05_consecutive_empty_tls_appdata_records_cap_and_f14_rx_tls_drain` passes). |
| **F-18** | **MEDIUM** | **CLOSED (`/src.tar.gz`) / `LOW` residual (`> 3 KiB` static)** | `/src.tar.gz` bakes `Connection: close`. For `> 3 KiB` static `/src/*` HTML on `Connection: close` requests, falls back to `Static` header while `bao-server` still closes TCP cleanly (`SEC-W3-04`). |
| **F-19** | **MEDIUM** | **CLOSED** | `net_pool.rs:684` requires `tx_q == 0 && rx_q == 0` before closing `CloseWait`; `bao-server/src/lib.rs:1959-1962` defers `close_notify` while `state.has_raw_tx()`. |
| **F-21** | **MEDIUM** | **CLOSED** | `crates/bao1x-boot-rt/tools/mkuf2.py:59,394-648,715,846-868` enforces `RRAM_HARD_MAX_ADDR = 0x603B0000` and non-suppressible `fatal_errors` for `WFI`, `boot0/boot1`, Vault/OWC, `RRC` loads, `RRC_AR 0xF0` stores, `EVC`, and `boot/OWC` stores. |
| **DIFF-5-01** | **HIGH** | **CLOSED** | `crates/bao-server/src/conn.rs:25-42` (`try_extend_vec` / `try_vec_from_slice` using `try_reserve_exact`) covers 100% of runtime untrusted-input allocations in `bao-server/src/{lib.rs,conn.rs}` (`rx_tls`, `rx_http`, `raw_tx`, `tx_pending`, `TxStream::Dynamic`), aborting cleanly on OOM with zero `handle_alloc_error` panics. |

---

## 2. Explicit Compliance Checks Verified

| Requirement | Verdict | Verification Evidence |
|---|---|---|
| **Zero `TSMC` / `CrossBar` in served HTML/JSON/TXT** | **PASS (0 hits)** | Verified across `crates/status-page/src/{html,json,text,lib}.rs`, `crates/http-core/{site/*,src/*}`, `crates/src-browser/{build.rs,src/lib.rs}`, `bins/bao1x-httpd/src/*`, and all `247` baked `/src/*` routes. Only occurrences in web crates are negative assertions (`assert!(!html.contains("TSMC"))`) in `crates/status-page/tests/status_tests.rs`. |
| **`POST` (and all non-`GET`/`HEAD`) -> `405 Method Not Allowed`** | **PASS** | Enforced at parser level (`crates/http-core/src/parser.rs:404-408` -> `write_parse_error` emits `405` + `Allow: GET, HEAD` + `Connection: close`) AND independently in `http-core/src/app.rs:308-310`, `http-core/src/port80.rs:51-62`, `status-page/src/http.rs:240-242`, and `src-browser/src/lib.rs:101-103`. `MAX_BODY_BYTES = 0` (`parser.rs:23`) rejects non-zero `Content-Length` with `413`; `Transfer-Encoding` rejected with `400`. |
| **`/robots.txt` serves `Disallow: /`** | **PASS** | `crates/http-core/site/robots.txt` is verbatim `User-agent: *\nDisallow: /\n`, baked into `XIP_ASSETS` at `"/robots.txt"`, and routed via `DemoAppHandler` -> `BaoHttpApp::handle` -> `lookup_static_asset("/robots.txt")`. |
| **Locked Test Suites** | **PASS (`52/52`)** | `http-core` (`10/10`), `status-page` (`10/10`), `src-browser --features embed-source` (`7/7` + doc-tests clean), `bao-sim-host net_pool` (`5/5`), `bao-server` (`5/5`), `bao_flash.py` (`15/15`). |

---

## 3. Remaining Findings (`SEC-W3`)

### `SEC-W3-01` — `CRITICAL`: Sub-16 KiB Multi-Record Slow-Reader Bypass of `SH-01` & `NET-03` (Plus Pass-4a CPU Burst)

- **Locations:**
  - `crates/bao-server/src/config.rs:36` (`LARGE_STREAM_THRESHOLD = 16 * 1024`)
  - `crates/bao-server/src/lib.rs:1738-1819, 2361-2396, 2598-2610` (`flush_established_stream`, `begin_prebaked_response`, `begin_dynamic_response_inner`)
  - `crates/bao-sim-host/src/net_pool.rs:635-663` (`SlotPhase::Active` activity reset with no wall-clock `max_active_request_ms`)
- **BoringSSL / Server DoS Reference:** Equivalent to per-response write deadlines in production TLS servers; BoringSSL's record layer leaves flow-control/slow-reader timeouts to the server loop (`ssl/tls_record.cc`), requiring every non-idle TX state to carry a non-resettable deadline.
- **Concrete Exploit Scenario:**
  1. `src-browser --features embed-source` currently bakes **27 routes** between `8,192 B` and `16,383 B` (largest: `/src/crates/bao1x-x25519-trng/src/lib.rs` at **`16,115 B`** — `269 B` below `LARGE_STREAM_THRESHOLD = 16,384 B`; `/src/crates/bao1x-boot-rt/tools/mkuf2.py` at `15,315 B`; `/src/crates/bao1x-acme-net/src/sni_guard.rs` at `15,238 B`) and **90 routes** in `[4,096 B, 16,384 B)`.
  2. Attacker opens `128` TLS 1.3 connections to `bao.andres.systems:443` and requests `GET /src/crates/bao1x-x25519-trng/src/lib.rs HTTP/1.1` on each.
  3. Because `16,115 < 16,384`, `is_large == false`:
     - `MAX_CONCURRENT_LARGE_STREAMS` (`4`/`8`) is **bypassed** (all `128` slots accept the request).
     - `check_large_stream_slow_reader` is **never called** (`lib.rs:1809`).
     - `max_bulk_tx_bytes_per_tick` (`SH-02`) is **never applied** — all `128` connections encrypt `8,170 B` each in Pass 4a (`~1.0 MiB` in a single `poll_step`, burning `~355 ms` of single-core VexRiscv CPU and starving `/` TTFB).
  4. On `rram-xip` (`HTTPS_TX_BUF = 8,192 B`), only the first `8,170 B` fit in `smoltcp`'s TX ring; the remaining `7,945 B` stay in `state.tx_stream`, keeping the socket permanently in `SlotPhase::Active` (exempt from Pass 2 idle timeout AND exempt from Pass 3 `> 85%` LRU eviction!).
  5. Attacker advertises `RCV.WND = 1` and ACKs `1 byte` every `4.5 s` (`< active_stall_timeout_ms = 5,000 ms`). Every ACK changes `tx_q` (`net_pool.rs:636`) and **resets `slot.last_activity_at_ms = now_ms` indefinitely**.
  6. Each request pins a slot for `~8,300 × 4.5 s ≈ 10.4 hours` (and forever with keep-alive chaining) using only `~1.5 KB/s` (`28.4 ACKs/s`) across all `128` slots -> **100% outage for `/`, `/status`, `/status.json`, `/status.txt`**.
  7. Even without `/src/`, pipelining two `GET /status` (`~2.2 KiB` each) on a `4 KiB` TX ring forces the second response into `TxStream::Dynamic` (`is_large == false`), reproducing the same `SlotPhase::Active` pinning for `~2.75 hours` per request.
- **Minimal Exact Fix:**
  1. In `crates/bao-server/src/conn.rs` & `lib.rs`: Arm `state.tx_stream_started_at_ms = now_ms` whenever **any** non-idle `TxStream` is armed (`begin_prebaked_response`, `begin_borrowed_prebaked_response`, `begin_dynamic_response_inner`), and enforce a non-resettable hard deadline (`DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS = 5_000 ms`) for `!is_large` streams inside `flush_established_stream` (aborting unconditionally if `now_ms.saturating_sub(state.tx_stream_started_at_ms) >= small_stream_hard_deadline_ms`).
  2. In `crates/bao-sim-host/src/net_pool.rs`: Add `active_since_ms: u64` to `SocketSlot` (set when entering `SlotPhase::Active`, cleared on `KeepAliveIdle`/`Listening`) and `pub max_active_request_ms: u64` (default e.g. `25_000` or `65_000` >= `large_stream_hard_deadline_ms`) to `HygieneConfig`, reaping any `Active` slot whose wall-clock `now_ms.saturating_sub(slot.active_since_ms) >= hyg.max_active_request_ms` regardless of 1-byte ACKs.
  3. In `crates/bao-server/src/config.rs` & `lib.rs`: Either lower `LARGE_STREAM_THRESHOLD` to `8 * 1024` (or `self.config.https_tx_buf`) so every multi-TX-buffer `/src/` file is governed by Pass-4b `bulk_budget` + slow-reader throughput floor, or enforce an aggregate per-tick TX encryption budget across Pass 4a as well (`<= 32 KiB/tick`).

---

### `SEC-W3-02` — `HIGH`: Public Self-Hosted `/src/` & `/src.tar.gz` Disclose Live Edge Host, SSH User, Port `1046`, Corp Path, & Personal Username via `join_parts(...)`

- **Locations (both baked verbatim into `/src/` HTML and `/src.tar.gz`):**
  - `crates/src-browser/build.rs:103, 111, 119, 125-127, 134, 250, 260`
  - `crates/src-browser/src/lib.rs:983-984, 987-989, 993`
- **Concrete Disclosure Scenario:**
  - `src-browser` is included in its own `ALLOWED_CRATES` (`build.rs:30`), so `build.rs` and `src/lib.rs` are published live at `https://bao.andres.systems/src/crates/src-browser/build.rs`, `https://bao.andres.systems/src/crates/src-browser/src/lib.rs`, and inside `/src.tar.gz`.
  - Splitting sensitive patterns with `join_parts(...)` evades substring tests (`zero_secret_or_corp_path_leaks_anywhere`), **but any human reader (or trivial script)** viewing `/src/crates/src-browser/build.rs` immediately reads:
    - `join_parts(&[b"tools/", b"rav", b"enna-deploy"])` & `join_parts(&[b"rav", b"enna"])` + `ACME_DOMAIN = "bao.andres.systems"` (`bins/bao1x-httpd/src/main.rs:167`) -> live edge host `ravenna.andres.systems`
    - `join_parts(&[b"ba", b"o@"])` -> management SSH username `bao@`
    - `join_parts(&[b"10", b"46"])` -> non-standard management SSH port `1046` (`ssh -p 1046 bao@ravenna.andres.systems`)
    - `join_parts(&[b"and", b"reser"])` -> personal corporate username
    - `join_parts(&[b"/usr/", b"local/", b"goo", b"gle/"])` & `join_parts(&[b".gem", b"ini/", b"jet", b"ski"])` -> Google workstation path & internal tool path!
- **Minimal Exact Fix:**
  1. Delete all environment/personal-specific split patterns (`rav`+`enna`, `ba`+`o@`, `10`+`46`, `and`+`reser`, `goo`+`gle/`, `.gem`+`ini/`+`jet`+`ski`) from `crates/src-browser/build.rs` and `crates/src-browser/src/lib.rs`.
  2. Keep only generic secret/path guards in source (`PRIVATE KEY`, `ssh-ed25519`, `ssh-rsa`, `/usr/local/`, `/home/`, `/Users/`), and support optional operator-supplied local deny patterns via a build-time env var (e.g., `BAO_SRC_EXTRA_DENY_PATTERNS` / `BAO_SRC_DENY_FILE` with `cargo:rerun-if-env-changed=...`, never committed to self-hosted files).
  3. Move `bao_flash.py` to `tools/bao_flash.py` (or pass its location via env var `BAO_FLASH_PY_PATH`) so `build.rs:250` does not reference `tools/rav`+`enna-deploy`.

---

### `SEC-W3-03` — `MEDIUM`: Large-Stream Slot Lockout on `/src.tar.gz` via `2 KiB/s` / `60 s` Defaults & Stale Doc Comments

- **Locations:** `crates/bao-server/src/config.rs:38-44, 114-120`
- **Concrete Failure Scenario:**
  - `DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS` is `60_000 ms` (comment on line 115 still says `default 10_000`), `DEFAULT_LARGE_STREAM_MIN_BPS` is `2_048 B/s` (comment on line 117 still says `default 16_384`), and `DEFAULT_LARGE_STREAM_GRACE_MS` is `3_000 ms` (comment on line 119 still says `default 2_000`).
  - While `MAX_CONCURRENT_LARGE_STREAMS` (`4`/`8`) protects `/` and `/status`, an attacker draining `2.1 KiB/s` per slot locks out **100% of `/src.tar.gz` and the 11 other `>= 16 KiB` `/src/` files** (`503 Service Unavailable`) for `60 s` per connection using only `16.8 KiB/s` total (`0.13 conn/s` across `8` slots).
- **Minimal Exact Fix:**
  - Raise `DEFAULT_LARGE_STREAM_MIN_BPS` to `16 * 1024` (`16 KiB/s` = `128 kbps`), tighten `DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS` to `20_000` (`20 s`: `688.6 KiB` completes in `5.5 s` at `1 Mbps` and `11 s` at `500 kbps`), keep `DEFAULT_LARGE_STREAM_GRACE_MS = 2_000`..`3_000`, and synchronize the field doc comments at `config.rs:115-119`.

---

### `SEC-W3-04` — `LOW`: `F-18` Residual `Connection: keep-alive` Header on `> 3 KiB` Static Assets When Client Sends `Connection: close`

- **Locations:** `crates/http-core/src/app.rs:259-266`, `crates/src-browser/src/lib.rs:146-151`
- **Details:** `/src.tar.gz` is fixed (bakes `Connection: close` + `Accept-Ranges: none`). For other pre-baked static routes larger than `HTTP_SCRATCH_LEN` (`3,072 B`) when the client sends `Connection: close`, `rewrite_connection_close` returns `Err` and falls back to `ResponseBody::Static`, emitting `Connection: keep-alive` in the wire header even though `bao-server` immediately closes the connection (`close_after = true`). Safe per RFC 9112 §9.6 (client already requested close and `Content-Length` frames the body).
- **Fix:** Optional post-launch cleanup — support two-slice `(header, body)` streaming in `ResponseBody` or rewrite only the header slice.

---

### `SEC-W3-05` — `LOW`: Unused `crates/bao1x-outbound` Retains `NET-01` `random_seed = 0` & Fixed `dns_tx_seq = 0x4201`

- **Locations:** `crates/bao1x-outbound/src/lib.rs:191, 244`
- **Details:** Verified unused by `bins/bao1x-httpd` (which uses `bao1x-acme-net`, properly TRNG-seeded via `AcmeNetConfig::from_sym`). However, `OutboundRunner::new` leaves `IfaceConfig::random_seed = 0` and starts `dns_tx_seq` at constant `0x4201`.
- **Fix:** Add mandatory non-zero `random_seed: u64` + randomized DNS TXIDs if `bao1x-outbound` is retained, or archive/remove the unused crate.

---

### `SEC-W3-06` — `LOW` *(Workspace-Only — 0 Hits in `/src/` & `/src.tar.gz`)*: Remaining Non-Embedded Corp Paths, Legacy Host Refs & Precompiled Host Binaries

- **Verified Clean Inside Embedded Crates:** All 4 embedded Rust crate paths flagged in Wave-2 (`bao1x-p256-bio/src/lib.rs`, `bao1x-x25519-trng/src/lib.rs`, `bao-sim-host/src/bio_sim_model.rs`, `bao-sim-host/examples/hn_sim_demo.rs`) are now **100% scrubbed** on disk (`0` corp paths, `0` `src-browser` build sanitization warnings). All `188` files inside `/src.tar.gz` contain **0** real private keys, **0** SSH keys, **0** non-RFC1918/non-public IPs, **0** emails, and **0** corp paths (other than `SEC-W3-02`'s `join_parts` literals).
- **Remaining On-Disk Workspace Artifacts (Must Scrub/Exclude Before Any Full Public Git Release):**
  - **Corp paths / `andreser` / `.gemini/jetski`:** `bins/bao1x-bench/tools/audit_bench_elf.py`, `exploratory/{bio-crypto/bio_harness.py,sym-opt/*}`, `tools/tls-conformance/{REPORT.md,prepare_bogo.sh,src/bin/wycheproof_runner.rs}`, and `docs/` markdown `file://` links.
  - **Legacy edge host `ravenna` / `bao@` / port `1046`:** `tools/{ravenna-deploy,e2e-silicon-suite,silicon-runner}/`, `bins/{bao1x-ncm-probe,bao1x-bench}/`, `crates/bao1x-outbound/`, `crates/bao1x-acme-net/tests/e2e_mock_ca_and_guard.rs`, and `docs/`.
  - **Checked-in host ELF binaries (`~27 MiB`):** `tools/hn-loadgen/hn-loadgen`, `tools/ravenna-deploy/net_setup/bin/{bao-mock-ca,hn-loadgen}`, `tools/ravenna-deploy/bin/bao-usb-bridge`, `exploratory/bio-crypto/bio_sim`.
  - **Test fixture PEM (non-secret, non-embedded):** `tools/tls-conformance/testdata/fallback_p256_key.pem` (BoGo fallback test key).
  - **Public upstream dev key (non-secret):** `crates/bao1x-boot-rt/tools/mkuf2.py:108-110` (`DEV_KEY_PKCS8_B64`) now carries an explicit public-key warning comment.

---

### `SEC-W3-07` — `INFO`: `max_bulk_tx_bytes_per_tick == 0` Stalls Large Streams & `begin_borrowed_prebaked_response` Bypasses Pass-4b

- **Locations:** `crates/bao-server/src/lib.rs:1815, 2429-2483`
- **Details:** Setting `max_bulk_tx_bytes_per_tick = 0` causes `flush_established_stream` to return `false` immediately without sending any bytes (stalling large streams until aborted). Separately, `begin_borrowed_prebaked_response` encrypts initial chunks synchronously in Pass 4a rather than deferring `>= 16 KiB` payloads to Pass 4b (no current impact because `DemoAppHandler` serves `src-browser` via `ResponseBody::Static` and `status-page` responses are `<= 2.5 KiB`).
- **Fix:** Clamp `max_bulk_tx_bytes_per_tick.max(512)` (or treat `0` as uncapped) and match `begin_prebaked_response`'s Pass-4b deferral in `begin_borrowed_prebaked_response`.

---

### `SEC-W3-08` — `INFO`: `src-browser` Unconditional `Content-Encoding: gzip` & CSP `base-uri` / `frame-ancestors`

- **Locations:** `crates/src-browser/src/lib.rs:138-144`, `crates/src-browser/build.rs:873`
- **Details:** `/src/*` HTML routes always return pre-baked `Content-Encoding: gzip` regardless of `req.accept_gzip` (intentional `-606 KiB` RRAM space optimization; all browsers support gzip, plain `curl` needs `--compressed`). CSP on `/src/*` is `default-src 'none'; style-src 'unsafe-inline'` (already paired with `X-Frame-Options: DENY`); adding `; base-uri 'none'; frame-ancestors 'none'` matches `status-page/src/http.rs:31`.

---

## 4. Minimal Launch-Blocking Fix Order (To Reach Wave-3 Convergence)

1. **Fix `SEC-W3-01` (`CRITICAL`):** Add non-resettable `tx_stream_started_at_ms` + `5 s` hard deadline to **all** `< 16 KiB` `TxStream`s in `bao-server/src/{conn.rs,lib.rs}`, add `max_active_request_ms` to `TcpPool` (`net_pool.rs`), and lower `LARGE_STREAM_THRESHOLD` to `8 KiB` (or cap Pass-4a aggregate TX encryption per tick) + add regression tests for a `15 KiB` `/src/` slow-reader.
2. **Fix `SEC-W3-02` (`HIGH`):** Remove all `join_parts(...)` personal/edge-host/SSH-port/corp-path literals from `crates/src-browser/{build.rs,src/lib.rs}`, move `bao_flash.py` (or pass via env var), and load local operator deny patterns via env var at build time.
3. **Fix `SEC-W3-03` (`MEDIUM`):** Tighten `DEFAULT_LARGE_STREAM_MIN_BPS = 16 * 1024`, `DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS = 20_000`, and sync `config.rs:115-119` doc comments.
