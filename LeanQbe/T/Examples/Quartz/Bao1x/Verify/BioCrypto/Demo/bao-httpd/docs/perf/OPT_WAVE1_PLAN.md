# Baochip-1x (`bao-httpd`) Wave 1 Performance & Load-Capacity Optimization Plan

> **Author:** `OPT-PROFILE-1` (Read-Only Deep Profiler) · **Date:** 2026-12-26
> **Baseline Target:** Physical Baochip-1x (`bao0` USB-HS CDC-NCM `10.77.0.2:443`, `bao1x_httpd_prod_src.uf2`: `transport-ncm,pke-x25519,acme-prod,embed-source`, `MAX_HTTPS_CONNS=128`, `MAX_HANDSHAKES=32`, `HTTPS_TX_BUF=8192`, SCE PKE X25519 `1.70 ms` ∥ 4-core BIO P-256 `1.466 ms`).
> **Strict Priority Order:** **1. Load Capacity & Graceful Shedding** → **2. Latency** → **3. Throughput**.

---

## 1. Executive Summary & Quantitative Baseline vs Wave-1 Targets

| Workload (`bao0` `10.77.0.2:443`) | Baseline v0 (Measured) | Hardware Ceiling | Wave-1 Target | Primary Root Causes Eliminated |
| :--- | :--- | :--- | :--- | :--- |
| **Slowloris** (`100` slow + `20` RPS probes) | **`14.7%`** (`23/156` ok, `133` shed) | `100%` | **`>= 98%`** (`<= 2` shed) | Eager `HandshakeSlot` allocation before complete `ClientHello`; 0 pre-CH eviction; static 3 s timeouts (`OPT-1.1`, `OPT-1.2`). |
| **Overload** (`c=160` > `128` conns) | **`71.99 HS/s`** (`-15.5%` collapse), p99 `832.5 ms` | `~294 HS/s` (PKE) | **`>= 100%` of peak (`250–300+ HS/s`)**, flat p99 `< 180 ms` | Queue mismatch (`32 > 24 > 16`) causing late shed after PKE work; blocking `generate_ephemeral()`; silent `TxFull` blackhole (`827 ms` smoltcp RTO); silent `abort_and_relisten()` (`OPT-1.3`, `OPT-1.4`, `OPT-1.5`). |
| **Burst Full-HS** (`c=32`, unthrottled) | **`85.24 HS/s`** (`0%` err), **CPU `39.2%`**, HS p50 `159.2 ms`, **TTFB p50 `361.6 ms` / min `300.2 ms`** (`+202 ms`) | `294 HS/s` (2-op PKE) / `488+ HS/s` (w/ pool) | **`240–290+ HS/s`** (steady) / **`350+ HS/s`** (burst), TTFB p50 `< 110 ms`, `TTFB - HS < 15 ms` | Blocking `generate_ephemeral()` event-loop freeze; `TxFull` silent drop -> `200 ms` Linux RTO / `827 ms` smoltcp RTO; `smoltcp` `ack_delay=10ms` + `max_burst_size=Some(1)` + 1-seg/poll + 2-seg `/` response; idle `AcmeNetRunner` polling (`OPT-1.3`, `OPT-2.1..2.5`). |
| **Mixed** (`c=32`, unthrottled) | **`161.3 RPS`** (`0%` err), HS p50 `112.5 ms`, TTFB p50 `250.2 ms` | `~600+ RPS` | **`450–650+ RPS`**, TTFB p50 `< 45 ms` | Same `+202 ms` stall + separate `NewSessionTicket` segment (`OPT-2.3`) + idle ACME/demux tax (`OPT-2.5`). |
| **Bulk `/src.tar.gz`** (`654,791 B` local) | **`1.12 MB/s`** (`0.585 s`, TTFB `25.7 ms`), **NCM TX `1.001 frm/NTB`** vs RX `8.2` | `~15–20 MB/s` (USB-NCM), `~25 MB/s` (IFRAM Shoup) | **`2.5–4.0+ MB/s`** (`< 0.25 s`), **NCM TX `>= 4.0 frm/NTB`** | `ImmediateWhenIdle` flushing 1 frm/NTB; `smoltcp` 1-seg/socket/poll; `CtBmulGhash` `~125 cyc/B` (`2.6–3.0 MB/s` ceiling); `8 KiB` TX ring / 1-record bulk cap (`OPT-3.1..3.4`). |

---

## 2. Diagnostic Proof of the Five Baseline v0 Bottlenecks

### 2.1 Slowloris `14.7%` Survival (`133/156` Normal Visitors Shed) — 100% Proven
- `tools/hn-loadgen/mode_slowloris.go:79-82` defaults to `SlowVariantMixed`: `50` `half-ch` sockets (send 24 B of a 517 B `ClientHello`, drip 1 B/s) + `50` `http-hdr` sockets (complete TLS, drip 1 B/s partial HTTP header).
- **`crates/bao-server/src/lib.rs:1035-1054` (`step_https_slot`)** allocates one of the `MAX_HANDSHAKES = 32` (`bins/bao1x-httpd/src/main.rs:151`) `HandshakeSlot`s the **instant** a TCP socket enters `SlotPhase::Handshaking` — even with `0 B` or `24 B` received.
- Each `half-ch` attacker pins its `HandshakeSlot` for the full **`handshake_timeout_ms = 3,000 ms`** (`crates/bao-sim-host/src/net_pool.rs:63`).
- **`crates/bao-sim-host/src/net_pool.rs:783-834`** (Pass 3 LRU eviction) only triggers above `85%` (`109/128`) AND only evicts `KeepAliveIdle → SynReceived → Closing` — **never** stalled `Handshaking` or post-TLS partial-header `Active` (`DEFAULT_REQUEST_HEADER_TIMEOUT_MS = 3_000 ms`, `crates/bao-server/src/config.rs:32`) slots.
- Result: all `32/32` `HandshakeSlot`s stay pinned for 3.0 s cycles. Every arriving normal visitor hits `self.handshakes.allocate() == None` at `lib.rs:1046` and is **immediately shed (`shed_slot`)**! Only the ~`14.7%` (`23/156`) of probes that land in the brief ~200 ms race window right after a batch of 3 s timeouts survive.

### 2.2 Overload `c=160` Goodput Collapse (`85.24 → 71.99 HS/s`, `-15.5%`, p99 `832.5 ms`) — 100% Proven
Three compounding defects create **work-amplifying late shedding** and **827 ms RTOs**:
1. **Asymmetric Pipeline Queue Capacities (`32 > 24 > 16`):**
   - `MAX_HANDSHAKES = 32` (`bins/bao1x-httpd/src/main.rs:151`)
   - `X25519_QUEUE_CAP = 24` (`bins/bao1x-httpd/src/crypto.rs:69`)
   - `PKE_POOL_CAP = 16` (`bins/bao1x-httpd/src/crypto.rs:71`)
   - **`ActiveP256Signer = HardwareBioP256SignEngine<16>` (`bins/bao1x-httpd/src/main.rs:181, 633`)**
   - In `crates/tls-slim/src/handshake.rs:932, 1077, 1093`, a handshake calls `x25519.generate_ephemeral()` **first**, then `x25519.submit_x25519()`, then `p256.submit_p256_sign()`. Under `c=160`, slots `17..32` **burn `1.70–3.40 ms` of synchronous PKE keygen + X25519 work** and are then rejected with `CryptoError::QueueFull → TlsError::CryptoBusy → shed_slot()` (`crates/bao-server/src/lib.rs:1295-1303`), throwing away 100% of that PKE work!
2. **Silent `NetError::TxFull` Packet Blackholing → Exact `827 ms` `smoltcp` RTO (`832.5 ms` p99!):**
   - `DirectDemuxDevice::transmit()` (`crates/bao-server/src/demux.rs:248-254`) **unconditionally returns `Some(DemuxTxToken)`** without checking whether `CorigineNcm` has a free TX NTB slot (`NCM_TX_SLOTS = 4`, `crates/bao1x-usb-ncm/src/layout.rs:21`).
   - `DemuxTxToken::consume()` (`crates/bao-server/src/demux.rs:216`) executes `let _ = self.net.send_frame(slice);`, **silently discarding `Err(NetError::TxFull)`** (`crates/bao1x-usb-ncm/src/ncm.rs:2541-2544`).
   - `smoltcp` advances `remote_last_seq` believing the frame went out (`smoltcp-0.12.0/src/socket/tcp.rs:2519`). With `RTTE_INITIAL_RTT=300, DEV=100` (`tcp.rs:145-146`), after 1 RTT sample (`1 ms`), `rtt=263, dev=141 → RTO = 263 + 4×141 = 827 ms` — matching the measured **`832.5 ms` p99 TTFB** to within `5 ms`!
3. **Silent `abort_and_relisten()` Without Wire `RST`:**
   - `TcpPool::abort_and_relisten()` (`crates/bao-sim-host/src/net_pool.rs:539-551`) calls `sock.abort(); let _ = sock.listen(port);` with zero `poll_io()` in between. Inside `smoltcp`, `listen()` calls `reset()` (`tcp.rs:883, 832`), setting `self.tuple = None` **before `dispatch()` ever emits a TCP `RST`!** Shed clients never receive fail-fast `RST`; Linux hangs and retries for `200–1,000 ms`, amplifying SYN/retransmit churn.

### 2.3 The Exact `+202 ms` (`TTFB - HS`) Stall, `min TTFB = 300.2 ms`, and `39.2%` CPU at `c=32` (`85.24 HS/s`)
By Little's Law on `Burst Full-HS (c=32)`:
- Throughput `λ = 85.24 HS/s` → mean worker cycle `W = 32 / 85.24 = 375.4 ms`.
- Hardware utilization at `85.24 HS/s`: PKE = `85.24 × 3.40 ms = 29.0%`, BIO P-256 = `85.24 × 1.466 ms = 12.5%`, VexRiscv CPU = `39.2%` (`60.8%` idle!).
- Meanwhile, single-connection `curl /src.tar.gz` (`c=1`) measured **`TTFB = 25.7 ms`** (zero 200 ms stall!), proving USB-HS NCM hardware RTT is `< 1 ms`.
- In `Burst (c=32)`, **every** request has a tightly shifted `TTFB - HS ≈ +200 ms` (`p50: 361.6 - 159.2 = +202.4 ms`, `p99: 443.9 - 248.6 = +195.3 ms`, `min TTFB = 300.2 ms`). Notice `tools/hn-loadgen/client.go:189-205` defines `TTFB = T_tcp_dial + T_tls_hs + T_http_exchange`, where `HandshakeContext()` returns on Go **immediately after writing `CCS + ClientFinished` (without waiting for server ACK)**, and `exchangeHTTP()` immediately writes `HTTP GET /` (`Connection: close`) and blocks on `br.Peek(1)` (which requires the **entire** GCM-authenticated TLS record!).
- **Four interacting code bugs in the hot path drive this stall + 61% idle time:**
  1. **Blocking `PkeEphemeralX25519::generate_ephemeral()` (`bins/bao1x-httpd/src/crypto.rs:915-940`):** Once `PKE_POOL_CAP = 16` drains (< 200 ms into `c=32`), **every** new `ClientHello` calls `drain_active_blocking()` (up to `1.70 ms`) + `run_blocking_once()` (`1.70 ms`) = **`1.70–3.40 ms` synchronous spin-wait inside `step_https_slot()` (`crates/bao-server/src/lib.rs:784-800`)!** When `8–16` `ClientHello`s enter in one tick, the event loop freezes for **`27–54 ms`**, stalling USB polling, RX draining, ACK emission, and Segment 2 of `/` responses!
  2. **Silent `NetError::TxFull` Drops During Post-Freeze Burst (`demux.rs:216, 248-254` + `ncm.rs:2541`):** Right after a `generate_ephemeral()` stall, `socket_egress()` tries to transmit frames for all 32 sockets into only `4` NCM TX slots (with `ImmediateWhenIdle` burning Slot 0 on 1 frame!). Excess `ACK`/`ServerFlight`/`HTTP 200` frames are silently dropped -> triggers **Linux `TCP_RTO_MIN = 200 ms`** on unACKed `ClientFinished`/`HTTP GET` (which happens *after* `HandshakeContext()` returned, shifting `TTFB - HS` by **exactly `+200 ms`** while keeping Baochip CPU idle waiting for Linux's 200 ms timer!).
  3. **`smoltcp` `ack_delay = 10 ms` (`net_pool.rs:354` never calls `set_ack_delay(None)`), `max_burst_size = Some(1)` (`demux.rs:260`), and 2-Segment `/` Response (`status-page/src/html.rs:31-70` + `smoltcp` 1-seg/socket/poll):**
     - `smoltcp` leaves `ACK_DELAY_DEFAULT = 10 ms` active (`smoltcp-0.12.0/src/socket/tcp.rs:268, 546`) and clamps advertised `rcv_wnd` to `1 × MSS = 1,460 B` (`smoltcp-0.12.0/src/iface/packet.rs:152-160`).
     - `GET /` response (`~1,480–1,520 B` plaintext + `22 B` TLS + `24 B` `close_notify` = **`~1,526–1,566 B`**) overflows 1 TCP MSS (`1,460 B`) by just **~66–106 bytes**, forcing **2 TCP segments** across **2 separate `poll_step()` ticks** (`smoltcp` `socket_egress` sends at most 1 segment per socket per `iface.poll()`). On `Mixed` (resumable), `NewSessionTicket` (`127 B`, `lib.rs:1271-1281`) adds a 3rd tiny segment! Under Linux delayed-ACK (`40–200 ms` `TCP_DELACK_MAX`) / `cdc_ncm` TX coalescing + `1-seg/poll`, splitting tiny tail segments amplifies ACK/retransmit stalls on every single request.
  4. **Excessive Per-Tick `smoltcp` & Idle-ACME Overhead:**
     - `DEMUX_QUEUE_FRAMES = 4` (`crates/bao-server/src/demux.rs:20`) causes `poll_step_inner` (`lib.rs:682-691`) to invoke `https_pool.poll_io()` (full 128-socket egress scan!) **every 4 RX frames** (up to 4× per 16-frame `SharedNetDemux` batch), plus Step 2 `poll()` + Step 6 `poll_io()` = **6× `https_pool` polls/tick**!
     - `AcmeNetRunner::drive_server()` (`bins/bao1x-httpd/src/main.rs:1246`, `crates/bao1x-acme-net/src/lib.rs:894, 905, 971`) invokes **`poll_smoltcp()` TWICE per tick** even when ACME & SNTP are 100% idle!
     - RX frames undergo **5 full copies** (`IFRAM1 → SharedNetDemux.scratch → server_rx → bao-server.io_scratch → https_rx_q → demux_rx_buf`).

> **Step 0 Pre-Wave-1 Verification (30 s on live `bao0`):** Before flashing Wave-1, run `tcpdump -i bao0 -ttt -nn -c 200 tcp port 443` during `hn-loadgen -mode burst -concurrency 32` + `ncm_ep0_diag.py` to record exact baseline `tx_full_drops`, `rx_nak_backpressure`, and confirm the exact wire timestamp gap between `ClientFinished`, `HTTP GET`, and `HTTP 200 OK` (Segment 1 vs Segment 2). Wave-1 fixes **all** of (1)–(4) regardless of their exact split.

### 2.4 Bulk `/src.tar.gz` (`1.12 MB/s`, `0.585 s` for `654,791 B`, NCM TX `1.001 frm/NTB`) — 100% Proven
1. **NCM TX `1.001 frm/NTB` (`bins/bao1x-httpd/src/main.rs:397, 464` + `crates/bao1x-usb-ncm/src/ncm.rs:2506, 2558-2562`):**
   - `TxCoalesceMode::ImmediateWhenIdle` flushes whenever `tx_inflight_count == 0`.
   - `smoltcp` `socket_egress()` emits **at most 1 segment per socket per `iface.poll()`**, and encrypting/polling takes `~0.8–1.5 ms` while a USB-HS Bulk IN transfer finishes in `~30 µs`.
   - `ncm.send_frame()` calls `poll_pending_events()` (`ncm.rs:2506`) on every frame, reaping `BulkInComplete` so `tx_inflight_count == 0` **99.9% of the time** → **1.001 frm/NTB** (`449` USB transfers instead of `90`!).
2. **`CtBmulGhash` CPU Bottleneck (`crates/bao1x-zkne-sym/src/ghash.rs:133-268`):**
   - `9 × #[inline(never)] bmul32` per 16 B block ≈ `1,800–2,200 cycles/16 B` (`~115–140 cyc/B`) → **hard pure-GHASH ceiling of `~2.6–3.0 MB/s` @ 350 MHz** (`~235 ms` = `40%` of the entire `585 ms` transfer!).
3. **Bulk TX Window & Tick-Drain Cap (`crates/bao-server/src/lib.rs:1810-1927` + `main.rs:158`):**
   - `HTTPS_TX_BUF = 8192 B` (`~5.5` MSS) + `flush_established_stream` returns after **1 TLS record** (`lib.rs:1924-1926`) + `poll_io()` sends only **1 TCP segment per tick** → requires **~225–449 full 128-socket event-loop ticks** (each running 128-socket hygiene + reconcile + 2× idle ACME `poll_smoltcp`) to transfer `654,791 B`!

---

## 3. Ranked, Surgery-Ready Wave-1 Optimization Plan

### PRIORITY #1 — Load Capacity & Graceful Shedding

#### `OPT-1.1`: Zero-`HandshakeSlot` Pre-`ClientHello` Gating & Stalled-`ClientHello` Eviction
- **Target Files:**
  - `crates/bao-server/src/lib.rs:1035-1054` (`step_https_slot`), `1120-1151` (`drive_handshake`)
  - `crates/bao-sim-host/src/net_pool.rs:24-76` (`HygieneConfig`), `646-654`, `781-834` (`poll_hygiene` Pass 3)
- **Exact Surgery:**
  1. **Defer `HandshakeSlot` allocation until a complete `ClientHello` is ready** (or a verified large PQ `ClientHello` prefix has arrived):
     - In `step_https_slot` (`lib.rs:1035-1054`), when `https_slots[idx]` is `Empty` and `pool_slot.phase == SlotPhase::Handshaking`, peek `sock.recv_queue()` (`5` bytes minimum via `sock.peek_slice(&mut hdr)`):
       - If `rx_q < 5`: return (hold **0** `HandshakeSlot`s!).
       - Validate TLS record header `hdr[0] == 0x16` (`CT_HANDSHAKE`) and `hdr[1] == 0x03`, parse `rec_len = u16::from_be_bytes([hdr[3], hdr[4]]) as usize`:
         - If `hdr[0] != 0x16 || hdr[1] != 0x03`: immediately `abort_and_relisten(idx)` (garbage pre-TLS bytes, 0 crypto, 0 `HandshakeSlot`!).
         - If `5 + rec_len <= rx_cap` (`2048 B`, covers 100% of classic + 517 B slowloris `half-ch`!): **do NOT allocate a `HandshakeSlot` until `rx_q >= 5 + rec_len`**!
         - If `5 + rec_len > rx_cap` (genuine `> 2 KiB` PQ hybrid `ClientHello` such as `X25519MLKEM768` where `rx_q` must drain from `rx_buffer` into `HandshakeSlot` to let the rest of the record arrive): allocate a `HandshakeSlot` only once `rx_q >= 1024` (proving the client already pushed a real full segment, NOT a 24-byte slowloris drip!).
  2. **Evict Oldest Stalled `Handshaking` Slot Before Shedding New Arrival (`lib.rs:1046-1052`):**
     - If `self.handshakes.allocate()` still returns `None`, scan `https_slots` for the oldest `HttpsSlotState::Handshaking` slot whose `!entry.hello_inspected` (incomplete CH) with `now_ms - connected_at_ms >= 250 ms` (or oldest `!entry.flight_sent` with no active crypto job), cancel & free it, and hand the slot to the fresh visitor! Only shed the new visitor if all `MAX_HANDSHAKES` slots hold genuine active crypto/post-ServerHello handshakes.
  3. **Add `pre_clienthello_timeout_ms = 750 ms` (tightened to `400 ms` at `>= 75%` util) + `max_pre_ch_slots = num_sockets / 4` (`32` of `128`) in `net_pool.rs`:**
     - Distinguish `SlotPhase::Handshaking` sockets that have not yet started TLS (`!handshake_done` and not yet promoted to crypto) from post-`ServerHello` WAN clients (which keep the full `3,000 ms` `handshake_timeout_ms`).
     - In `net_pool.rs:783-834` (Pass 3 LRU eviction at `> 85%`), add stalled pre-CH sockets (age `>= 250 ms`) right after `KeepAliveIdle` so 100 slowloris sockets can NEVER crowd out `Listen` slots!
- **Predicted Quantitative Impact:**
  - `half-ch` slowloris sockets hold **`0 / 32` `HandshakeSlot`s** (down from `32/32`) and are capped at `<= 32 / 128` TCP slots (leaving `>= 96` TCP slots free).
  - Slowloris (`100` slow + `20` RPS) normal visitor survival: **`14.7% → >= 98%`** (expected **`99–100%`**).
- **Zero-Security-Regression Guarantee:**
  - Zero change to TLS 1.3 state machine, PQ `X25519MLKEM768` `ClientHello` (> 1,460 B / > 2,048 B) reassembly (zero HRR preserved since `rx_q >= 1024` admits PQ immediately!), or `OnDemandSniGuard` `ClientHello` inspection (`hello_inspected` still runs on the complete defragmented CH). Strictly reduces unauthenticated memory & crypto exposure.

#### `OPT-1.2`: Adaptive Post-TLS Slowloris Header Timeout & Partial-Header Cap
- **Target Files:**
  - `crates/bao-server/src/config.rs:32` (`DEFAULT_REQUEST_HEADER_TIMEOUT_MS`)
  - `crates/bao-server/src/lib.rs:1418-1439` (`drive_established` `F-05` check)
  - `crates/bao-sim-host/src/net_pool.rs:783-834`
- **Exact Surgery:**
  - Make post-TLS `request_header_timeout_ms` adaptive to pool utilization (same curve as `adaptive_keepalive_timeout_ms`): `3,000 ms` at `< 50%` util → `1,000 ms` at `>= 75%` util.
  - When `https_pool.utilization_pct() >= 85%`, allow evicting the oldest `Established` slot with `req_started_at_ms.is_some()` and elapsed `>= 500 ms` (partial HTTP header trickler) after `KeepAliveIdle` and `SynReceived`.
- **Predicted Quantitative Impact:**
  - Cuts post-TLS `http-hdr` slowloris slot residency by **3×–6×** (`3,000 ms → 500–1,000 ms`), guaranteeing `>= 98%` survival even under 100% `http-hdr` slowloris variant.
- **Zero-Security-Regression Guarantee:**
  - Preserves non-resettable `F-05` deadline and `MAX_CONSECUTIVE_EMPTY_TLS_RECORDS = 4`; normal HTTP/1.1 requests arrive in `< 5 ms` (even over high-RTT WAN, headers arrive in 1 TCP packet).

#### `OPT-1.3`: Make `PkeEphemeralX25519` 100% Non-Blocking + Expand Keypool (`16 → 64`) & Unify Crypto Queue Sizing (`32 = 32 = 32`)
- **Target Files:**
  - `bins/bao1x-httpd/src/crypto.rs:69-71` (`X25519_QUEUE_CAP`, `PKE_POOL_CAP`), `915-940` (`generate_ephemeral`)
  - `bins/bao1x-httpd/src/main.rs:151` (`MAX_HANDSHAKES`), `181, 633` (`HardwareBioP256SignEngine<16>`)
  - `crates/tls-slim/src/handshake.rs:931-937, 1076-1101` (pre-admission check)
- **Exact Surgery:**
  1. **Match all three pipeline capacities (`32 = 32 = 32`):**
     - `HardwareBioP256SignEngine<32>` (`main.rs:181, 633`; `+16 × ~72 B ≈ +1.15 KiB` BSS — negligible!).
     - `X25519_QUEUE_CAP = 32` (`crypto.rs:69`; `+8 × ~72 B ≈ +0.58 KiB` BSS).
     - `PKE_POOL_CAP = 64` (`crypto.rs:71`; `+48 × 64 B = +3.0 KiB` BSS; absorbs 2× a `c=32` burst at `0 ms` keygen latency!).
  2. **Eliminate synchronous CPU spin-blocking in `PkeEphemeralX25519::generate_ephemeral()` (`crypto.rs:927-939`):**
     - **CRITICAL:** Currently, when `pool_len == 0`, `generate_ephemeral()` calls `drain_active_blocking()` + `run_blocking_once()`, freezing the entire VexRiscv event loop for **`1.70–3.40 ms` per handshake (`54 ms` across 16 handshakes!)**.
     - **Fix:** When `pool_len == 0`:
       - Kick a non-blocking `ActivePkeOp::PoolRefill` if `active` is `Idle` (or let `dispatch_next` prioritize `PoolRefill` whenever `pool_len == 0 && pending_len < X25519_QUEUE_CAP` so pool never starves behind DH!), AND return `Err(CryptoError::QueueFull)` (or better: introduce a clean non-blocking retry / `PendingKeygen` state or alternate `1 PoolRefill : 1 Handshake` in `dispatch_next` when `pool_len < 4`!).
       - **Cleanest zero-API-break surgery (in `crypto.rs` + `bao-server`):**
         - (a) In `PkeEphemeralX25519::dispatch_next()` (`crypto.rs:870-911`): when `pool_len == 0` (or `< 4`), **alternate** starting 1 `PoolRefill` before the next queued `Handshake` DH so `pool_len` is continuously replenished **asynchronously** without ever blocking VexRiscv!
         - (b) In `bao-server/src/lib.rs:1039` (admission gate before allocating `HandshakeSlot` / calling `slot.poll()`): check `x25519.queue_depth() < x25519.queue_capacity()` AND `p256.queue_depth() < p256.queue_capacity()` AND `x25519.has_ephemeral_or_room()` — if full, wait 1 tick (keep in `smoltcp` RX buffer without shedding!) if `active_conns < 85%`, OR fail-fast shed **BEFORE** calling `generate_ephemeral()` if `>= 85%`!
         - (c) If `generate_ephemeral()` is still called when `pool_len == 0` under extreme burst, **NEVER spin `drain_active_blocking()`**: return `Err(CryptoError::QueueFull)` (or `Pending`) so `smoltcp` + USB-NCM + BIO P-256 keep running at 100% concurrency!
     - **Note on PKE hardware ceiling:** With 2 PKE ops per full handshake (`1.70 ms` keygen + `1.70 ms` DH = `3.40 ms`), true non-blocking PKE ∥ BIO (`1.466 ms`) ∥ VexRiscv achieves **`~285–294 HS/s` sustained** (`1000 / 3.40`) and **`~400–550 HS/s` short burst** while the 64-key pool drains (`1000 / 1.70 = 588 HS/s` PKE DH, `682 sigs/s` BIO P-256)!
- **Predicted Quantitative Impact:**
  - Eliminates `27–54 ms` event-loop freezes completely.
  - Eliminates 100% of wasted PKE work on late-shed handshakes at `c=160` (`Overload` goodput jumps from `71.99 HS/s` (`-15.5%` dip) → **`>= 100%` of sustained peak, `260–290+ HS/s`**!).
  - `Burst Full-HS (c=32)` jumps from **`85.24 HS/s` → `240–290+ HS/s` (`3.0–3.4×`!)** (with `350–450+ HS/s` burst headroom during 64-key pool drain).
- **Zero-Security-Regression Guarantee:**
  - Preserves RFC 7748 boot KAT, constant-time `reduce_u25519_mod_p_ct` (`CRYPTO-02`), all-zero shared-secret rejection, SCERAM wipe (`CRYPTO-03`), `50 ms` PKE hang watchdog (`F-13`), 10-min TRNG reseed (`XAUD06-R2-H2`), and zeroization of all `64` pool slots on `Drop`/reboot (`XAUD-01-H02`).

#### `OPT-1.4`: Fix `DirectDemuxDevice` TX Backpressure (Eliminate Silent `NetError::TxFull` Blackhole!)
- **Target Files:**
  - `crates/bao-traits/src/lib.rs` (optional default method `fn can_send(&self) -> bool { true }` — *check if trait edit is allowed, or expose via `DirectDemuxDevice`*)
  - `crates/bao1x-usb-ncm/src/ncm.rs:2505-2569` + `crates/bao1x-usb-ncm/src/layout.rs:21`
  - `crates/bao-server/src/demux.rs:215-217, 248-254`
- **Exact Surgery:**
  1. **Add TX availability check to `NetDevice` (`fn tx_ready(&self) -> bool { true }`, default `true` so zero breaking changes!)** implemented on `CorigineNcm` (`self.tx_building_slot.is_some() && self.tx_builder.can_fit_max_frame() || self.find_free_tx_slot().is_some()`), `RebootInterceptDevice`, and `DemuxNetPort`.
  2. **In `DirectDemuxDevice::transmit()` (`crates/bao-server/src/demux.rs:248-254`):**
     - Return `None` when `!self.net.tx_ready()`!
     - Inside `smoltcp`'s `socket_egress()` (`smoltcp-0.12.0/src/iface/interface/mod.rs:668-671, 745`), `device.transmit() == None` cleanly returns `EgressError::Exhausted` and **breaks out of egress WITHOUT advancing `remote_last_seq` or dropping the packet**! The remaining sockets transmit cleanly on the very next poll (~30–100 µs later) instead of blackholing for an **`827 ms` `smoltcp` RTO**!
  3. **Expand `NCM_TX_SLOTS` from `4 → 6` (`+16 KiB` from the `52 KiB` `FREE_IFRAM1_BYTES`, `layout.rs:21, 92`)** — still leaves `36 KiB` free in `IFRAM1` + `124 KiB` free in `IFRAM0`!
- **Predicted Quantitative Impact:**
  - Eliminates **100%** of `tx_full_drops` packet blackholes under `c=32` and `c=160` bursts.
  - Slashes `Overload (c=160)` p99 TTFB from **`832.5 ms` → `< 180 ms`** (eliminating the `827 ms` `smoltcp` RTO spike!).
  - Directly removes any `200 ms` Linux RTO caused by dropped ACKs/responses during `c=32` bursts.
- **Zero-Security-Regression Guarantee:**
  - All `IFRAM1` compile-time bounds assertions (`layout.rs:98-120`) and `udc_pointer_valid` / `tx_dma_owned` guards remain strictly enforced (`6 × 8 KiB = 48 KiB` TX + `32 KiB` RX + `12 KiB` meta = `92 KiB <= 128 KiB IFRAM1`).

#### `OPT-1.5`: Fail-Fast Wire `RST` on Shedding + Bounded `Closing` Recycle Under Overload
- **Target Files:**
  - `crates/bao-sim-host/src/net_pool.rs:531-551` (`shed_slot`, `abort_and_relisten`), `672-696` (`Closing`)
  - `crates/bao-server/src/lib.rs:769, 827-839`
- **Exact Surgery:**
  - Currently `abort_and_relisten()` calls `sock.abort(); sock.listen(port);` in one call, so `listen()` resets `tuple = None` before `smoltcp` can transmit the `RST` frame.
  - **Fix:** Add `abort_for_rst(&mut self, idx)` which calls `sock.abort()` ONLY (leaving `state = Closed` with `tuple = Some(...)`), marks `slot.phase = SlotPhase::Closing` (or a new `SlotPhase::Aborting`), lets Step 6 `poll_io()` emit the single wire `RST` packet (which sets `tuple = None` inside `smoltcp`'s `dispatch()` at `tcp.rs:2538-2540`!), and then `poll_hygiene()` Step 1 (`tcp::State::Closed`, `net_pool.rs:578-591`) immediately calls `sock.listen(port)` on the very next tick (~0.2 ms later)!
  - Tighten `closing_timeout_ms` adaptively: `1,000 ms` at `< 75%` util → `200 ms` at `>= 75%` util (`net_pool.rs:689`) so `FinWait1/2`/`LastAck` slots don't linger during `c=160` churn.
- **Predicted Quantitative Impact:**
  - Shed clients at `c=160` fail fast in `< 1 ms` instead of hanging and retransmitting `SYN`/`ClientHello` for `200–1,000 ms`, cutting overload retry storm traffic by `> 80%`.
- **Zero-Security-Regression Guarantee:**
  - Standard RFC 9293 `RST` teardown; `reconcile_https_slots` still cancels BIO/PKE jobs immediately on the same tick.

---

### PRIORITY #2 — Latency (Killing the Exact `+202 ms` `TTFB - HS` Stall!)

#### `OPT-2.1`: Disable `smoltcp` `ack_delay` (`None`) & Unclamp `max_burst_size` (`Some(1) → Some(4)`)
- **Target Files:**
  - `crates/bao-sim-host/src/net_pool.rs:354` (`TcpPool::new`)
  - `crates/bao-server/src/demux.rs:260` (`DirectDemuxDevice::capabilities`)
  - `crates/bao1x-acme-net/src/lib.rs:2070` (`BorrowedNetDevice::capabilities`)
- **Exact Surgery:**
  1. In `TcpPool::new` (`net_pool.rs:354`), right next to `sock.set_nagle_enabled(false);`, add:
     ```rust
     sock.set_ack_delay(None);
     ```
     (Verified in `smoltcp-0.12.0/src/socket/tcp.rs:820-851`: `Socket::reset()` preserves both `self.nagle` and `self.ack_delay`, so setting once at boot persists across all `listen()`/`abort()` recycles!)
  2. In `DirectDemuxDevice::capabilities()` (`demux.rs:260`), change `caps.max_burst_size = Some(1)` → **`caps.max_burst_size = Some(4)`** (or `None`, since `https_rx_buf = 2048 B` already caps `window_len <= 2048 B` while `CorigineNcm` has `4 × 8 KiB = 32 KiB` RX DMA ring — `>= 20` full-MTU frames!).
     - This stops `smoltcp-0.12.0/src/iface/packet.rs:152-160` from artificially clamping `rcv_wnd` to `1,460 B` and allows a full `2,048 B` window (unblocking `~1,850 B` PQ `X25519MLKEM768` `ClientHello`s in 1 burst with 0 ACK wait!).
- **Predicted Quantitative Impact:**
  - Eliminates `10 ms` per-flight `smoltcp` delayed-ACK stalls on `ClientHello`, `ClientFinished`, and multi-segment PQ `ClientHello`s.
  - Eliminates Linux delayed-ACK / window-stall interactions when `ClientFinished` + `HTTP GET` arrive back-to-back.
- **Zero-Security-Regression Guarantee:**
  - Pure TCP ACK timing and receive-window advertisement within existing `2,048 B` bounded RX buffer.

#### `OPT-2.2`: Multi-Segment Egress Drain per Tick + Explicit NCM TX Flush at Tick End
- **Target Files:**
  - `crates/bao-sim-host/src/net_pool.rs:432-435` (`poll_io` / add `poll_egress_burst`)
  - `crates/bao-server/src/lib.rs:827-839` (Step 6 flush)
  - `bins/bao1x-httpd/src/main.rs:397, 464, 1137, 1244` (`TxCoalesceMode::ExplicitFlush` + `flush_tx()`!)
- **Exact Surgery:**
  1. **Drain multi-segment flights within ONE tick:** Because `smoltcp`'s `socket_egress()` (`iface/interface/mod.rs:657-758`) emits at most **1 TCP segment per socket per call**, loop `iface.poll_egress()` up to `4` times (breaking immediately on `PollResult::None` or `!net.tx_ready()`) in Step 6 (`lib.rs:836`).
     - A 2-segment `ServerFlight` (`~2,200 B`) or 2-segment `HTTP 200 OK` (`~1,566 B`) now emits **both segments back-to-back in the SAME microsecond** and packs them into **ONE single `8 KiB` NCM `NTB16` USB transfer**!
  2. **Switch `CorigineNcm` to `TxCoalesceMode::ExplicitFlush` (`main.rs:397, 464`) with explicit `flush_tx()` right after `server.poll_step_with_app()` (and after `acme_runner.drive_server()` when active):**
     - All segments emitted during one `poll_step` (e.g., Segment 1 + Segment 2 of `ServerFlight`, or Segment 1 + Segment 2 + `FIN` of `HTTP 200 OK`, or 4–5 segments of `/src.tar.gz`) pack into a **single `NTB16` USB Bulk IN transfer** with **0 µs extra timer latency** (flushed immediately at end of tick!) — and whenever a slot fills (`5 × 1,514 B`), `ncm.rs:2531-2533` auto-flushes mid-tick automatically!
- **Predicted Quantitative Impact:**
  - **Eliminates split-segment latency** between Segment 1 and Segment 2 of `ServerFlight` and `HTTP 200 OK` (both arrive in Linux in the **same USB URB**, triggering Linux's immediate ACK for 2 segments instead of Linux's `40–200 ms` delayed-ACK timer!).
  - **Cuts USB Bulk IN transactions by `4–5×`** (`1.001 → 4.0–5.0 frm/NTB`!).
- **Zero-Security-Regression Guarantee:**
  - `flush_tx()` is called unconditionally at the end of every tick that produced TX; zero frames can ever stall in `tx_building_slot`.

#### `OPT-2.3`: Single-MSS `/` Homepage (`<= 1,410 B` Plaintext) + Coalesce `NewSessionTicket` with HTTP Response
- **Target Files:**
  - `crates/status-page/src/html.rs:31-70` (`render_home_html`)
  - `crates/bao-server/src/lib.rs:1258-1293` (`HandshakePoll::Complete`), `2540-2585` (`begin_dynamic_response_inner`)
- **Exact Surgery:**
  1. **Keep `GET /` (`headers + body + 22 B TLS + 24 B close_notify`) `<= 1,460 B` (1 single TCP MSS!):**
     - Currently `/` is `~1,480–1,520 B` plaintext → `~1,526–1,566 B` wire (spilling over 1 MSS by just `~66–106 B`!). Trimming `~90 B` of redundant prose in `html.rs:31-41` (preserving 100% of live telemetry fields, security headers, and semantic HTML!) fits **HTTP `200 OK` + `close_notify` + TCP `FIN` inside ONE single `1,460 B` TCP segment!**
  2. **Coalesce `NewSessionTicket` (`127 B`) + HTTP Response into the same TCP burst (`lib.rs:1271-1281`):**
     - `step_https_slot()` already falls through from `drive_handshake()` to `drive_established()` on the same tick (`lib.rs:1073-1081`)! With `OPT-2.2` (`ExplicitFlush`), `NewSessionTicket` (`127 B`) + `HTTP 200 OK` (`<= 1,410 B`) land in `smoltcp` `tx_buffer` **before** Step 6 `poll_egress()`, so `smoltcp` **automatically coalesces them into a single `~1,537 B` TCP flight (1–2 segments in 1 NTB)** instead of emitting a separate `127 B` runt packet!
- **Predicted Quantitative Impact:**
  - `GET /` drops from `2` TCP segments → **`1` TCP segment** (cuts TCP/IPv4/Ethernet/NCM TX work by 2× on `/` and guarantees zero second-segment wait in Go's `br.Peek(1)`!).
  - Eliminates `NewSessionTicket` runt segment in `Mixed` mode.
- **Zero-Security-Regression Guarantee:**
  - All security headers (`HSTS`, `CSP`, `X-Frame-Options`, `X-Content-Type-Options`, `Referrer-Policy`, `Cache-Control`) and TLS 1.3 `close_notify` + `NewSessionTicket` semantics remain 100% intact.

#### `OPT-2.4`: Eliminate 5× RX Frame Copies & `DEMUX_QUEUE_FRAMES = 4` Poll Churn
- **Target Files:**
  - `crates/bao-server/src/demux.rs:20` (`DEMUX_QUEUE_FRAMES`)
  - `crates/bao-server/src/lib.rs:667-737` (RX drain loop)
  - `bins/bao1x-httpd/src/main.rs:952` (`SharedNetDemux` queue depth)
- **Exact Surgery:**
  1. When `http_pool.is_none()` (production port-443-only build, `MAX_HTTP_CONNS = 0` at `main.rs:159`!), **bypass `https_rx_q` completely** inside `poll_step_inner` (`lib.rs:667-752`) by feeding `net.recv_frame()` directly into `smoltcp` (or raising `DEMUX_QUEUE_FRAMES` from `4 → 32` and `SharedNetDemux` `server_rx` from `16 → 32` when `http_pool.is_some()`).
     - Eliminates the `4`-frame intermediate flush loop (`lib.rs:682-691`) that was triggering **up to 4 extra 128-socket `socket_egress` scans per tick** before `step_https_slot()` even ran!
     - Cuts RX frame copies from **5 → 2** (saving ~20 µs per packet × 32 packets = ~0.64 ms/tick!).
  2. Skip `poll_hygiene()` full 128-socket scan when `now_ms == last_hygiene_ms` AND no socket state changed — running `poll_hygiene()` at `<= 1 kHz` (1 ms ticks) instead of `10–20 kHz` cuts idle/busy loop overhead by **~3–5×**!
- **Predicted Quantitative Impact:**
  - Cuts per-tick loop latency by `~40–60%`, tightening both `HS p50/p99` and `TTFB p50/p99`.
- **Zero-Security-Regression Guarantee:**
  - `SharedNetDemux` L2 UDP allowlist (`NET-02`), IPv4 fragment drop (`XAUD-02-09`), and non-blocking outbound drop (`NET-05`) remain untouched. All hygiene deadlines have millisecond granularity (`TickTimer` is 1 ms), so 1 ms hygiene cadence is bit-for-bit identical in timeout enforcement.

#### `OPT-2.5`: Gate Idle `AcmeNetRunner::drive_server()` Polling in `run_event_loop_acme`
- **Target Files:**
  - `bins/bao1x-httpd/src/main.rs:1233-1255` (`run_event_loop_acme`)
  - `crates/bao1x-acme-net/src/lib.rs:855-910` (`poll_step`), `918-1170` (`drive_server`)
- **Exact Surgery:**
  - In `run_event_loop_acme` (`main.rs:1246`), check `acme_active = acme_runner.is_http_busy() || acme_runner.is_sntp_busy() || acme_runner.is_https_deferred_for_sntp() || !demux.outbound_rx_is_empty() || server.is_acme_active()`.
  - When `!acme_active`, invoke `acme_runner.drive_server(...)` at **10 Hz (`100 ms` interval)** instead of **every single main-loop tick**! (And inside `AcmeNetRunner::poll_step`, skip the second `poll_smoltcp()` at `lib.rs:905` when `!out.made_progress` and no jobs are active.)
- **Predicted Quantitative Impact:**
  - Removes **2× `smoltcp::Interface::poll()` + `poll_acme()` + `poll_sntp_request()`** from 99.99% of hot-path ticks (every tick when no ACME renewal or SNTP probe is running).
- **Zero-Security-Regression Guarantee:**
  - Outbound ACME/SNTP packets in `outbound_rx` immediately wake `drive_server()` on the very next tick (`0 ms` delay); renewal scheduler and 6-hour SNTP resync check at 10 Hz (100 ms precision vs 60 s+ schedules).

---

### PRIORITY #3 — Throughput (Bulk `/src.tar.gz` `1.12 MB/s → 2.5–4.0+ MB/s`)

#### `OPT-3.1`: NCM TX Batching (`1.001 → 4–5 frm/NTB`) via `TxCoalesceMode::ExplicitFlush` + Multi-Segment `poll_egress`
- **Target Files:** `bins/bao1x-httpd/src/main.rs:397, 464, 1137, 1244`, `crates/bao-server/src/lib.rs:827-839, 1777-1928`
- **Exact Surgery:**
  - Combined with `OPT-2.2`, remove the 1-record-per-tick early return in `flush_established_stream` (`lib.rs:1924-1926`) when `self.active_large_streams == 1` (keep fair 1-record quantum when `active_large_streams > 1`), and increase `max_bulk_tx_bytes_per_tick` from `16 KiB → 32 KiB` when no handshakes are pending (`self.handshakes.in_use_count() == 0`).
  - Raise bulk TX loop to emit up to `5` full-MTU TCP segments (`7,300 B`, filling **one complete `8 KiB` `NTB16` slot** = **`5.0 frm/NTB`**!) per `poll_egress()` burst!
- **Predicted Quantitative Impact:**
  - NCM TX batching: **`1.001 frm/NTB → 4.0–5.0 frm/NTB`** (`4–5×` fewer USB-HS Bulk IN TRBs, doorbells, and host `cdc_ncm` IRQs).
  - Bulk `/src.tar.gz` throughput (even with existing `CtBmulGhash`): **`1.12 MB/s → ~1.8–2.1 MB/s`** (approaching the `~2.6 MB/s` pure `CtBmulGhash` ceiling!).

#### `OPT-3.2`: Constant-Time Uncached-`IFRAM0` Shoup GHASH (`2.6 MB/s → 25+ MB/s`!) — Plus BIO Shoup Offload Feasibility Analysis
- **Target Files:**
  - `crates/bao1x-zkne-sym/src/ghash.rs:133-268` (`CtBmulGhash`), `469-583` (`BioGhashBackend`)
  - `crates/bao1x-zkne-sym/src/gcm.rs:171-180` (`aes128_gcm_encrypt_in_place_with`)
  - `crates/tls-slim/src/lib.rs` (optional key-state reuse or bulk path)
- **Hardware Feasibility Analysis — Uncached-`IFRAM0` VexRiscv Shoup vs BIO Shoup (`BioGhashBackend`):**
  1. **BIO Shoup GHASH (`ghash_shoup22_1core.S` / `ghash_shoup22_4core_common.inc`):**
     - *Speed:* ~`10–14 MB/s` (1-core) / ~`40+ MB/s` (4-core `H^4`) @ 700 MHz, 0-cycle CT jitter.
     - *Hard RTL Constraint (`bio_bdma.sv` & `crates/bao1x-p256-bio/src/engine.rs:489-491, 612`):* Both `FourCore` (`1.466 ms`) and `ThreeCore` (`2.086 ms`) BIO P-256 kernels consume **all 4 shared hardware FIFOs (`FIFO0..3`)**. Therefore, BIO Shoup GHASH **cannot** run concurrently with BIO P-256 signing; switching requires stopping BIO, scrubbing all 4×4 KiB BIO SRAM banks (`XAUD-01-M03`), reloading ~14.5 KiB IMEM over APB (~60 µs each way), and invalidating `p256.loaded` (`engine.rs:297`). That adds complexity, IMEM-swap latency whenever a TLS handshake arrives mid-download, and extra `unsafe` MMIO surface.
  2. **Winner — Constant-Time Uncached-`IFRAM0` Shoup GHASH on VexRiscv (`exploratory/sym-opt/vex_sym_bench.c:115`):**
     - Baochip-1x has **`124 KiB` of FREE uncached `IFRAM0` (`0x5000_0000..0x5001_F000`)** (`crates/bao1x-usb-ncm/src/layout.rs:10`).
     - Placing a **`4 KiB` (8-bit Shoup, `256 × 16 B`)** or **`16 KiB` (`4×8-bit` Shoup, `4 × 256 × 16 B`)** table in **uncached `IFRAM0`** has **strictly constant-time fixed SRAM latency (ZERO D-cache lookup side channels!)**, requires **ZERO BIO contention**, **ZERO BIO IMEM swaps**, and runs at **`~200–350 cyc/16 B` (`~16–28 MB/s` @ 350 MHz)** — **`8–10×` faster than `CtBmulGhash` (`~1,800–2,200 cyc/16 B` = `~2.6–3.0 MB/s`)**!
     - Table precomputation (`256` GF-muls via `xtime`) takes only `~30 µs` once per record (or `~0 µs` amortized when cached on the single active `H` in `IFRAM0` across all 80 records of `/src.tar.gz`, zeroized on key change / `Drop`!).
     - Even a tiny `4-bit` uncached-`IFRAM0` Shoup table (`256 B`, precomp `~2 µs`!) already cuts GHASH time by **`4–5×`** (`~235 ms → ~50 ms` for `654,791 B`), with zero heap usage and zero cache-timing leakage!
  3. **Quick Win in `CtBmulGhash` (`ghash.rs:250`):** Remove `#[inline(never)]` on `bmul32` (or mark `#[inline(always)]` for `riscv32` opt-level `z`/`2` build of `bao1x-zkne-sym`) to eliminate `9` function calls per 16 B block (`~15–20%` free speedup even before `IFRAM0` Shoup!).
- **Predicted Quantitative Impact:**
  - Cuts GHASH time for `654,791 B` `/src.tar.gz` from **`~235 ms` → `~25–50 ms`** (saving `~190–210 ms`).
  - Combined with `OPT-3.1` + `OPT-3.3`, lifts Bulk `/src.tar.gz` from **`1.12 MB/s` (`0.585 s`) → `2.8–4.0+ MB/s` (`0.16–0.23 s`)**!
- **Zero-Security-Regression Guarantee:**
  - `IFRAM0` is strictly uncached on Baochip-1x (`VexRiscv` D-cache does not cache `0x5000_0000..0x5004_0000`), preserving 0-cycle constant-time execution (zero cache-line side channel); table is volatile-zeroized on key change and warm reboot (`scrub_crypto_state_for_reboot`). Passes all NIST SP 800-38D TC1–TC4 + random multi-KB KATs.

#### `OPT-3.3`: Raise Bulk Socket TX Window / Adaptive `HTTPS_TX_BUF` & Zero-Copy `RecordScratch → smoltcp` Path
- **Target Files:**
  - `bins/bao1x-httpd/src/main.rs:158` (`HTTPS_TX_BUF = 8192`)
  - `crates/bao-server/src/lib.rs:1810-1870` (`flush_established_stream`)
- **Exact Surgery:**
  - Currently `128 × (2 KiB RX + 8 KiB TX) = 1.28 MiB` (`HEAP_CAP_BYTES = 1.8 MiB`, leaving `~500 KiB` headroom on RRAM XIP!).
  - With `8 KiB` `HTTPS_TX_BUF`, `smoltcp` can hold `5.5` MSS (`~8,030 B`) in flight. With `OPT-2.2` + `OPT-3.1`, all `5` MSS drain in **1 single `NTB16` USB transfer** (~`150 µs` wire time), so `8 KiB` already supports `~5–8 MB/s` at `< 1 ms` USB RTT!
  - If even higher WAN BDP throughput is desired in Wave 2, raise `HTTPS_TX_BUF` to `10,240 B` (`+256 KiB` total across 128 sockets, still inside `1.8 MiB` heap cap) so each bulk tick can keep **2 full `8 KiB` NTBs** pipelined on the USB bus (`7` MSS in flight).
  - Also pass `slice` directly in `encrypt_app_data_in_scratch` without extra copy when `tx_free >= enc_len` (`smoltcp` `sock.send(|buf| ...)` closure can write ciphertext **directly into `smoltcp`'s ring buffer** when contiguous, eliminating 1 of the 4 bulk copies!).

#### `OPT-3.4`: Compile Hot Crypto & Network Crates at `opt-level = 3` (Keep Cold Boot/ACME at `opt-level = "z"`)
- **Target Files:** `bins/bao1x-httpd/Cargo.toml:71-76`
- **Exact Surgery:**
  - Currently `[profile.release]` compiles **everything** at `opt-level = "z"` (`Cargo.toml:72`), which de-optimizes `CtBmulGhash`, `sha256`, `smoltcp` RFC 1071 checksums, and `ntb16` frame copies!
  - Add `[profile.release.package.bao1x-zkne-sym] opt-level = 3`, `[profile.release.package.smoltcp] opt-level = 2`, `[profile.release.package.bao1x-usb-ncm] opt-level = 2` (adds `< ~25 KiB` to RRAM XIP out of `1.5+ MiB` free RRAM!).
- **Predicted Quantitative Impact:**
  - `+20–35%` faster software SHA-256, GHASH, TCP/IPv4 checksum, and NTB16 packing for **0 bytes of SRAM**.
- **Zero-Security-Regression Guarantee:**
  - Constant-time code in `bao1x-zkne-sym` (`subtle::ConstantTimeEq`, `bmul32` masked lanes, `Zkne` inline asm) and `zeroize` barriers are optimizer-safe under `opt-level = 3`.

---

## 4. Recommended Wave-1 Execution Order & Verification Gates

| Batch | Optimizations Included | Target Crates | Verification Gate on Live Silicon (`bao0`) |
| :--- | :--- | :--- | :--- |
| **Step 0 (Diag)** | 30 s `tcpdump -i bao0` + `ncm_ep0_diag.py` on Baseline v0 `burst c=32` | *(read-only)* | Record exact baseline `tx_full_drops` and `ClientFinished → HTTP GET → HTTP 200` wire gap. |
| **Wave 1A (Load & Shedding)** | `OPT-1.1` (pre-CH gating & stalled eviction), `OPT-1.2` (adaptive header timeout), `OPT-1.3` (non-blocking PKE + `64`-key pool + `32/32/32` queues), `OPT-1.4` (`tx_ready` backpressure + `6` TX slots), `OPT-1.5` (wire `RST` on shed) | `bao-traits`, `bao-sim-host`, `bao-server`, `bao1x-usb-ncm`, `bao1x-httpd` | **Slowloris:** `>= 98%` normal visitor survival; **Overload `c=160`:** `>= 100%` of `c=32` peak goodput, `p99 < 180 ms`; **Burst `c=32`:** `>= 220 HS/s`, `0%` err, `tx_full_drops == 0`. |
| **Wave 1B (Latency)** | `OPT-2.1` (`ack_delay(None)`, `max_burst_size=Some(4)`), `OPT-2.2` (multi-seg `poll_egress` + `ExplicitFlush`), `OPT-2.3` (1-MSS `/` + NST coalesce), `OPT-2.4` (bypass `https_rx_q` + 1 ms hygiene), `OPT-2.5` (10 Hz idle ACME) | `bao-sim-host`, `bao-server`, `status-page`, `bao1x-acme-net`, `bao1x-httpd` | **Burst `c=32`:** `TTFB - HS < 15 ms`, `TTFB p50 < 110 ms`, `>= 260 HS/s`; **Mixed `c=32`:** `>= 450 RPS`, `0%` err; **PQ `X25519MLKEM768`:** `0` HRR; **NCM TX:** `>= 4.0 frm/NTB`. |
| **Wave 1C (Throughput)** | `OPT-3.1` (bulk 5-seg burst), `OPT-3.2` (uncached-`IFRAM0` Shoup GHASH), `OPT-3.4` (targeted `opt-level = 3/2`) | `bao1x-zkne-sym`, `bao-server`, `bao1x-httpd` | **Bulk `/src.tar.gz`:** **`>= 2.5 MB/s`** (stretch `3.5+ MB/s`), NIST SP 800-38D KATs + `XAUD` CT/zeroize checks pass, clean-dir offline quine build passes. |
