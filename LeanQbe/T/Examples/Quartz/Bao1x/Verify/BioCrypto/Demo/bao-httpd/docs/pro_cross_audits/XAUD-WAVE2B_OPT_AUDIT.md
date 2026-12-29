# XAUD-WAVE2B-CHECK: Rolling Security & Cryptographic Audit of Wave-2B Optimizations

**Auditor**: XAUD-WAVE2B-CHECK (Cryptographic & Systems Security Auditor)
**Scope (Strictly Read-Only on Source Code)**:
1. **Unified Canonical SHA-256 & HMAC-SHA256 Consolidation**:
   - `crates/bao-traits/src/lib.rs` & `crates/bao-traits/src/sha256.rs`
   - `crates/bao1x-zkne-sym/src/sha256.rs`
   - `crates/tls-slim/src/sha256.rs`
   - `crates/bao1x-p256-bio/src/rfc6979.rs` (& caller integration in `crates/bao1x-p256-bio/src/engine.rs`)
2. **Dynamic Active-Only `smoltcp` `SocketSet` + Pass 1c `age >= 250 ms` Guard**:
   - `crates/bao-sim-host/src/net_pool.rs` (& `smoltcp-0.12.0/src/iface/socket_set.rs`, `src/iface/interface/mod.rs`)
   - All downstream callers (`crates/bao-server/src/lib.rs`, `crates/bao-sim-host/tests/capped_12mib_integration.rs`, `crates/bao-sim-host/examples/hn_sim_demo.rs`)
3. **L2 Pre-`smoltcp` Silent-SYN Overload Gate (`is_pure_tcp_syn`)**:
   - `crates/bao-server/src/demux.rs`
   - `crates/bao-server/src/lib.rs`

**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`):
- `crypto/fipsmodule/sha/sha256.cc.inc`
- `crypto/fipsmodule/digest/md32_common.h`
- `crypto/fipsmodule/hmac/hmac.cc.inc`
- FIPS 180-4, RFC 2104, RFC 4231, RFC 6979, RFC 8446, RFC 791, RFC 9293, Baochip-1x errata `BLEP-001`..`007`.

---

## Executive Verdict

**STATUS: CONVERGED CLEAN (0 CRITICAL / 0 HIGH / 0 significant MEDIUM)**

All three Wave-2B optimization workstreams pass line-by-line cryptographic, memory-safety, panic-freedom, DoS-resilience, and BoringSSL behavioral parity verification. Zero source-code regressions were introduced.

| Severity | Count | Finding IDs |
|---|---:|---|
| **CRITICAL** | 0 | — |
| **HIGH** | 0 | — |
| **MEDIUM** | 0 | — |
| **LOW** | 2 | `XAUD-WAVE2B-L01`, `XAUD-WAVE2B-L02` (defense-in-depth hardening, non-blocking) |
| **INFO** | 2 | `XAUD-WAVE2B-I01`, `XAUD-WAVE2B-I02` (structural/hygiene observations) |

---

## Verification Summary by Audit Track

### Track 1: Canonical `bao-traits::sha256` & Delegations (`bao1x-zkne-sym`, `tls-slim`, `bao1x-p256-bio`)

| Check | Status | Evidence |
|---|---|---|
| `#![forbid(unsafe_code)]` enforced | **PASS** | `crates/bao-traits/src/lib.rs:2`, `crates/tls-slim/src/lib.rs:2`; zero `unsafe` in `bao1x-zkne-sym/src/sha256.rs` (7-line re-export) and `bao1x-p256-bio/src/rfc6979.rs`. |
| FIPS 180-4 constants (`EMPTY_SHA256`, `H_INIT`, `K[0..64]`) | **PASS** | All 8 IVs and all 64 round constants at `crates/bao-traits/src/sha256.rs:18-51` verified bit-for-bit against BoringSSL `crypto/fipsmodule/sha/sha256.cc.inc:45-52, 130-143`. |
| 8-way unrolled compression & 16-word rolling schedule | **PASS** | `sha256_round!` (`sha256.rs:233-246`): `Ch(e,f,g) = g ^ (e & (f ^ g))` and `Maj(a,b,c) = (a & b) | (c & (a | b))` are exact constant-time bitwise identities; rotation order across rounds `0..16` and `16..64` (`sha256.rs:278-309`) and `sha256_schedule_step!` (`(i+1)&15`, `(i+9)&15`, `(i+14)&15`, `i&15`, `sha256.rs:248-261`) match BoringSSL `sha256.cc.inc:146-262`. |
| Streaming `update` / `finalize` / bit-length padding | **PASS** | `buf_len < 64` invariant preserved across arbitrary chunk boundaries (`sha256.rs:90-148`); `total_len.wrapping_mul(8)` wraps mod $2^{64}$ in exact parity with BoringSSL `md32_common.h:85-91`; `idx > 56` two-block spill matches `md32_common.h:143-158`. |
| RFC 2104 / RFC 4231 `hmac_sha256` & `hmac_sha256_slices` | **PASS** | `key.len() > 64` hashes key to 32 B and zero-pads (`sha256.rs:199-205`), `key.len() <= 64` zero-pads directly, matching BoringSSL `hmac.cc.inc:116-146`. Zero panic paths. |
| Constant-time execution | **PASS** | Pure bitwise/rotate/wrapping-add arithmetic; `K[r]` indexed only by public loop counter `r`; `key.len() > 64` branches only on public key length (always 32 B in TLS 1.3 HKDF & RFC 6979 / `HedgeDrbg`). |
| Zeroization (`w`, `buf`, `state`, `ipad`, `opad`, `kh`, `key_block`, `inner_hash`, `Drop`) | **PASS** | `Sha256` is intentionally NOT `Copy` and volatile-zeroizes `state`, `buf`, `total_len`, `buf_len` in `Drop` (`sha256.rs:56-75, 164-169`). `self.buf.zeroize()` runs on every completed partial block (`sha256.rs:102`) and two-block padding spill (`sha256.rs:132`), matching BoringSSL `md32_common.h:102, 160`. `compress_block` unconditionally calls `w.zeroize()` (`sha256.rs:320`). `hmac_sha256_slices` unconditionally zeroizes `kh` (`202`), `key_block` (`215`), `ipad` (`219`), `opad` (`227`), `inner_hash` (`229`), and drops/zeroizes `inner` and `outer`. |
| Delegation & hedged RFC 6979 non-regression | **PASS** | `bao1x-zkne-sym/src/sha256.rs` re-exports directly; `tls-slim/src/sha256.rs:14-16` delegates `hmac_sha256` while preserving `hkdf_expand_label` bounds/zeroization; `bao1x-p256-bio/src/rfc6979.rs:9` delegates `hmac_sha256_slices`/`sha256_slices` with exact RFC 6979 §3.2 + §3.6 parity and intact `HedgeDrbg` ratcheting (`rfc6979.rs:285-325`) and `BioP256SignEngine::new_hedged` (`engine.rs:179-188, 777-787`). |
| Baochip-1x errata & RV32IMAC safety | **PASS** | Zero SCE usage (`BLEP-007`), zero unaligned pointer casts, zero atomics, zero `WFI`/`RRC_CR`, 112 B `Sha256` struct, 64 B rolling stack schedule. |

### Track 2: Dynamic Active-Only `SocketSet` + Pass 1c `age >= 250 ms` Guard (`crates/bao-sim-host/src/net_pool.rs`)

| Check | Status | Evidence |
|---|---|---|
| Zero post-boot heap allocations | **PASS** | `TcpPool::new` pre-allocates `storage: Vec<SocketStorage<'static>> = Vec::with_capacity(config.num_sockets)` (`net_pool.rs:532`), `slots` (`534`), and `standby` (`535-536`). Verified in `smoltcp-0.12.0/src/iface/socket_set.rs:76-90, 124-130`: `SocketSet::add()` always reuses the first `None` entry before calling `push()`, and `SocketSet::remove()` leaves `None` in place. Because `slots[i].handle.is_some() ^ standby[i].is_some()` holds invariantly across all `config.num_sockets` slots, at most `config.num_sockets` sockets can ever reside in `SocketSet`, so `sockets.len() <= storage.capacity()` permanently — **zero reallocations after boot**. |
| Zero leaked handles / un-reset `SocketSlot`s | **PASS** | Only `TcpPool::new`, `mount_standby_slot` (`643-668`), and `park_listening_slot` (`670-682`) mutate `slot.handle` / `standby[idx]`, preserving a strict bijection. `mount_standby_slot` resets all lifecycle fields (`phase`, `connected_at_ms`, `last_activity_at_ms`, `active_since_ms`, `handshake_done`, `handshake_started`, `pending_rst`, `last_rx_queued`, `last_tx_queued`) and guarantees `tcp::State::Listen`. `park_listening_slot` is invoked only from `maintain_listen_pool` (`752-761`) on `phase == Listening && !pending_rst && sock.state() == State::Listen`. `replenish_listen_pool` runs on every `PollIngressSingleResult::SocketStateChanged` (`832, 861`, which `smoltcp 0.12.0` returns on every non-empty frame at `interface/mod.rs:640`), preventing listener starvation during bursts `> STANDBY_LISTENERS (8)`. `debug_assert_eq!` at `1594-1601` cross-checks both `active_conns_count` and `live_mounted_count == self.sockets.iter().count()`. |
| Zero `Option::unwrap()` panic paths | **PASS** | Zero `.unwrap()`/`.expect()` in `net_pool.rs:1-1664`. `socket()` (`799-802`), `socket_mut()` (`805-808`), `close_slot`, `recycle_emitted_rsts`, `recv_slot`, `send_slot`, `finish_and_close`, `abort_for_rst`, `abort_and_relisten_raw`, and `poll_hygiene_inner` all handle `Option<SocketHandle>` via `let Some` / `?`. All callers in `bao-server/src/lib.rs`, `capped_12mib_integration.rs`, and `hn_sim_demo.rs` safely match `Option`. |
| Pass 1c `age >= 250 ms` stops slowloris cleanly | **PASS** | Pass 1 counts `stalled_pre_ch_count` for `!handshake_done && !handshake_started && age >= 250 ms` (`net_pool.rs:1289-1294`), and Pass 1c (`1388-1419`) sheds excess stalled pre-CH slots down to `max_pre_ch` (`num_sockets / 4`) with wire TCP `RST` via `shed_slot` (even during same-ms `sync_ingress_hygiene`). Brand-new `0..249 ms` legitimate WAN bursts are not falsely aborted, while slowloris connections are capped at 250 ms (Pass 1c & Pass 3 `> 85%` LRU) and unconditionally reaped at 400 ms under `>= 75%` load (Pass 2) or 750 ms normal (Pass 1) using non-resettable `connected_at_ms`. |
| `SEC-W4-01` `max_active_request_ms` intact | **PASS** | `HygieneConfig::max_active_request_ms` defaults to `40_000 ms` (`net_pool.rs:75, 96`), `active_since_ms` is armed on `KeepAliveIdle -> Active` (`978, 1263`) and `Handshaking/SynReceived -> Active` (`1028`), cleared on all recycle/idle transitions (`660, 940, 1048, 1086, 1110, 1170, 1204, 1219, 1245`), and enforced via `abort_for_rst` at `net_pool.rs:1299-1307`. |

### Track 3: L2 Pre-`smoltcp` Silent-SYN Gate (`crates/bao-server/src/demux.rs`, `crates/bao-server/src/lib.rs`)

| Check | Status | Evidence |
|---|---|---|
| `#![forbid(unsafe_code)]` preserved | **PASS** | `crates/bao-server/src/lib.rs:2` (`#![forbid(unsafe_code)]` covers `demux.rs` and the entire crate). |
| Panic-free bounds checks on arbitrary malformed/short/fragmented frames | **PASS** | `is_pure_tcp_syn` (`demux.rs:150-185`) checks `frame.len() < 54` (`151`), `ethertype == 0x0800` (`155`), IPv4 version `4` (`159`), `ihl = ((ver_ihl & 0x0f) as usize) * 4` with `ihl < 20` rejected (`162-165`, restricting `ihl` strictly to `20..=60`), non-initial fragments `frag_off != 0` rejected (`167-170`), `proto == 6` (`171`), `tcp_off = 14 + ihl` (in `34..=74`, no overflow), and `frame.len() < tcp_off + 14` (`175`). All subsequent accesses (`tcp_off + 2`, `tcp_off + 3`, `tcp_off + 13`) are provably in-bounds. (See non-blocking `XAUD-WAVE2B-L01` regarding IPv4 `total_len` defense-in-depth.) |
| Never drops established `ACK`/data, ACME, or outbound traffic | **PASS** | Gate is invoked ONLY on RX (`demux.rs:370` for single-port `DirectNetDevice`, `lib.rs:727-734` for dual-port demux), NEVER on TX. `(tcp_flags & 0x12) == 0x02` matches `SYN=1, ACK=0` (including ECN SYNs `0xc2`) and NEVER matches `ACK` (`0x10`), `PSH+ACK` (`0x18`), `FIN+ACK` (`0x11`), `SYN+ACK` (`0x12`), `RST+ACK` (`0x14`), `RST` (`0x04`), or `FIN` (`0x01`). ARP (`0x0806`), ICMP/UDP/SNTP/DNS (`proto != 6`), Port-80 HTTP / ACME `HTTP-01` (`dst_port == 80 != https_port`), and inbound replies to outbound ACME v2 HTTPS (`dst_port == ephemeral != 443` and `ACK=1`) always pass untouched. |
| Bounded RX loop & non-latching trigger | **PASS** | Dropped SYNs still decrement `rx_remaining` (`demux.rs:365`) / loop bound `MAX_RX_FRAMES_PER_STEP = 32` (`lib.rs:719`), preventing SYN-flood livelock inside RX polling. `drop_new_syns` (`lib.rs:697-698`) requires BOTH `utilization_pct >= 85` AND `handshakes.in_use_count() >= max_handshakes`, automatically releasing as soon as any in-flight handshake completes or times out. |

---

## Non-Blocking LOW / INFO Findings

### [LOW] `XAUD-WAVE2B-L01`: `is_pure_tcp_syn` Does Not Validate IPv4 `total_len` Before Reading TCP Header Bytes
- **Location**: `crates/bao-server/src/demux.rs:150-185`
- **Reference**: RFC 791 §3.1; `smoltcp::wire::Ipv4Packet::check_len()` (validates `total_len >= header_len` and `buffer.len() >= total_len`).
- **Failure / Edge-Case Scenario**: `is_pure_tcp_syn` is 100% panic-free on arbitrary byte slices, but does not inspect IPv4 `total_len` (`frame[14 + 2..14 + 4]`). If a malformed Ethernet-padded frame arrives with `ihl = 20`, `total_len = 20` (0-byte IP payload), and Ethernet trailer padding to 60 bytes, bytes `tcp_off..tcp_off + 14` come from trailing Ethernet padding rather than an IPv4 payload. This has **no security or liveness impact** because every valid TCP packet satisfies `total_len >= ihl + 20` and `frame.len() >= 14 + total_len`, while any malformed frame failing that check would be dropped by `smoltcp` anyway.
- **Minimal Exact Fix**: Validate `total_len` immediately after verifying `ihl >= 20` in `crates/bao-server/src/demux.rs:165`:
  ```rust
  let total_len = u16::from_be_bytes([frame[14 + 2], frame[14 + 3]]) as usize;
  if total_len < ihl + 14 || frame.len() < 14 + total_len {
      return false;
  }
  ```

### [LOW] `XAUD-WAVE2B-L02`: Minor State-Reset & Parked-Slot Guard Hygiene in `TcpPool`
- **Location**: `crates/bao-sim-host/src/net_pool.rs:1041-1052`, `crates/bao-sim-host/src/net_pool.rs:1166-1175`
- **Reference**: `TcpPool::mount_standby_slot` (`net_pool.rs:655-666`), `TcpPool::recycle_emitted_rsts` (`net_pool.rs:937-946`), `TcpPool::abort_and_relisten_raw` (`net_pool.rs:1106-1115`).
- **Failure / Edge-Case Scenario**:
  1. At `net_pool.rs:1041-1052`, `mark_keepalive_idle(idx, now_ms)` checks `idx < self.slots.len()` without verifying `self.slots[idx].handle.is_some()` (unlike `close_slot`, `recv_slot`, `send_slot`, `finish_and_close`, and `abort_for_rst`). `bao-server` never calls `mark_keepalive_idle` on a parked slot, but an external caller doing so could increment `active_conns_count` on a parked slot that Pass 1 skips, tripping `debug_assert_eq!` at line `1594`.
  2. At `net_pool.rs:1166-1175`, the `tcp::State::Listen` fast-path resets `phase`, `active_since_ms`, `handshake_done`, `handshake_started`, and `pending_rst`, but leaves `connected_at_ms`, `last_activity_at_ms`, `last_rx_queued`, and `last_tx_queued` untouched if an external caller bypassed `TcpPool` methods to re-listen a socket directly via `socket_mut`.
- **Minimal Exact Fix**:
  1. At `net_pool.rs:1042`: guard `if self.slots.get(idx).and_then(|s| s.handle).is_some() { ... }`.
  2. At `net_pool.rs:1168-1174`: also reset `slot.connected_at_ms = 0; slot.last_activity_at_ms = 0; slot.last_rx_queued = 0; slot.last_tx_queued = 0;`.

### [INFO] `XAUD-WAVE2B-I01`: `SocketSet::remove` High-Water-Mark `Vec` Length Behavior
- **Location**: `crates/bao-sim-host/src/net_pool.rs:532-533, 670-682` (`smoltcp-0.12.0/src/iface/socket_set.rs:76-90, 124-130`)
- **Observation**: Pre-allocating `Vec::with_capacity(config.num_sockets)` guarantees **zero post-boot heap allocations** because `SocketSet::add` reuses vacated `None` slots before pushing and `live_mounted_count <= config.num_sockets`. Note that `SocketSet::remove` sets `inner = None` without shrinking `Vec::len()`, so after a peak of `M` concurrent sockets drains back to `8`, `smoltcp`'s `items()` iterator skips `M - 8` `Option::None` checks in O(1) each rather than polling `M - 8` TCP state machines. No correctness or allocation concern.

### [INFO] `XAUD-WAVE2B-I02`: Return-Value Stack Temporaries in `Rfc6979Drbg` / `HedgeDrbg`
- **Location**: `crates/bao1x-p256-bio/src/rfc6979.rs:220-229, 249-253, 304-316`
- **Observation**: Unchanged from pre-Wave-2B: `hmac_sha256_slices` / `sha256_slices` return `[u8; 32]` by value which is moved into `self.k` / `self.v` / `self.key` (all volatile-zeroized on overwrite and on `Drop`). All internal SHA-256 and HMAC intermediates (`w`, `buf`, `state`, `kh`, `key_block`, `ipad`, `opad`, `inner_hash`, `inner`, `outer`) are unconditionally volatile-zeroized inside `bao_traits::sha256`.

---

## Test Execution Verification (Read-Only)

All unit and interop suites covering Wave-2B changes were executed cleanly with **0 failures**:
- `bao-traits` (`sha256::tests::*`): **4 passed** (FIPS 180-4 KATs, 1M `'a'`, streaming/slice boundary invariance, RFC 4231 HMAC-SHA256 KATs, `size_of::<Sha256>() <= 112` & zeroize)
- `bao1x-zkne-sym` (`sha256` KATs): **2 passed**
- `tls-slim` (`tests/openssl_interop.rs`): **17 passed** (OpenSSL 3.x TLS 1.3 handshake/resumption/KeyUpdate/ACME/PQ/fuzz/BoringSSL diff suites)
- `bao1x-p256-bio` (`rfc6979_appendix_a25_exact_k_and_low_s`): **1 passed**
- `bao-sim-host` (`net_pool::tests::*`): **9 passed** (including `opt2b_dynamic_socket_set_standby_pool_and_pass1c_age_guard`, `sec_w4_01_max_active_request_ms_and_is_listening_fast_path`, `opt2a_poll_egress_burst_breaks_on_zero_tx_and_tracks_pending`, `net03_syn_rcvd_cap_and_fast_reap`, `opt11_pre_clienthello_hygiene_and_opt15_wire_rst_emission`)
- `bao-server` (`demux::tests::*`): **2 passed** (including `opt2b_l2_silent_syn_gate_drops_pure_syn_and_passes_ack_data`)
