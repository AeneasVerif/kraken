# Security, Design & Dependency Review: Network Stack, Allocator, USB-NCM & External Crates (`REV-1`)

**Target:** `bao-httpd` (`bins/bao1x-httpd`, `crates/bao-server`, `crates/bao-sim-host`, `crates/bao1x-acme-net`, `crates/bao1x-outbound`, `crates/bao1x-usb-ncm`)
**Target ISA / Constraints:** Baochip-1x (`riscv32imac-unknown-none-elf`), `no_std + alloc`, 2 MiB Main SRAM (`36 KiB` `.stack` in release ELF / `32 KiB` design budget), 128 KiB `IFRAM1` DMA aperture, 50 s hardware WDT, `opt-level = "z"`, `lto = true`, `panic = "abort"`.
**Scope:** Deep code & design audit of `smoltcp` 0.12 integration, `CappedSlabArena` / `CappedAllocator`, non-Baochip external `crates.io` dependencies, and `bao1x-usb-ncm` + `ncm_reboot`.

---

## Executive Summary & Findings Index

| ID | Severity | Component | Summary |
|---|---|---|---|
| **NET-01** | **CRITICAL** | `bao-sim-host`, `bao1x-outbound`, `bao1x-acme-net`, `smoltcp 0.12` | `IfaceConfig::random_seed` left at `0` (or weak `now_ms ^ mac`); `smoltcp` uses non-cryptographic `sPCG32` -> predictable TCP ISNs, DNS TXIDs & ephemeral ports |
| **NET-02** | **CRITICAL** | `smoltcp 0.12` (`socket-dns`), `bao1x-acme-net` | `smoltcp::socket::dns::Socket::accepts()` unconditionally accepts UDP responses from **any IP** with `src_port == 5353` (even with `socket-mdns` disabled), enabling off-path DNS cache poisoning |
| **ALLOC-01** | **CRITICAL** | `bao-sim-host` (`capped_alloc.rs`) | `CappedSlabArena::with_lock` creates `&mut [u8; CAP]` over the entire heap on every `alloc`/`dealloc`/`stats` call -> **Stacked/Tree Borrows aliasing UB** under LTO |
| **USB-01** | **CRITICAL** | `bao1x-httpd` (`ncm_reboot.rs`) | Unauthenticated remote reboot to `boot1` UF2 bootloader via cleartext `UDP/9999` magic `BAO_REBOOT_BOOT1!` (no auth, no src IP/MAC/checksum check) |
| **NET-03** | **HIGH** | `bao-sim-host` (`net_pool.rs`), `smoltcp 0.12` | SYN-flood saturation (85 pps HTTPS / **5.3 pps** Port 80) + established slow-read pinning (`Active` sockets immune to Pass 2/3 eviction) |
| **NET-04** | **HIGH** | `smoltcp 0.12` (`socket/tcp.rs`) | Missing RFC 5961 §3.2 exact-SEQ RST check: accepts any RST inside the 2–4 KiB RX window, amplifying predictable ISNs into blind TCP RST DoS |
| **NET-05** | **HIGH** | `bao1x-acme-net` (`lib.rs`) | `SharedNetDemux::pump_rx` head-of-line blocks Port-443 HTTPS whenever 4-slot `outbound_rx` fills (4 UDP packets stall HTTPS); `step_sntp` drops active SNTP job on any spoofed 48 B UDP packet to fixed port `49200` |
| **NET-06** | **HIGH** | `bao1x-acme-net` (`sni_guard.rs`) | First-visit domain squatting / permanent TOFU lock hijack: before first cert provisioning, any attacker pointing `evil.com -> device_ip` locks `locked_domain` + RRAM permanently |
| **ALLOC-02** | **HIGH** | `bao-sim-host` (`capped_alloc.rs`), `bao1x-acme-net` (`tls_provider.rs`) | Bare `AtomicBool` / `spin::Mutex` / `spin::RwLock` without IRQ masking -> permanent single-core M-mode deadlock if any ISR/trap allocates or touches `ACTIVE_SYM` |
| **USB-02** | **HIGH** | `bao1x-usb-ncm` (`ncm.rs`) | Permanent RX/TX DMA slot leak on `BackendEvent::XferError` (4 transient USB errors wedge `EP2` permanently) + silent RX slot leak if `ready_rx_fifo` is full |
| **USB-03** | **HIGH** | `bao1x-usb-ncm` (`ncm.rs`) | Event TRB `evt.dw0` dereferenced via `read_volatile` without 16-byte alignment check or per-ring bounds check (accepts pointers into RX payload buffers); release `rx_slot_slice`/`tx_slot_slice_mut` omit runtime bounds checks |
| **DEP-01** | **HIGH** | `bao1x-acme-net` (`rustls` + `webpki` + `p384`) | Measured RV32IMAC call-chain stack depth reaches **~22–25+ KiB** during 3–4 cert P-384 chain verification (recursive `build_chain_inner` 1,904 B/level + `ProjectivePoint<NistP384>::mul` 3,136 B + `driftsort_main` 4,128 B) vs 32–36 KiB stack; `bao1x-acme-net` adds `425 KiB` `.text+.rodata` |
| **NET-07** | **MEDIUM** | `bao-sim-host` (`net_pool.rs`), `smoltcp 0.12` | `abort_and_relisten` suppresses TCP RST (resets `tuple = None` before `poll`), leaving evicted clients & `ravenna` `conntrack` entries open |
| **NET-08** | **MEDIUM** | `bao-server` (`demux.rs`), `bao1x-acme-net` (`lib.rs`) | `TxToken::consume` clamps `len.min(MAX_FRAME_LEN)` instead of rejecting -> triggers `smoltcp` `wire/ethernet.rs:302` panic if oversized frame emitted |
| **NET-09** | **MEDIUM** | `bao1x-acme-net` (`tls_provider.rs`, `http.rs`) | Global `Sha256Drbg` defaults to hardcoded zero-entropy seed without `seeded` guard; `ParsedUrl::parse` fails to reject `\r`/`\n` in URL `path` (CRLF header injection); chunked trailer `Vec` thrash |
| **ALLOC-03** | **MEDIUM** | `bao-sim-host` (`capped_alloc.rs`) | `CappedSlabArena` is an `O(F)` first-fit free list (no slab classes) and lacks `GlobalAlloc::realloc` (doubling peak RAM on `Vec` growth); `CappedAllocator::realloc` leaks `live_bytes` on `new_size == 0` |
| **USB-04** | **MEDIUM** | `bao1x-usb-ncm` (`ncm.rs`) | EP0 standard/class request validation gaps (missing direction/`wLength` checks, `w_index as u8` truncation, no EP0 TRB ring free-space tracking, `0xC0/0xBA` vendor diag dumps raw packet bytes) |
| **DEP-02** | **LOW** | `subtle 2.6.1`, `smoltcp 0.12`, `bao1x-acme-net` | `subtle/core_hint_black_box` disabled (volatile stack-spill fallback on RV32); `smoltcp` `DNS_MAX_SERVER_COUNT = 1` silently truncates backup DNS servers; `smoltcp` ARP cache (`8` entries) accepts unauthenticated ARP updates |

---

## 1. Network Stack Audit (`smoltcp` 0.12 + `net_pool.rs` + `bao-server` + `bao1x-acme-net` + `bao1x-outbound`)

### [CRITICAL] NET-01: Unseeded / Weak `smoltcp` PRNG (`random_seed = 0`) + Non-Cryptographic `sPCG32`

* **Locations:**
  * `crates/bao-sim-host/src/net_pool.rs:284-287` (`TcpPool::new` used by `BaoWebServer` Port 443 and Port 80)
  * `crates/bao1x-outbound/src/lib.rs:190` (`OutboundRunner::new`) and `:243` (`dns_tx_seq: 0x4201`) and `:232` (`next_tcp_port`)
  * `crates/bao1x-acme-net/src/lib.rs:291-303` (`AcmeNetRunner::new`)
  * `smoltcp-0.12.0/src/iface/interface/mod.rs:175-182` (`Config::new` defaults `random_seed: 0`)
  * `smoltcp-0.12.0/src/rand.rs:14-24` (`Rand::rand_u32` uses 64-bit `sPCG32`)
  * `smoltcp-0.12.0/src/socket/tcp.rs:991-992, 1771` (`random_seq_no`)
  * `smoltcp-0.12.0/src/socket/dns.rs:300-301` (`txid`, `port`)
* **Root Cause:**
  1. `TcpPool::new()` (`net_pool.rs:284`) and `OutboundRunner::new()` (`bao1x-outbound/src/lib.rs:190`) call `IfaceConfig::new(...)` and **never assign `iface_cfg.random_seed`**, leaving it at `0`. On every boot, `smoltcp` emits the exact same deterministic sequence of TCP Initial Sequence Numbers (ISNs) and IPv4 IDs.
  2. `OutboundRunner` (`bao1x-outbound/src/lib.rs:243, 636`) uses a hardcoded sequential DNS TXID (`0x4201`, `0x4202`, ...) on a **fixed UDP source port (`49200`)** and sequential outbound TCP ports (`49201..=49999`), making DNS cache poisoning trivial for any off-path attacker.
  3. `AcmeNetRunner::new()` (`bao1x-acme-net/src/lib.rs:293-302`) sets `random_seed = now_ms ^ u64::from_le_bytes([mac, ip[2..4]])` using **zero hardware TRNG entropy** (`mac` and `ip` are public constants, `now_ms` at boot has ~10 bits of jitter).
  4. **Structural `smoltcp` 0.12 weakness:** Even with a 64-bit TRNG seed, `smoltcp`'s `Rand` is `sPCG32` (`state = state.wrapping_mul(M).wrapping_add(A)`), a non-cryptographic LCG. An attacker who opens 2–3 TCP connections to Port 443 observes 2–3 consecutive 32-bit ISNs and can invert the 64-bit LCG state to predict **all future TCP ISNs** (enabling blind TCP RST attacks on active HTTPS/HTTP sessions, compounded by **NET-04**, and blind HTTP-01 injection on Port 80).
* **Concrete Fix:**
  1. Add `pub random_seed: u64` to `PoolConfig`, `BaoServerConfig`, `AcmeNetConfig`, and `OutboundConfig`, and populate each from `SymCrypto::fill_random()` (hardware SCE TRNG) in `bins/bao1x-httpd/src/main.rs:init_server` (distinct 64-bit seeds for `https_pool`, `http_pool`, and `AcmeNetRunner`).
  2. Randomize `next_tcp_port` and `local_sntp_port` per request via `sym.fill_random()` (rather than fixed `49200` / sequential `49201+`).
  3. For long-term hardening against LCG state recovery on Internet-facing Port 443/80, patch/vendor `smoltcp`'s `Rand` to use SipHash-2-4 (RFC 6528 keyed `ISN = M(t) + F(local_ip, local_port, remote_ip, remote_port, secret_key)`) or ChaCha/AES-CTR keyed from TRNG.

---

### [CRITICAL] NET-02: `smoltcp::socket::dns` Accepts Unsolicited Port-5353 Responses From ANY IP

* **Locations:**
  * `smoltcp-0.12.0/src/socket/dns.rs:369-378` (`Socket::accepts`) and `:380-460` (`Socket::process`)
  * `crates/bao1x-acme-net/src/lib.rs:338, 1409-1411` (`classify_split_frame` forwards **all** IPv4 UDP packets to `OutboundOnly`)
* **Root Cause:**
  In `smoltcp 0.12.0`:
  ```rust
  pub(crate) fn accepts(&self, ip_repr: &IpRepr, udp_repr: &UdpRepr) -> bool {
      (udp_repr.src_port == DNS_PORT
          && self.servers.iter().any(|server| *server == ip_repr.src_addr()))
          || (udp_repr.src_port == MDNS_DNS_PORT)
  }
  ```
  Even though `bao1x-acme-net/Cargo.toml:19-26` does **not** enable `socket-mdns`, `accepts()` unconditionally accepts UDP packets from **any source IPv4 address** when `src_port == 5353`, and `process()` never verifies that the pending query was an mDNS query or that `ip_repr.src_addr()` matches `self.servers[pq.server_idx]`. Combined with **NET-01** (weak `random_seed` + `sPCG32`), an off-path attacker sending UDP packets from `src_port = 5353` bypasses DNS server IP verification completely to poison ACME API / SNTP / `OnDemandSniGuard` A-record lookups.
* **Concrete Fix:**
  1. In `classify_split_frame` (`bao1x-acme-net/src/lib.rs:1409-1411`), **filter inbound UDP by source IP + port** before delivering to `outbound_rx`: only accept UDP where `(src_ip in dns_servers && src_port == 53)` or `(src_ip == active_sntp_ip && src_port == active_sntp_port)`. Drop all `src_port == 5353` UDP frames.
  2. Enforce matching egress/ingress UDP rules on `ravenna`'s `nftables` (`conntrack` already restricts WAN replies to established flows, so the Baochip-side filter provides defense-in-depth against compromised-host or LAN spoofing).

---

### [HIGH] NET-03: SYN-Flood Saturation & Established Slow-Read Pinning in `TcpPool`

* **Locations:**
  * `crates/bao-sim-host/src/net_pool.rs:556-574` (`syn_rcvd_timeout_ms = 1_500`), `:591-619` (`active_stall_timeout_ms = 5_000`), `:686-708` (Pass 3 LRU eviction)
  * `bins/bao1x-httpd/src/main.rs:89-94` (`MAX_HTTPS_CONNS = 128`, `MAX_HTTP_CONNS = 8`)
  * `smoltcp-0.12.0/src/socket/tcp.rs:411-413` (no SYN cookies; 1 socket per SYN)
* **Root Cause:**
  1. **Half-open SYN flood:** `smoltcp` has no SYN cookies. With `syn_rcvd_timeout_ms = 1_500 ms`:
     * **Port 443 (`128` sockets):** `128 / 1.5 s = 85.3 SYNs/sec` across just 3–5 source IPs (staying beneath `ravenna`'s `nftables` per-IP limit of `30/s`) pins **100%** of HTTPS sockets in `SynReceived`.
     * **Port 80 (`8` sockets):** **`8 / 1.5 s = 5.3 SYNs/sec`** from a single IP pins 100% of Port 80, blocking ACME `HTTP-01` validation and HTTPS redirects.
     * Pass 3 LRU eviction (`net_pool.rs:686-708`) **only evicts `KeepAliveIdle`**, never `SynReceived` or `Closing`; when >85% of slots are `SynReceived`, Pass 3 exits immediately with `0` listening slots remaining.
  2. **Established slow-read / trickle pinning:** After `handshake_done == true`, `net_pool.rs:592-599` resets `last_activity_at_ms = now_ms` on *any* change in `rx_q` or `tx_q` (even 1 byte every 4.9 s). Because `Active` sockets have **no total request wall-clock deadline** and are **exempt from Pass 2 idle timeouts and Pass 3 LRU eviction**, 128 established slow-trickle connections can permanently lock out the entire server.
* **Concrete Fix:**
  1. Tighten `syn_rcvd_timeout_ms` dynamically under load (e.g., `1_500 ms` <50% util -> `350 ms` >75% util), cap max simultaneous `SynReceived` slots (e.g. `<= 25%` of pool, evicting oldest `SynReceived` when exceeded), and include oldest `SynReceived` / `Closing` as fallback victims in Pass 3 when no `KeepAliveIdle` slots exist.
  2. Add a hard per-request active deadline (e.g., `max_active_request_ms = 5_000 ms` from entering `Active`, not reset by 1-byte trickles) to defeat post-handshake slowloris/slow-read.
  3. Prefer `TLS-ALPN-01` over `HTTP-01` (Port 80 is trivially saturated at 5.3 pps) or increase Port 80 pool / shorten Port 80 `syn_rcvd_timeout_ms` to `500 ms`.

---

### [HIGH] NET-04: `smoltcp` 0.12 Violates RFC 5961 §3.2 (Accepts Any In-Window TCP RST)

* **Locations:**
  * `smoltcp-0.12.0/src/socket/tcp.rs:1512, 1630-1637, 1660-1680, 1744-1748`
* **Root Cause:**
  `smoltcp` checks only whether a zero-length RST's `seq_number` falls anywhere within `[window_start, window_end)` (`rx_buffer.capacity()` = 2,048–4,096 bytes) and immediately tears down the connection (`State::Closed`), rather than requiring exact `SEG.SEQ == RCV.NXT` and replying with a Challenge ACK for in-window non-exact RSTs (RFC 5961 §3.2). Conversely, for out-of-window RSTs, `tcp.rs:1679` calls `challenge_ack_reply()`, replying to a RST with an ACK (RFC 5961 forbids sending ACKs in response to RSTs).
* **Impact:** Reduces blind RST search space by `2048×–4096×` (from $2^{32}$ to ~$10^6$ probes), and with **NET-01** makes blind connection termination deterministic in 1 packet.
* **Concrete Fix:** Fix **NET-01** first; consider a minimal local patch to `smoltcp` `tcp.rs` enforcing `repr.seq_number == window_start` for `TcpControl::Rst` and returning `None` (no ACK) on out-of-window RSTs.

---

### [HIGH] NET-05: `SharedNetDemux` Head-of-Line Blocking DoS & Unauthenticated SNTP Abort

* **Locations:**
  * `crates/bao1x-acme-net/src/lib.rs:1463-1491` (`SharedNetDemux::pump_rx`)
  * `crates/bao1x-acme-net/src/lib.rs:916-935` (`AcmeNetRunner::step_sntp`)
* **Root Cause:**
  1. **Head-of-line blocking (`lib.rs:1466-1468`):**
     ```rust
     if self.server_rx.is_full() || self.outbound_rx.is_full() {
         break;
     }
     ```
     `outbound_rx` holds only `DEMUX_QUEUE_FRAMES` (e.g., 4) frames, and `classify_split_frame` routes **every** IPv4 UDP packet to `outbound_rx`. A burst of 4 UDP packets fills `outbound_rx` and causes `pump_rx` to stop draining the physical NIC entirely, stalling all Port-443 HTTPS traffic until `AcmeNetRunner` drains it (and vice versa during an HN flood).
  2. **SNTP DoS (`lib.rs:845, 917-935`):** `step_sntp` `.take()`s `self.sntp_job`, reads `udp_sock.recv_slice(&mut buf)`, **ignores `_meta` (never checks `src_ip == sntp.server_ip` or `src_port == sntp.server_port`)**, and `return;`s on the very first `>= 48`-byte UDP packet even if `parse_response()` fails with cookie mismatch — discarding `self.sntp_job`! One spoofed 48 B UDP datagram to fixed port `49200` aborts SNTP clock sync.
* **Concrete Fix:**
  1. Never halt `pump_rx` when one sub-queue is full: always drain up to `max_frames` from `self.inner`, classify each frame, and drop only if the *destination* sub-queue is full (incrementing a drop counter).
  2. In `step_sntp`, check `meta.endpoint.addr == Ipv4(sntp.server_ip) && meta.endpoint.port == sntp.server_port`, and on `Err(_)` (bad cookie/stratum) `continue;` draining instead of `return;`ing and dropping `self.sntp_job`.

---

### [HIGH] NET-06: First-Visit Domain Squatting / Permanent TOFU Lock Hijack in `OnDemandSniGuard`

* **Locations:**
  * `crates/bao1x-acme-net/src/sni_guard.rs:188-244, 305-308`
  * `crates/bao1x-acme-net/src/lib.rs:689-704, 755-762`
* **Root Cause:**
  On a fresh deployment with `OnDemandSniGuard` enabled and no persisted certificate in RRAM, `locked_domain` is `None`. Any Internet attacker who creates an A record `attacker.example.com -> <Baochip public IPv4>` and sends one TLS `ClientHello` with `SNI = attacker.example.com` passes `is_valid_public_fqdn()`, passes `is_public_unicast_ipv4()`, passes the port-443 hairpin nonce self-check (since DNS points to Baochip!), triggers Let's Encrypt `TLS-ALPN-01` issuance, and invokes `guard.on_acme_succeeded("attacker.example.com")` -> **permanently locking `locked_domain` (and persisting the attacker's cert to RRAM)** before the legitimate operator visits!
* **Concrete Fix:**
  Require either (a) a compile-time/NV-provisioned allowed domain suffix or exact hostname allowlist, or (b) an authenticated operator confirmation / physical button / boot-window provisioning token before permanently locking `locked_domain` in RRAM.

---

### [MEDIUM] NET-07: `abort_and_relisten` Suppresses TCP RST, Leaking Client Wait & `conntrack` Entries

* **Locations:**
  * `crates/bao-sim-host/src/net_pool.rs:497-509` (`abort_and_relisten`)
  * `smoltcp-0.12.0/src/socket/tcp.rs:883-885, 1030-1032, 2362-2366`
* **Root Cause:**
  `sock.abort()` only transitions `state = State::Closed`; `smoltcp` only emits the RST during the next `iface.poll()` if `self.tuple.is_some()`. Because `abort_and_relisten` immediately calls `sock.listen(port)` (which calls `self.reset()` and sets `self.tuple = None`), **zero RST packets are ever transmitted** when shedding handshakes, reaping slowloris, or LRU-evicting idle connections. Remote clients hang until timeout and Linux `conntrack` on `ravenna` retains dead `ESTABLISHED` NAT entries (default 5-day timeout!).
* **Concrete Fix:**
  For `TimeWait` (`net_pool.rs:622-627`), immediate `abort()` + `listen()` without RST is desirable. For `shed_slot`, slowloris reap, and LRU eviction, leave the socket in `State::Closed` for **one** `iface.poll()` tick (so `smoltcp` emits the RST cleanly), then re-`listen()` in Pass 1 (`tcp::State::Closed` branch at `net_pool.rs:535-549` already handles this!). Also tighten `net.netfilter.nf_conntrack_tcp_timeout_established` on `ravenna` (e.g., `120 s`).

---

### [MEDIUM] NET-08: `TxToken::consume` Clamping Can Trigger `smoltcp` Ethernet Emit Panic

* **Locations:**
  * `crates/bao-server/src/demux.rs:208-219` (`DemuxTxToken::consume`)
  * `crates/bao1x-acme-net/src/lib.rs:1308-1319` (`BorrowedTx::consume`)
  * `smoltcp-0.12.0/src/wire/ethernet.rs:302` (`assert!(frame.buffer.as_ref().len() >= self.buffer_len())`)
* **Root Cause:**
  `let clamped = len.min(MAX_FRAME_LEN); let slice = &mut self.buf[..clamped]; f(slice)` silently hands `smoltcp` a buffer shorter than requested `len` if `len > MAX_FRAME_LEN`, which will immediately panic inside `EthernetRepr::emit` (`wire/ethernet.rs:302`) or `dispatch_ethernet` (`debug_assert!`). Currently mitigated because `capabilities().max_transmission_unit <= MAX_FRAME_LEN` and IPv4 fragmentation is off, **except** if an oversized frame ever arrives on RX and triggers an immediate echo reply (e.g., ICMP Echo Request > `1514 B`).
* **Concrete Fix:**
  Reject inbound frames exceeding `self.net.mtu() + 14` (`1514 B`) before queueing in `FrameQueue::push` and `BorrowedNetDevice::receive`, and keep `MAX_FRAME_LEN >= 1536` strictly larger than `capabilities().max_transmission_unit` (`1514`).

---

### [MEDIUM] NET-09: `bao1x-acme-net` Unseeded Default `Sha256Drbg`, URL `path` CRLF Injection & Chunked Trailer Thrash

* **Locations:**
  * `crates/bao1x-acme-net/src/tls_provider.rs:56-100, 172-186`
  * `crates/bao1x-acme-net/src/tls_client.rs:123-126`
  * `crates/bao1x-acme-net/src/http.rs:47-76, 112, 410-430`
* **Root Cause:**
  1. `Sha256Drbg` initializes from the fixed SHA-256 IV (`counter = 1`) with no `seeded: bool` check; calling `BAO_RANDOM.fill()` before `seed_rng()` silently returns deterministic key material (returns `Ok(())` instead of `Err(GetRandomFailed)`). In `TlsClient::new` (`tls_client.rs:123-126`), the 32-byte stack `seed` is never `.zeroize()`d.
  2. `ParsedUrl::parse` (`http.rs:67`) rejects control chars in `host`, but **never validates `path`** for `\r`, `\n`, or spaces (`0x00..=0x20`). A malicious/compromised ACME `Location` URL injects arbitrary HTTP/1.1 headers in `format_acme_http1` (`http.rs:112`).
  3. In `HttpResponseParser::consume_body` (`http.rs:425-428`), partial chunked trailers after `0\r\n` reallocate a new `Vec`, prepend `b"0\r\n"`, and re-parse on every subsequent `feed()` call.
* **Concrete Fix:**
  1. Add `seeded: bool` to `Sha256Drbg`, return `Err(GetRandomFailed)` if `!seeded`, and call `seed.zeroize()` in `TlsClient::new`.
  2. In `ParsedUrl::parse`, reject `path.bytes().any(|b| b <= b' ' || b == 0x7f)`.
  3. Add a `ChunkedTrailers` state to `BodyMode` instead of prepending `b"0\r\n"` and reallocating `self.buf`.

---

### Verified Safe / Bounded `smoltcp` 0.12 Behaviors (Measured Against Source)

* **IPv4 Fragmentation:** `proto-ipv4-fragmentation` is **disabled** across all crates. Verified in `smoltcp-0.12.0/src/wire/ipv4.rs:567-571`: `Ipv4Repr::parse` cleanly returns `Err(Error)` for any packet with `more_frags() || frag_offset() != 0`. **Zero fragmentation-bomb risk.**
* **TCP OOO Reassembly:** `ASSEMBLER_MAX_SEGMENT_COUNT = 4` (`smoltcp-0.12.0/build.rs:15`, `src/storage/assembler.rs`). Reassembly operates strictly in-place inside each socket's pre-allocated `rx_buffer` (`2048 B`) with at most 4 hole descriptors — excess OOO fragments are cleanly dropped (`TooManyHolesError`) with zero heap allocation.
* **ARP Cache (`IFACE_NEIGHBOR_CACHE_COUNT = 8`):** `smoltcp-0.12.0/src/iface/interface/ipv4.rs:285-296` populates the neighbor cache from any in-subnet ARP request/reply and evicts the earliest-expiring entry (`neighbor.rs:126-132`). Because `bao0` is a point-to-point `/30` USB link (`10.77.0.2/30 <-> 10.77.0.1/30`), LAN ARP spoofing is bounded to the USB host; however, because `BaoWebServer` (HTTPS + HTTP) and `AcmeNetRunner` run 2–3 separate `Interface` instances, ARP frames are replicated to all (`FrameRoute::Both` / `SplitRoute::Both`) while suppressing duplicate ARP replies.

---

## 2. Allocator Audit (`crates/bao-sim-host/src/capped_alloc.rs`)

### [CRITICAL] ALLOC-01: `CappedSlabArena::with_lock` Triggers Aliasing UB on Every Allocation/Deallocation

* **Location:** `crates/bao-sim-host/src/capped_alloc.rs:437-440`
  ```rust
  let state = unsafe { &mut *self.state.get() };
  let base = unsafe { (*self.buf.get()).0.as_mut_ptr() };
  ```
* **Root Cause:**
  `(*self.buf.get()).0.as_mut_ptr()` dereferences `*mut AlignedBuf<CAP>` and invokes `slice::as_mut_ptr(&mut self)`, creating a temporary **exclusive `&mut [u8; CAP]`** spanning the entire `1.15 MiB` / `1.44 MiB` heap backing array on **every single `alloc()`, `dealloc()`, and `stats()` call**! Under Rust's Stacked Borrows / Tree Borrows aliasing model and LLVM `noalias` + full LTO (`bins/bao1x-httpd/Cargo.toml:54-56`), materializing `&mut [u8; CAP]` invalidates all live `Box`/`Vec`/`Arc` pointers currently allocated out of `self.buf` — immediate **Undefined Behavior** (fails Miri immediately and risks silent LLVM miscompilation).
* **Concrete Fix:**
  Replace line 438 with pure raw-pointer projection that never creates a reference to `AlignedBuf`:
  ```rust
  let base = self.buf.get().cast::<u8>();
  ```
  Additionally, preserve pointer provenance inside `ArenaState` (use `base.wrapping_add(offset)` / `strict_provenance` offsets relative to `base` rather than integer-to-pointer casts `addr as *mut FreeNode` on lines `261, 309, 327, 356, 362`) and validate `CappedSlabArena` under `cargo miri test`.

---

### [HIGH] ALLOC-02: Bare Spinlocks Without IRQ Masking -> Deadlock Risk on Single-Core M-Mode

* **Locations:**
  * `crates/bao-sim-host/src/capped_alloc.rs:429-442` (`CappedSlabArena::with_lock`)
  * `crates/bao1x-acme-net/src/tls_provider.rs:103, 154, 158, 168, 173, 183` (`spin::Mutex`, `spin::RwLock`)
* **Root Cause:**
  `CappedSlabArena` uses a bare `AtomicBool` spinlock and `tls_provider.rs` uses `spin::Mutex`/`RwLock` without masking interrupts (`mstatus.MIE`). On single-core Baochip-1x M-mode, if any interrupt handler (USB IRQ, timer IRQ) or trap handler ever allocates or accesses `ACTIVE_SYM` while the main loop holds the lock, the core **deadlocks permanently** until the 50 s hardware WDT fires. Additionally, `with_lock` lacks a `Drop` guard to release `self.lock` on host unwind.
* **Concrete Fix:**
  1. Disable `mstatus.MIE` (save/restore previous `MIE` bit via `csrrc`/`csrs mstatus, 8`) around `with_lock` on `riscv32`, and wrap the lock release in a `Drop` guard.
  2. Enforce a strict invariant that USB/timer ISRs never allocate (`#![no_alloc]` discipline in IRQ paths) and never call into `tls_provider`.

---

### [MEDIUM] ALLOC-03: `O(F)` First-Fit Fragmentation, Missing `realloc`, and `CappedAllocator::realloc` Accounting Bugs

* **Locations:**
  * `crates/bao-sim-host/src/capped_alloc.rs:272-401, 474-482` (`CappedSlabArena`)
  * `crates/bao-sim-host/src/capped_alloc.rs:166-190` (`CappedAllocator::realloc`)
* **Root Cause:**
  1. Despite the name `CappedSlabArena`, there are **zero slab size classes** — it is a single address-sorted linked list with `O(F)` first-fit scan on both `alloc` and `dealloc`. Under sustained `Vec` growth in `bao1x-acme-net` (`rx_cipher`, `tx_cipher`, `app_rx`, `rustls` handshake buffers), first-fit accumulates small slivers at the front of the arena.
  2. `CappedSlabArena` omits `GlobalAlloc::realloc`, so `alloc::alloc::Global` falls back to `alloc(new) + memcpy + dealloc(old)`, **doubling transient peak RAM** whenever a buffer grows (e.g., `16 KiB -> 32 KiB` transiently requires `48 KiB`) and increasing fragmentation.
  3. Over-aligned requests (`align > 8`, e.g. `align = 64`) swallow leading alignment padding `[node_addr .. user_addr - META_SIZE]` permanently into `actual_block_size` without splitting usable leading space back to the free list.
  4. `dealloc_inner` (`capped_alloc.rs:352-358`) has no bounds check (`ptr` within `[base, base+CAP)`) or metadata canary, so any double-free silently corrupts the free list.
  5. `CappedAllocator::realloc` (`capped_alloc.rs:166-189`) leaks `live_bytes` if `new_size == 0` and `inner.realloc` frees and returns `null`, and under-reserves peak RAM on growth (`delta` instead of `new_size`, causing unexpected failures when wrapping non-in-place allocators).
* **Concrete Fix:**
  1. Implement `GlobalAlloc::realloc` in `CappedSlabArena` with in-place shrinking and in-place forward coalescing into an adjacent right free block before falling back to alloc+copy+free.
  2. Add a small segregated power-of-2 freelist (or size-binned heads: `32, 64, 128, 256, 512, 1024, >1024`) to bound lookup time and prevent small-block slivers from fragmenting large contiguous blocks.
  3. Fix `CappedAllocator::realloc` for `new_size == 0` (delegate to `dealloc` + `release(old_size)`).

---

## 3. External `crates.io` Dependencies Audit (Non-Baochip Deps)

Measured directly against the locked versions in `bins/bao1x-httpd` and `crates/bao1x-acme-net` (`cargo tree --target riscv32imac-unknown-none-elf`), the Cargo registry source trees, the RustSec advisory database, and the compiled RV32IMAC release ELFs (`llvm-objdump-23` + `llvm-size-23`).

### 3.1 Dependency Security, Provenance & RV32IMAC Audit Matrix

| Crate (Locked Version) | Used By | Provenance / Health | RUSTSEC Status (for locked ver) | `unsafe` hits (in `src/`) | `Atomic64` | CT / RV32IMAC Assessment |
|---|---|---|---|---:|---:|---|
| `smoltcp 0.12.0` | `bao-sim-host`, `bao-server`, `bao1x-acme-net`, `bao1x-outbound` | `smoltcp-rs` (active, mature) | Clean in RustSec; **see NET-01/02/04** (weak `sPCG32`, mDNS `5353` bypass, RFC 5961 RST gap) | 18 (all `phy/sys/*` OS FFI; **0 in `no_std`**) | 0 | `#![deny(unsafe_code)]` on `no_std` path; max frame `880 B` (`Interface::poll`). |
| `rustls 0.23.49` | `bao1x-acme-net` | `rustls` org (tier-1 maintained, audited) | **Patched** (`>=0.23.46` fixes RUSTSEC-2026-0348, -0347, -0346, -0285) | 0 | 0 | Zero `unsafe`. **Heavy stack & code size on RV32** (see **DEP-01**; `driftsort_main` = `4,128 B` frame!). |
| `rustls-webpki 0.103.17` | `bao1x-acme-net` | `rustls` org (active, audited) | **Patched** (`>=0.103.12` fixes RUSTSEC-2026-0099 wildcard name constraints) | 0 | 0 | Zero `unsafe`. **Recursive `build_chain_inner`** (`1,904 B`/frame × chain depth = `5.7–7.6 KiB` stack!). |
| `rustls-pki-types 1.16.0` | `bao1x-acme-net` | `rustls` org (active) | Clean | 2 (newtype `transmute` ref casts) | 0 | Clean, minimal, RV32-safe. |
| `p256 0.13.2` | `bao1x-httpd`, `bao-sim-host`, `bao1x-acme-net` | RustCrypto (active) | Clean | 0 (`#![forbid(unsafe_code)]`) | 0 | Selects 32-bit `field32`/`scalar32` on RV32. CT via `subtle`. `ProjectivePoint::mul` frame = `2,112 B`. |
| `p384 0.13.1` | `bao1x-acme-net` | RustCrypto (active) | Clean | 0 (`#![forbid(unsafe_code)]`) | 0 | Selects 32-bit `p384_32`/`p384_scalar_32` on RV32. **Heavy stack:** `ProjectivePoint<NistP384>::mul` = **`3,136 B`** + `verify_signature` = **`2,224 B`**. |
| `x25519-dalek 2.0.1` + `curve25519-dalek 4.1.3` | `bao1x-httpd`, `bao-sim-host`, `bao1x-acme-net` | `dalek-cryptography` (active) | **Patched** for RUSTSEC-2024-0344 (`>=4.1.3`). RUSTSEC-2026-0620 is **AVX-512 only** (RV32 `serial::u32` unaffected; watch host x86_64 AVX-512 sims) | 0 / 35 (SIMD/x86/aarch64; **0 in RV32 `serial::u32`**) | 0 | Selects `serial::u32` (`FieldElement2625`) on RV32. `PublicKey::from` = `2,016 B` frame. |
| `aes-gcm 0.10.3` + `aes 0.8.4` + `ghash 0.5.1` + `polyval 0.6.2` | `bao-sim-host`, `bao1x-acme-net` | RustCrypto (active) | **Patched** for RUSTSEC-2023-0096 (`aes-gcm 0.10.3` checks tag before decrypt at `src/lib.rs:305`) | 0 / 110 (x86/ARM asm; RV32 uses pure-Rust `fixslice32`!) | 0 | `fixslice32` is bitsliced constant-time (no T-table cache timing!). Note: `bao1x-httpd` links `aes-gcm` via `bao-sim-host` even though `bao1x-zkne-sym` provides HW AES! |
| `sha2 0.10.9` | `bao1x-httpd`, `bao1x-acme-net` | RustCrypto (active) | **Patched** (`RUSTSEC-2021-0100` was AVX2 in old versions) | 29 (x86/ARM/LoongArch; **0 on RV32**) | 0 | Pure-Rust SW SHA-256 (`560 B` frame) + SHA-512/384 (`1,280 B` frame) on RV32. |
| `hmac 0.12.1` | `bao1x-acme-net` (and transitive via `ecdsa`/`rfc6979`) | RustCrypto (active) | Clean | 0 (`#![forbid(unsafe_code)]`) | 0 | Clean, RV32-safe; `sign_concat` = `864 B` frame. |
| `subtle 2.6.1` | Transitive everywhere | `dalek-cryptography` (stable) | Clean | 2 (`read_volatile`) | 0 | **`core_hint_black_box` feature NOT enabled** -> uses `read_volatile` stack-spill fallback (see **DEP-02**). |
| `zeroize 1.9.2` | `bao1x-httpd`, `bao1x-acme-net` | RustCrypto (active) | Clean | 18 (`write_volatile` + compiler fence) | 0 | Uses `core::ptr::write_volatile` + `asm!("", options(nostack, preserves_flags))` / `atomic::compiler_fence`; RV32-safe. |
| `spin 0.9.9` | `bao1x-acme-net` | `mvdnes/spin-rs` (active) | **Patched** (`>=0.9.8` fixes RUSTSEC-2023-0031, `>=0.5.2` fixes RUSTSEC-2019-0013) | 117 | 0 | **Bare-metal single-core IRQ deadlock risk** (see **ALLOC-02**). |
| `once_cell 1.21.4` (`race`) | `rustls 0.23.49` | `matklad` (mature) | Clean | 47 (`race` uses `AtomicUsize` only) | 0 | Uses 32-bit `AtomicUsize` on RV32 (`0` 64-bit atomics). |
| `heapless 0.8.0` | `smoltcp 0.12.0` | `japaric` / embedded WG (active) | Clean | 206 | 3 (`cfg(target_has_atomic="64")` gated) | `0` `__atomic_*_8` symbols emitted in RV32 ELF (verified via `readelf -sW`). |

> **Note on `embedded-tls`:** `embedded-tls 0.19.0` exists in the local Cargo cache from exploration but is **not** linked by `bins/bao1x-httpd` or `crates/bao1x-acme-net` (which uses `rustls 0.23.49` + `rustls-webpki 0.103.17`).
> **Verified 64-bit Atomics Check:** `readelf -sW` on both `bao1x-httpd` and `bao1x-acme-net/examples/rv32_size_check` confirmed **0** `__atomic_*_8` / `AtomicU64` symbols!

---

### [HIGH] DEP-01: Measured RV32IMAC Stack Depth & Binary Footprint Risk in `bao1x-acme-net` (`rustls` + `webpki` + `p384`)

* **Measured ELF Metrics (`llvm-objdump-23 -d` + `llvm-size-23` on `riscv32imac-unknown-none-elf` release builds):**
  * **`bins/bao1x-httpd` (current NCM build, without `bao1x-acme-net`):**
    * `.text = 188,408 B`, `.rodata = 102,028 B` (total **`290,436 B` = 283.6 KiB**), `.bss = 1,197,744 B` (`1,169.7 KiB`), `.stack = 36,864 B` (`36 KiB`).
    * Largest measured single stack frames:
      * `bao1x_httpd::make_bio_or_sw_p256`: **`12,528 B`** (boot-only; combined with `httpd_main` `2,896 B` + `init_p256_signer` `1,776 B` + `ProjectivePoint<NistP256>::mul` `2,112 B` = **`19.3 KiB`** boot peak!)
      * `bao1x_httpd::init_x25519`: **`7,120 B`** (boot-only)
      * `bao1x_httpd::httpd_main`: **`2,896 B`**, `run_event_loop`: **`1,696 B`** (`4,592 B` permanently resident on stack during steady state!)
  * **`crates/bao1x-acme-net/examples/rv32_size_check` (`rustls 0.23.49` + `rustls-webpki 0.103.17` + `p384 0.13.1` + `p256 0.13.2` + `smoltcp::socket::dns`):**
    * `.text + .rodata = 424,954 B` (**415.0 KiB**).
    * Largest measured single stack frames:
      * `core::slice::sort::stable::driftsort_main::<KeyShareEntry>` (called by `rustls`!): **`4,128 B`**
      * `AcmeNetRunner::begin_http_tcp`: **`3,648 B`**
      * `ProjectivePoint<p384::NistP384>::mul`: **`3,136 B`**
      * `EcdsaP384Sha384Verify::verify_signature`: **`2,224 B`**
      * `X25519KxGroup::start`: **`2,128 B`**
      * `WebPkiServerVerifier::verify_server_cert`: **`2,032 B`**
      * `webpki::verify_cert::ChainOptions::build_chain_inner`: **`1,904 B` PER RECURSION LEVEL**
      * `rustls::client::hs::emit_client_hello_for_retry`: **`1,888 B`**
      * `rustls::client::tls13::ExpectFinished`: **`1,760 B`**
      * `smoltcp::socket::dns::Socket::start_query`: **`1,616 B`**
      * `sha2::sha512::compress512`: **`1,280 B`**
* **Stack Overflow Risk:**
  When `bao1x-acme-net` is wired into `bao1x-httpd::run_event_loop` (`4,592 B` already on stack), verifying Let's Encrypt's 4-certificate P-384 chain (`leaf -> YE1 -> Root YE -> ISRG Root X2`) traverses:
  `httpd_main (2,896)` + `run_event_loop (1,696)` + `drive_server/poll_step/step_tcp/poll_active_http (~2,000, incl. [0u8; 1024] at lib.rs:1181)` + `TlsClient::poll_io + rustls ExpectCertificate (~1,800)` + `verify_server_cert (2,032)` + **`3 × build_chain_inner (5,712)`** + `EcdsaP384Sha384Verify (2,224)` + `ProjectivePoint<NistP384>::mul (3,136)` + `PointArithmetic<NistP384> (944)` ≈ **`22.5–25.5 KiB`** (leaving dangerously thin headroom on a `32 KiB` stack, and vulnerable to stack overflow if an adversarial server sends a 6–8 cert chain!).
* **Concrete Fix:**
  1. Mark `AcmeNetRunner::drive_server`, `poll_active_http`, `begin_http_tcp`, and `EcdsaP384Sha384Verify::verify_signature` `#[inline(never)]`, move `[0u8; 1024]` (`bao1x-acme-net/src/lib.rs:1181, 1239`) off the stack into `ActiveHttp` or a shared scratch buffer, and box `TlsClient` / `ClientConfig` construction so `begin_http_tcp` drops from `3,648 B` to `<512 B`.
  2. Cap `ServerCertVerifier` / incoming certificate chain length (`intermediates.len() <= 3`) in a thin wrapper around `WebPkiServerVerifier` to bound `build_chain_inner` recursion depth.
  3. Add stack watermark painting (`0xA5A5_A5A5` across `.stack`) and report peak stack usage in `GET /stats` / boot heartbeat; verify `<= 24 KiB` peak on silicon.
  4. Strip unused `aes-gcm` / `x25519-dalek` / `p256` from `bao-sim-host` on `no_std` builds by gating `bio_sim_model` behind a Cargo feature (`sim-crypto`), saving flash/SRAM and eliminating duplicate SW crypto crates in `bao1x-httpd`.

---

### [LOW] DEP-02: `subtle` Missing `core_hint_black_box` & `smoltcp` `DNS_MAX_SERVER_COUNT = 1`

* **Locations:**
  * `bins/bao1x-httpd/Cargo.toml` / `crates/bao1x-acme-net/Cargo.toml` (`subtle 2.6.1` resolved with features `i128` only)
  * `crates/bao1x-acme-net/src/lib.rs:333-338` (`dns::Socket::new(&dns_servers, ...)`) vs `smoltcp-0.12.0/build.rs:20` (`DNS_MAX_SERVER_COUNT = 1`)
* **Root Cause:**
  1. Without `subtle = { version = "2.6", default-features = false, features = ["core_hint_black_box"] }`, `subtle 2.6.1` (`src/lib.rs:222-233`) falls back to `core::ptr::read_volatile(&input)`, spilling every `Choice` through the stack on RV32IMAC (slower and larger code).
  2. `smoltcp` defaults `DNS_MAX_SERVER_COUNT = 1`; passing `dns_servers: vec![[10,77,0,1], [1,1,1,1]]` into `AcmeNetConfig` silently drops all servers after index 0 (`smoltcp-0.12.0/src/socket/dns.rs:158`).
* **Concrete Fix:**
  Enable `subtle/core_hint_black_box` in top-level workspace/binary manifests, and enable `smoltcp` feature `dns-max-server-count-2` (or document the 1-server limit and reject `dns_servers.is_empty()`).

---

## 4. USB CDC-NCM & Reboot Driver Audit (`crates/bao1x-usb-ncm/` & `bins/bao1x-httpd/src/ncm_reboot.rs`)

### [CRITICAL] USB-01: Unauthenticated Remote Reboot to `boot1` UF2 Bootloader via UDP/9999

* **Locations:**
  * `bins/bao1x-httpd/src/ncm_reboot.rs:13-42` (`is_udp_reboot_frame`)
  * `bins/bao1x-httpd/src/main.rs:232, 605-608` (`RebootInterceptDevice`, `teardown_and_reboot`)
* **Root Cause:**
  `is_udp_reboot_frame()` triggers an immediate `soft_reboot_to_boot1()` on ANY Ethernet/IPv4/UDP packet to `<DEVICE_IP>:9999` starting with plaintext `b"BAO_REBOOT_BOOT1!"`. It checks **no** cryptographic authenticator/HMAC/nonce, **no** source IP (does not even restrict to `10.77.0.1`!), **no** source MAC, **no** IPv4/UDP checksum, and **no** IPv4 fragment offset (`ip[6..8]`).
* **Impact:** While `tools/ravenna-deploy/net_setup/nftables-bao-edge.nft:62-66` currently blocks WAN->Baochip UDP/9999, any firewall misconfiguration or any unprivileged local process on `ravenna` that can send one UDP packet to `10.77.0.2:9999` immediately takes the webserver offline and drops the chip into USB UF2 flashing mode (`boot1`).
* **Concrete Fix:**
  1. Gate `RebootInterceptDevice` behind an opt-in Cargo feature (e.g., `dev-remote-reboot`), **disabled by default in production RRAM builds**.
  2. Even in dev builds, require `src_ip == GATEWAY_IP` (`10.77.0.1`), `frag_off == 0`, valid IPv4 header checksum, and an HMAC-SHA256 challenge-response (or move reboot solely to a gated Vendor EP0 control request that requires host USB root/device privilege).

---

### [HIGH] USB-02: Permanent RX/TX DMA Slot Leak on `XferError` & Full `ready_rx_fifo`

* **Locations:**
  * `crates/bao1x-usb-ncm/src/ncm.rs:1021-1026` (`pop_event` drops `evt.dw0` on non-Success/ShortPacket completion)
  * `crates/bao1x-usb-ncm/src/ncm.rs:1714-1718` (`BackendEvent::XferError` handler only increments counters)
  * `crates/bao1x-usb-ncm/src/ncm.rs:1674-1686` (`BulkOutComplete` pushes to `ready_rx_fifo` only if `self.ready_rx_len < NCM_RX_SLOTS`)
* **Root Cause:**
  1. When a USB bus glitch, babble, CRC error, or `Stopped` / `UsbTransactionError` occurs on `EP2 OUT` (`PEI 5`) or `EP2 IN` (`PEI 4`), `pop_event()` emits `BackendEvent::XferError { pei, comp_code }` **without resolving the slot** from `evt.dw0`, and `dispatch_backend_event` never transitions the failed slot back to `Free` or decrements `tx_inflight_count`. After **4** transient errors on either direction, all 4 slots are permanently leaked in `Armed` or `InFlight`, wedging the network interface indefinitely (`NetError::TxFull` or silent RX halt) until a USB bus reset!
  2. At `ncm.rs:1677-1685`, if `self.rx_slots[idx]` was already `Ready` or `self.ready_rx_len == NCM_RX_SLOTS`, `self.rx_slots[idx]` is overwritten with `Ready` without being enqueued in `ready_rx_fifo`, permanently leaking that 8 KiB RX slot.
* **Concrete Fix:**
  1. Resolve `(pei, slot)` from `evt.dw0` even on error completions (returning `XferError { pei, slot: Option<u8>, comp_code }`), transition that RX/TX slot back to `Free`, decrement `tx_inflight_count`, and call `arm_free_rx_slots()` (and if `comp_code == Halted`, clear halt or log recovery).
  2. In `BulkOutComplete`, assert/check `matches!(self.rx_slots[idx], RxSlotState::Armed)` and `self.ready_rx_len < NCM_RX_SLOTS`; if the FIFO is already full (defensive fallback), drop the NTB, reset `self.rx_slots[idx] = RxSlotState::Free`, and re-arm.

---

### [HIGH] USB-03: Event TRB `evt.dw0` Missing Alignment & Per-Ring Bounds Check + Release Slice Bounds

* **Locations:**
  * `crates/bao1x-usb-ncm/src/ncm.rs:996-1000, 1028-1035` (`pop_event` dereferences `evt.dw0 as *const TransferTrb`)
  * `crates/bao1x-usb-ncm/src/ncm.rs:893-904` (`rx_slot_slice`, `tx_slot_slice_mut`)
* **Root Cause:**
  1. `self.check_ptr(trb_addr, size_of::<TransferTrb>())` (`ncm.rs:997, 1029`) only verifies that `trb_addr` lies anywhere inside the 76 KiB UDC `IFRAM1` region (`0x5002_0000..0x5003_3000`, which includes the 64 KiB untrusted RX/TX `NTB16` payload buffers!) and does **not** verify 16-byte alignment (`(trb_addr & 0xF) == 0`). On RV32IMAC, an unaligned hardware/corrupted `evt.dw0` causes Rust UB and a Load Address Misaligned trap (`mcause = 4`) on `core::ptr::read_volatile(trb_addr as *const TransferTrb)`.
  2. `rx_slot_slice` / `tx_slot_slice_mut` (`ncm.rs:893-904`) guard `slot < NCM_RX_SLOTS` / `NCM_TX_SLOTS` solely with `debug_assert!` (compiled out in release builds).
* **Concrete Fix:**
  1. Add `check_trb_ptr(pei, trb_addr)` verifying `(trb_addr & 0xF) == 0` AND `trb_addr` lies strictly within `[ep_rings[pei].base_addr, ep_rings[pei].base_addr + trb_count * 16)`.
  2. Replace `debug_assert!` in `rx_slot_slice` / `tx_slot_slice_mut` with `assert!` (or return `Option<&[u8]>`).

---

### [MEDIUM] USB-04: USB EP0 Control Request Parsing, Ring Exhaustion & Vendor Diag Info Leak

* **Locations:**
  * `crates/bao1x-usb-ncm/src/ncm.rs:604-685` (EP0 TRB ring enqueue without `deq_idx` tracking)
  * `crates/bao1x-usb-ncm/src/ncm.rs:1775-1803` (`handle_vendor_setup` `0xC0/0xBA`)
  * `crates/bao1x-usb-ncm/src/ncm.rs:1805-1958, 2018-2089` (`handle_standard_setup`, `handle_class_setup`)
* **Root Cause:**
  1. **Missing direction/`wLength` checks on Standard SETUP:** `SET_ADDRESS`, `SET_CONFIGURATION`, `SET_INTERFACE`, `CLEAR_FEATURE`, `SET_FEATURE`, `GET_STATUS`, and `GET_DESCRIPTOR` do not validate `setup.is_device_to_host()` or `w_length == 0` (for no-data `SET_*` requests); malformed host requests can desynchronize EP0 DATA/STATUS TRB sequencing. `SET_ADDRESS` silently masks `w_value & 0x7F` instead of stalling `w_value > 127`.
  2. **Upper-byte truncation on `w_index` / `w_value`:** `setup.w_index as u8` (`ncm.rs:1917, 1933, 2020`) and `setup.w_value as u8` (`ncm.rs:1934`) accept e.g. `w_index = 0x0100` as interface `0`.
  3. **EP0 Transfer Ring wrap risk:** `UDC_EP0_TR_TRBS = 16` (15 usable slots) has no in-flight counter; >7 rapid-fire SETUP bursts before host status ACKs could overwrite active EP0 TRBs.
  4. **Unauthenticated Vendor EP0 packet dump (`ncm.rs:1786-1800`):** `0xC0 / 0xBA` (`wValue = 1, 2, 3`) returns 64 bytes of the last RX/TX Ethernet/IP/TCP/TLS frames (`last_rx_head`, `last_tx_head`, `last_rx_mid`) over EP0 without gating behind a debug feature.
* **Concrete Fix:**
  1. Validate `is_device_to_host()`, `w_length`, and full `u16` `w_index`/`w_value` in `handle_standard_setup` and `handle_class_setup` (stall on mismatch).
  2. Gate `wValue = 1, 2, 3` raw payload snapshots in `handle_vendor_setup` behind `#[cfg(feature = "usb-diag-capture")]` (keep `wValue = 0` counters-only if desired).

---

### Verified Hardened: `ParsedNtb16::parse()` & `IFRAM1` Layout (`ntb16.rs`, `layout.rs`)

* **`crates/bao1x-usb-ncm/src/ntb16.rs:398-544` (`ParsedNtb16::parse`):** Zero `unsafe`, zero heap allocation, zero panics on arbitrary malformed input. Strictly validates `NTH16` (`"NCMH"`, `hdr_len == 12`), `wBlockLength` (including `0 == short-packet-terminated` per NCM 1.0 Table 3-1, capped at `min(buf.len(), 8192)`), `NDP16` signature (`"NCM0"` only, rejecting `"NCM1"` CRC mode), 4-byte NDP alignment, chain length (`<= 8`), NDP-vs-NDP cycles/overlaps, mandatory `(0, 0)` terminator, half-zero entry rejection, datagram count (`<= 32`), frame length `[14, 1514]`, checked `dg_idx + dg_len <= block_len`, datagram-vs-datagram overlap (`O(32^2)`), and final reverse-order cross-check of all datagrams against all NDP spans (`O(32 × 8)`).
* **`crates/bao1x-usb-ncm/src/layout.rs:98-120`:** Compile-time `const` assertions prove exact 64-byte alignment of all UDC DMA structures (`ERST`, `EventRing`, `EPCX`, `EP0_TR`, `EP_TR`, `EP0_BUF`, `EP1_INTR_BUF`), 17-bit residual fit (`8192 <= 0x1_FFFF`), and strict containment within `IFRAM1` (`0x5002_0000..0x5003_3000 <= 0x5004_0000`, leaving `52 KiB` free in `IFRAM1`).

---

## 5. Prioritized Remediation Roadmap

1. **Immediate (Before Public Internet Exposure — `CRITICAL`):**
   * **NET-01:** Pass hardware TRNG 64-bit `random_seed` into every `smoltcp::iface::Config` (`TcpPool`, `AcmeNetRunner`, `OutboundRunner`), randomize ephemeral ports/DNS TXIDs, and plan RFC 6528 SipHash ISN replacement for `smoltcp`'s `sPCG32`.
   * **NET-02:** Filter inbound UDP in `classify_split_frame` to allow only configured `(dns_server, 53)` and active `(sntp_ip, 123)` — explicitly blocking `src_port == 5353`.
   * **ALLOC-01:** Fix `(*self.buf.get()).0.as_mut_ptr()` -> `self.buf.get().cast::<u8>()` in `CappedSlabArena::with_lock` and run `cargo miri test`.
   * **USB-01:** Compile-gate `RebootInterceptDevice` out of production builds (and authenticate + bind to `10.77.0.1` in dev builds).
2. **Pre-HN Load Readiness (`HIGH`):**
   * **NET-03 & NET-07:** Add `SynReceived` quota/eviction + post-handshake active-request hard deadline in `TcpPool`, and let aborted slots emit RST on 1 poll tick before re-`listen()`ing.
   * **NET-05 & NET-06:** Remove `SharedNetDemux::pump_rx` cross-queue HOL blocking; verify SNTP `src_ip`/`src_port` without aborting on garbage packets; add domain allowlist or operator confirmation to `OnDemandSniGuard`.
   * **ALLOC-02:** Mask `mstatus.MIE` inside `CappedSlabArena::with_lock` (and add a `Drop` guard).
   * **USB-02 & USB-03:** Reclaim RX/TX slots on `XferError` (resolve slot from `evt.dw0`); enforce 16-byte alignment + per-ring bounds on `evt.dw0`; upgrade `rx_slot_slice`/`tx_slot_slice_mut` to runtime bounds checks.
   * **DEP-01:** Bound `WebPkiServerVerifier` chain depth (`<= 3` intermediates), move `[0u8; 1024]` off stack in `poll_active_http`, box `TlsClient` init, and measure live stack high-water mark on silicon.
3. **Hardening & Hygiene (`MEDIUM` / `LOW`):**
   * **NET-08, NET-09, ALLOC-03, USB-04, DEP-02:** Reject >1514 B RX frames; guard `Sha256Drbg` `seeded` flag + zeroize stack seeds; reject CRLF in `ParsedUrl.path`; add in-place `realloc` + size bins to `CappedSlabArena`; tighten EP0 SETUP validation and gate vendor packet dumps; enable `subtle/core_hint_black_box`.
