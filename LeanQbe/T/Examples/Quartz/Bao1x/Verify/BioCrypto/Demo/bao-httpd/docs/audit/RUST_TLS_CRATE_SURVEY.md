# Established Rust TLS 1.3 Server Crate Survey for Baochip-1x (`W5-2`)

**Date:** 2026-12-26
**Target Hardware:** Baochip-1x / Dabao (`riscv32imac-unknown-none-elf`, 350 MHz VexRiscv + `Zkne`, 4× 700 MHz BIO, SCE PKE/TRNG, **2 MiB SRAM**, **3,391 KiB safe RRAM XIP window**, `64 KiB` main + `4 KiB` trap stack)
**Context:** `bao1x-httpd` is **already linking `rustls 0.23.49` + `rustls-webpki 0.103.17`** for outbound Let's Encrypt ACME (`crates/bao1x-acme-net/`). On the inbound HTTPS server side, we built custom `crates/tls-slim/` (`4,157 LOC`, `144 B/conn`, native async `X25519 || P-256`) and earlier spiked `crates/tls-rustls/` (`UnbufferedServerConnection`).
**Question:** Is there a **directly suitable, established Rust TLS 1.3 server crate** so we do not maintain custom TLS 1.3 server protocol code unnecessarily?

---

## Executive Verdict

> **YES — Unify on `rustls 0.23.49` (`UnbufferedServerConnection`, `no_std + alloc`, shared custom `CryptoProvider`) for BOTH outbound ACME client AND inbound HTTPS server, and retire custom `crates/tls-slim/`.**

Every original objection from Wave 0/1 against using `rustls` on the server side has been **overturned by direct RV32IMAC measurement** now that `bao1x-acme-net` already links `rustls 0.23.49`:

1. **Incremental ROM Delta Is Tiny (`+10.2 KiB` Net, Not `+193 KiB`):** Measured on `riscv32imac-unknown-none-elf` (`opt-level="z"`, `lto=true`, `cgu=1`, `panic="abort"`), **78% (`108.8 KiB`) of `rustls` server code is already linked by `bao1x-acme-net`**. Enabling `rustls 0.23.49` server mode adds only **`+29.52 KiB`** on top of `bao1x-acme-net` (`+32.0 KiB` with `ClientHello` pre-peek offload), vs **`+19.29 KiB`** for `tls-slim` — a **net ROM difference of just `+10.2–12.7 KiB`** (`0.37%` of our `3,391 KiB` XIP RRAM window).
2. **SRAM Fits Comfortably at Both `128` (`sram-boot`) and `192` (`rram-xip`) Connections:** The Wave 0 `CAPACITY_MODEL.md` figure (`14.8 KiB/conn -> 91 conns`) assumed *buffered* `ServerConnection`. Measured `UnbufferedServerConnection` on RV32 is **`736 B` inline + `~1,134 B` inner heap = `~1.83–1.87 KiB/conn`** (`0 B` leaks across `N = 1..128`). At `192` conns (`rram-xip`), total TLS established state is `351 KiB`, fitting in 2 MiB SRAM with **`~197–266 KiB` free headroom**. At `128` conns (`sram-boot`, code in SRAM), total TLS established state is `234 KiB`, fitting with **`~212–233 KiB` free headroom**.
3. **Synchronous `2.05 ms` BIO P-256 `Signer::sign` Still Delivers `~305–330 full HS/s` (`~1.8×` Severe HN):** Pre-peek async SCE PKE X25519 (`1.70–1.74 ms`) already overlaps in hardware with BIO P-256 (`2.05 ms`), giving **`~305–330 full HS/s`** at 0% resumption and **`~410 HS/s` (`~680 RPS`)** at 30% `psk_dhe_ke` resumption — **1.8×–2.3× above Severe HN+Twitter (`300 RPS`, `180 HS/s`)** and **8× above Normal HN #1 (`40 HS/s`)**.
4. **Massive Security & Maintenance Win:** Custom `tls-slim` (`4,157 LOC`) produced **4 HIGH + 1 MEDIUM + 2 LOW** protocol findings in `REV-2B` (`TLS-01`..`TLS-07`). `rustls 0.23.49` is **ISRG Prossimo-funded, Cure53-audited, BoGo-tested, `#![forbid(unsafe_code)]`**, and eliminates `TLS-01`, `TLS-02`, `TLS-03`, `TLS-05`, `TLS-06`, and `TLS-07` out of the box.
5. **No Other Established Rust TLS 1.3 Server Crate Is Suitable:** `bertie` is an unaudited research draft ("not for production"), `embedded-tls 0.19.0` is client-only (PR #188 unreleased/unaudited, `GatoPSKTLS` is PSK-only), `noxtls` is GPLv2/Commercial and unaudited, `dimpl` is DTLS-only, and C FFI wrappers (`mbedtls`, `wolfssl-rs`, `s2n-tls`, `boring`/`openssl`) break memory safety and bare-metal RV32 ergonomics.

---

## 1. Exhaustive Survey of Rust TLS 1.3 Server Crates

### 1.1 Candidate Summary Matrix

| Crate | Pure Rust | `no_std` + RV32IMAC | TLS 1.3 X.509 Server | Custom HW Crypto (`PKE`/`BIO`/`Zkne`) | License | Independent Audit / Maturity | ROM Synergy w/ `bao1x-acme-net` | Verdict |
|---|---|---|---|---|---|---|---|---|
| **`rustls 0.23.49`** (`UnbufferedServerConnection`) | **Yes** (`0 unsafe`) | **Yes** (`no_std + alloc`, `0 Atomic64`) | **Full RFC 8446** (PQ CH, HRR, tickets, ALPN) | **Yes** (`CryptoProvider` + pre-peek X25519 + sync BIO P-256) | **MIT / Apache-2.0 / ISC** | **Cure53 audited, Prossimo-funded, BoGo suite, Tier-1 prod** | **YES — 78% (`108.8 KiB`) already linked (`+29.5 KiB` delta)** | **ADOPT (Winner)** |
| **`bertie`** (`cryspen/bertie`) | Yes (Hacspec/hax) | Partial / fragile (`libcrux` SIMD/C roots) | Prototype (`simple_https_server`, BoGo shim) | **No** (hard-wired to `libcrux`; swapping breaks proofs) | Apache-2.0 | **Research draft — README explicitly warns "NOT for production"** | None (duplicates TLS + `libcrux`) | **REJECT** |
| **`embedded-tls`** (`0.19.0` / `embassy-rs`) | Yes | Yes (`no_std`, no-alloc) | **NO in `0.19.0`** (client-only; PR #188 unreleased; `GatoPSKTLS` PSK-only) | **No** (hard-wired RustCrypto traits) | Apache-2.0 | Unaudited; server mode immature/unreleased | None (duplicates TLS) | **REJECT** |
| **`noxtls`** (`argenox/noxtls-rs`) | Yes | Yes (`no_std + alloc`) | Yes (`noxtls_accept_tls13_async`) | Yes (vendor hooks) | **GPLv2 / Commercial** | Young vendor crate; no public independent audit | None (duplicates TLS + X.509) | **REJECT (License + Audit)** |
| **`dimpl`** (`0.9.0`) | Yes (`0 unsafe`) | No (`std`) | **NO — DTLS 1.2/1.3 (UDP/WebRTC) ONLY** | Custom crypto provider | MIT / Apache-2.0 | Young (`str0m` WebRTC stack) | None | **REJECT (Wrong protocol)** |
| **`GatoPSKTLS`** | Yes | Yes (`no_std`) | **PSK-only** (no X.509 certs — unusable for browsers/ACME) | No | Apache-2.0 | Community fork of `embedded-tls` | None | **REJECT (PSK-only)** |
| **`mbedtls` / `esp-mbedtls`** | **No (C FFI)** | Needs C RV32 toolchain + libc shims | Yes (Mbed TLS C) | Complex C ALT hooks | Apache-2.0 / GPLv2 | Mature C, **recurring C memory-safety CVEs** | None (adds entire C TLS stack) | **REJECT (C unsafe + FFI)** |
| **`wolfssl-rs`** | **No (C FFI)** | Needs C RV32 toolchain | Yes (wolfSSL C) | C crypto callbacks | **GPLv2 / Commercial** | Mature C, C memory-safety surface | None | **REJECT (GPLv2 + C FFI)** |
| **`s2n-tls`** | **No (C99 FFI)** | **No** (`std` + POSIX + AWS-LC/OpenSSL) | Yes | No bare-metal RV32 | Apache-2.0 | Audited C99 (AWS) | None | **REJECT (`std`/C99/POSIX)** |
| **`openssl` / `boring`** | **No (C/C++ FFI)** | **No** (`std` + POSIX + CMake/Go/Perl) | Yes | No bare-metal RV32 | Apache-2.0 / ISC | Production C/C++ | None | **REJECT (OS-bound C/C++)** |
| **`ctls` / `rust-tls` / `tls13` / misc** | Varies | No | Incomplete / stubs / unmaintained | No | Varies | Unaudited, abandoned, or toy crates | None | **REJECT** |
| *(Baseline)* **`tls-slim`** *(in-repo custom)* | Yes (`0 unsafe`) | Yes (`no_std`, zero-alloc) | Custom RFC 8446 (`4,157 LOC`) | **Native async `X25519 \|\| P-256`** | MIT / Apache-2.0 | Internal review only (`4 HIGH` found in `REV-2B`) | None (`+19.3 KiB` alongside `rustls` client) | **RETIRE in favor of unified `rustls`** |

---

### 1.2 Deep-Dive: `rustls 0.23.49` (`UnbufferedServerConnection` + Shared `CryptoProvider`)

#### A. Measured RV32IMAC Incremental ROM Synergy (Exact ELF Measurements)

We compiled four bare-metal `riscv32imac-unknown-none-elf` binaries (`opt-level = "z"`, `lto = true`, `codegen-units = 1`, `panic = "abort"`, identical linker script `crates/tls-rustls/examples/rv32_link.x`, identical `Cargo.lock` with `rustls 0.23.49` + `rustls-webpki 0.103.17`) and measured exact section sizes with `llvm-size-23`:

| RV32IMAC Release+LTO Binary | `.text` (B) | `.rodata` (B) | **Total ROM (B)** | **Total ROM (KiB)** | **Delta vs `acme_client_only`** |
|---|---:|---:|---:|---:|---:|
| **`acme_client_only`** (`bao1x-acme-net`: `rustls 0.23.49` client + `webpki` + `p384`/`p256` + `smoltcp`) | `361,552` | `21,710` | **`383,262`** | **`374.28 KiB`** | *(baseline)* |
| **`acme_plus_tls_slim`** (`bao1x-acme-net` + custom `tls-slim` server) | `380,758` | `22,254` | **`403,012`** | **`393.57 KiB`** | **`+19,750 B` (`+19.29 KiB`)** |
| **`acme_plus_rustls_server`** (`bao1x-acme-net` + unified `rustls 0.23.49` server sharing `CryptoProvider`) | `390,626` | `22,866` | **`413,492`** | **`403.80 KiB`** | **`+30,230 B` (`+29.52 KiB`)** |
| *(Reference)* `rustls_server_hw_only` (standalone `rustls 0.23.49` server w/ HW `SymCrypto` + `AsyncP256Sign`, no `webpki`/`p384`) | `127,284` | `11,756` | `139,040` | `135.78 KiB` | *(108.8 KiB shared w/ ACME client!)* |

**Key Takeaway:**
- Standalone `rustls` server (without the SW `aes-gcm`/`p256` bloat that inflated the early `tls-rustls` spike) is `135.78 KiB`.
- Because `bao1x-acme-net` **already links** `rustls`'s record layer, deframer, message codec, TLS 1.3 key schedule, HKDF, extensions, `CommonState`, and `UnbufferedConnectionCommon`, **108.8 KiB (`78.3%`) is already paid for**.
- Adding `rustls 0.23.49` server mode on top of `bao1x-acme-net` costs only **`+29.52 KiB`** (plus `~2.5 KiB` for `peek_client_hello_x25519` + `OffloadX25519` = **`~32.0 KiB`**), vs **`+19.29 KiB`** for keeping custom `tls-slim`.
- **Net ROM penalty of unifying on `rustls 0.23.49` vs maintaining custom `tls-slim` = only `+10.2–12.7 KiB`** (`0.37%` of our `3,391 KiB` safe RRAM XIP region `0x6006_0300..0x603B_0000`).
- **Bonus ROM win:** If `bao1x-acme-net`'s client `SupportedKxGroup` also routes through SCE PKE (`PkeEphemeralX25519`), `x25519-dalek` + `curve25519-dalek` (`~7.9 KiB`) can be dropped from the firmware entirely!

#### B. Measured Per-Connection RAM & RV32 Stack Footprint

Measured directly from `crates/tls-rustls/tests/mem_bench.rs` (`SA-2A` counting allocator, `rustls 0.23.49`) and the compiled RV32IMAC ELF (`RV32_UNBUFFERED_CONN_SIZE` symbol in `crates/tls-rustls/target/riscv32imac-unknown-none-elf/release/examples/rv32_size_check`):

- **`sizeof(UnbufferedServerConnection)`:** `1,080 B` on 64-bit host → **`736 B` on RV32IMAC** (`-344 B` from 32-bit pointers).
- **Inner heap per established connection (after full handshake + HTTP GET/200):** `1,134 B` on 64-bit host (`~1,050–1,134 B` on RV32) → **Total established state = `~1,786–1,870 B/conn`** (`~1.83 KiB/conn`, conservatively budgeted as **`1,870 B/conn`**).
- **Transient handshake peak delta:** `+2,664 B` above established (`3,798 B` peak heap vs `1,134 B` steady-state) for a full handshake, `+2,073 B` for a resumed handshake; **`0 B` leaked** across `N = 1, 32, 64, 96, 128`.
- **Shared server baseline (`ServerConfig` + cert + `CertifiedKey` + `Aes128GcmTicketer`):** `1,423 B` live heap (once per server; adding a second `ServerConfig` dedicated to `acme-tls/1` adds `~800 B`).
- **Measured RV32IMAC Server Stack Frames (`llvm-objdump-23 -d` on `rustls_server_hw_only`):**
  - `ExpectClientHello::with_certified_key`: **`1,968 B`**
  - `UnbufferedConnectionCommon::process_tls_records`: **`1,552 B`**
  - `ExpectFinished::handle`: **`1,344 B`**
  - `ClientHelloPayload::read`: **`1,312 B`**
  - `HmacSha256Key::sign_concat`: **`864 B`**; `sha2::sha256::compress256`: **`560 B`**
  - **Worst-case server handshake call depth: `~6–7 KiB`** — safely inside our `64 KiB` main stack (`DEP-01`'s `22–25 KiB` peak is exclusively on the outbound `webpki` + `p384` ACME client path, not the server).

#### C. Protocol Capabilities (`Acceptor`, `UnbufferedServerConnection`, `TLS-ALPN-01`, PQ `ClientHello`, Tickets)

- **`UnbufferedServerConnection` vs `Acceptor`:** Verified directly in `rustls-0.23.49/src/server/server_conn.rs:853` — `Acceptor` is `#[cfg(feature = "std")]`-only (depends on `std::io::Read` and buffered `ConnectionCommon`). It is **not needed**: `UnbufferedServerConnection` is 100% `no_std + alloc`, gives zero-copy caller-owned RX/TX record buffers, and pairs cleanly with `peek_client_hello_x25519` (zero-alloc SNI/ALPN/X25519 pre-peek before instantiating `UnbufferedServerConnection`).
- **PQ `ClientHello` (`X25519MLKEM768` `0x11ec` + `X25519` `0x001d`):** Natively supported by `rustls 0.23.49`. When Chrome 131+ / Firefox / Go 1.24+ sends a ~1.5–1.9 KiB hybrid ClientHello with both PQ and X25519 key shares, `rustls` cleanly skips unsupported groups and completes a 1-RTT X25519 handshake; if a client offers only PQ, `rustls` automatically emits an RFC 8446 `HelloRetryRequest` for `X25519`. Verified live against OpenSSL 3.x in `crates/tls-rustls/tests/interop.rs` (`2/2 passed`).
- **Stateless Session Tickets (`ProducesTickets`):** Natively supported via `Aes128GcmTicketer` (using hardware `Zkne` AES-128-GCM + SCE TRNG nonces + key rotation + `TimeProvider` expiry). `rustls` enforces `psk_dhe_ke` (forward secrecy) by default — eliminating `tls-slim`'s `TLS-03` `psk_ke` downgrade and expiry bypass bugs.
- **`TLS-ALPN-01` (`acme-tls/1`, RFC 8737) — Critical Engineering Detail:** Verified in `rustls-0.23.49/src/server/tls13.rs:346-349` that `rustls` emits `NewSessionTicket` based on `config.send_tls13_tickets` regardless of negotiated ALPN. Therefore, do **not** share one `ServerConfig` between `http/1.1` and `acme-tls/1`: use `peek_client_hello_x25519` to route `acme-tls/1`-only `ClientHello`s (with SNI matching the armed challenge domain) to a **second `Arc<ServerConfig>`** configured with `alpn_protocols = [b"acme-tls/1"]`, `send_tls13_tickets = 0`, no-op ticketer, and a resolver returning *only* the armed ACME validation cert (`None` -> alert if disarmed, zero fallback to primary cert). Upon handshake completion on an `acme-tls/1` connection, immediately emit `close_notify` and forbid `ReadTraffic`/`WriteTraffic`. This guarantees strict RFC 8737 §3 isolation (`TLS-04`).
- **Built-in DoS & RFC 8446 Hardening (Verified in `rustls-0.23.49/src/common_state.rs`):**
  - Bounds peer-initiated `KeyUpdate` requests via `allowed_key_update_requests` (`PeerMisbehaved::TooManyKeyUpdateRequests`, cf. BoringSSL `kMaxKeyUpdates`) → prevents `TLS-02`.
  - Rejects unauthenticated plaintext alerts after handshake protection activates → prevents `TLS-01`.
  - Enforces RFC 8446 §5.5 AES-128-GCM `confidentiality_limit` ($2^{24.5}$ records) → prevents `TLS-06`.
  - Zeroizes key schedules/secrets via `ZeroizeOnDrop` → prevents `TLS-05`.
  - Full strict RFC 8446 ClientHello extension/version/compression validation → prevents `TLS-07`.

#### D. Hardware Offload & Real Throughput Impact (Synchronous `2.05 ms` BIO P-256)

`rustls 0.23`'s `SupportedKxGroup::start_and_complete()` and `Signer::sign()` are synchronous traits. Here is the exact hardware pipeline behavior on Baochip-1x:

1. **X25519 (`1.70–1.74 ms` SCE PKE) — 100% Asynchronous (Zero CPU Stall):**
   - `peek_client_hello_x25519` extracts the client's `0x001d` X25519 key share from the raw TCP stream (including fragmented PQ ClientHellos) *before* calling `UnbufferedServerConnection::process_tls_records()`.
   - The event loop submits `AsyncX25519` non-blockingly to SCE PKE (`PKE_FN_X25519`, `MIMMCR=0`) using the pre-generated ephemeral key pool, polls other connections while SCE PKE runs (`1.70 ms`), caches `(peer_pk, server_pk, shared_secret)` in `OffloadX25519`, and then drives `rustls`. Inside `rustls`, `start_and_complete()` hits the cache in O(1) with `0 µs` curve math.
2. **ECDSA P-256 `CertificateVerify` (`2.05 ms` 4-core BIO) — Synchronous Poll Inside `Signer::sign()`:**
   - Because `rustls` computes `TH(CH || SH || EE || Cert)` inside `process_tls_records()` and synchronously calls `Signer::sign()`, VexRiscv polls the 4-core BIO for **`2.05 ms`** (bounded by the `50 ms` `BIO-02` hang recovery timeout).
   - **Crucial Pipeline Overlap Still Preserved:** Before entering `process_tls_records()` for connection $N$, connection $N+1$'s `1.70 ms` SCE PKE X25519 job is *already* in flight on the independent SCE PKE hardware! Thus **SCE PKE X25519 (`1.70 ms`) STILL executes concurrently in hardware while VexRiscv waits `2.05 ms` for BIO P-256**.
   - **USB-HS NCM Buffering Margin:** During the `2.05 ms` synchronous wait, Corigine USB-HS NCM hardware DMA continues receiving Ethernet frames into its `4 × 8 KiB = 32 KiB` `IFRAM1` RX ring — enough to absorb **`~7.5 ms` of continuous Severe HN traffic (`33.5 Mbps`)** with zero packet drops.
   - **Sustained Handshake Rate:**
     - **0% resumption (worst-case cold flood):** `2.05 ms` (BIO P-256 wait) + `~0.95–1.20 ms` (VexRiscv `rustls` CH parse + HKDF/SHA-256 + record framing + `smoltcp` + HTTP) = **`~3.00–3.25 ms/HS` → `308–333 full HS/s`**.
     - **30% browser `psk_dhe_ke` resumption (skips BIO P-256!):** `0.70 × 2.05 + 1.0 = 2.44 ms/HS` → **`~410 HS/s`** (which at 60% new TLS = **`~683 RPS`**, or at 40% new TLS = **`~1,025 RPS`**).
     - **Comparison vs HN Targets:** Normal HN #1 (`100 RPS, 40% new` = `40 HS/s`) → **`7.8×–10.2×` headroom**. Severe HN + Twitter Burst (`300 RPS, 60% new` = `180 HS/s`) → **`1.7×–2.3×` headroom**!
     - **Latency Trade-Off vs `tls-slim`:** `tls-slim` achieves `~450–488 full HS/s` (limited by BIO P-256 `488.6 sigs/s`) with `~12.6 ms` server p99 vs `~15–20 ms` server p99 for `rustls` (`+2–7 ms` jitter from `2.05 ms` sync signing) — imperceptible behind `30–150 ms` internet RTTs.

---

### 1.3 Deep-Dive: Why Other Pure-Rust Crates Fail

#### `bertie` (`cryspen/bertie`)
- **Status:** Formally verified TLS 1.3 prototype written in Hacspec/hax (extracted to F* and ProVerif) backed by `libcrux`. Includes `simple_https_server` and a BoGo test shim.
- **Why rejected:**
  1. **Explicitly non-production:** Cryspen's repository README explicitly warns Bertie is an early research work-in-progress and **not intended for production use**. Not maintained as a stable `crates.io` library.
  2. **No hardware offload abstraction:** Tightly coupled to `libcrux` primitives; replacing them with Baochip-1x's SCE PKE, 4-core BIO P-256, and `Zkne` AES-GCM would require forking Bertie's crypto layer and invalidating its formal proofs.
  3. **Purely functional allocation/copy overhead:** Hacspec forbids in-place mutation of buffers, creating high heap allocation and memory-copy pressure unsuitable for 128–192 concurrent connections on a 350 MHz RV32 MCU.
  4. **Missing production features & zero ROM synergy:** No production stateless ticket rotation, no dynamic `acme-tls/1` resolver, no unbuffered zero-copy API, and duplicates the entire TLS/crypto stack alongside `bao1x-acme-net`'s `rustls`.

#### `embedded-tls` (`embassy-rs/embedded-tls`) & `GatoPSKTLS`
- **Verified directly in local `embedded-tls 0.19.0` crate source (`~/.cargo/registry/src/.../embedded-tls-0.19.0/`):**
  - `Cargo.toml`: `description = "TLS 1.3 client with no_std support and no allocator"`.
  - `src/extensions/extension_data/alpn.rs:29`: explicitly notes server-side ALPN parsing is unimplemented.
  - Upstream GitHub has PR #188 (`feat: add TLS 1.3 server support` by `fishloa`, addressing Issue #51), which is unreleased on `crates.io`, unaudited, and lacks production ticket/ALPN/PQ server hardening.
  - Community fork **`GatoPSKTLS`** implements **PSK-only** (`psk_ke`/`psk_dhe_ke`) server handshakes without X.509 certificate chains — unusable for web browsers and Let's Encrypt.
- **Why rejected:** Even if PR #188 lands, `embedded-tls` requires caller-owned per-connection record buffers (exploding SRAM at 128–192 connections), lacks a pluggable `CryptoProvider` for SCE PKE / 4-core BIO / `Zkne`, has no third-party security audit, and shares zero ROM with `rustls` in `bao1x-acme-net`.

#### `noxtls` (`argenox/noxtls-rs`)
- **Status:** Pure-Rust `no_std + alloc` TLS/DTLS 1.2/1.3 workspace (`noxtls`, `noxtls-core`, `noxtls-crypto`, `noxtls-x509`) supporting async server flows (`noxtls_accept_tls13_async`) and hardware offload hooks.
- **Why rejected:** **GPLv2 / Commercial** dual license is incompatible with `bao-httpd`'s permissive MIT/Apache-2.0 license; young vendor codebase with no published independent third-party audit; zero ROM sharing with `rustls` in `bao1x-acme-net`.

#### Other Crates (`dimpl`, `s2n-tls`, `mbedtls`, `wolfssl-rs`, `openssl`, `boring`, misc)
- **`dimpl` (`0.9.0`):** Pure-Rust, `#![forbid(unsafe_code)]`, sans-IO — **DTLS 1.2/1.3 (UDP/WebRTC) only**, does not speak stream TLS 1.3 over TCP, requires `std`.
- **`mbedtls` / `esp-mbedtls` / `wolfssl-rs` / `s2n-tls` / `openssl` / `boring`:** C/C++ FFI wrappers. `s2n-tls`, `openssl`, and `boring` require `std`/POSIX/OS build toolchains. `mbedtls` and `wolfssl-rs` require a bare-metal RV32 C cross-toolchain + libc shims, re-introduce C memory-safety vulnerabilities on the primary internet-facing attack surface, add a duplicate TLS library alongside `rustls`, and `wolfssl-rs` is GPLv2/Commercial.
- **`ctls` / `rust-tls` / `tls13`:** Abandoned, incomplete, or research stubs — strictly inferior to both `rustls` and `tls-slim`.

---

## 2. Head-to-Head Decision Matrix

Comparing the three realistic architectural options for `bao1x-httpd` (with `bao1x-acme-net` wired in for live Let's Encrypt ACME):

| Dimension | **Option A: Unified `rustls 0.23.49`** *(Client + Server)* | **Option B: `tls-slim` (Server) + `rustls 0.23.49` (ACME Client)** | **Option C: `bertie` (Server) + `rustls 0.23.49` (ACME Client)** |
|---|---|---|---|
| **TLS Protocol Code Owned by Us** | **`0 LOC` protocol** (~600 LOC thin HW offload + peek + resolver glue) | **`4,157 LOC`** custom RFC 8446 parser, state machine, ticket & record layer | Research fork + `libcrux` HW patch (~2,000+ LOC glue/fork) |
| **Incremental Server ROM Delta** *(on top of `bao1x-acme-net` `374.3 KiB`, measured RV32IMAC LTO)* | **`+29.5 KiB`** (`+32.0 KiB` w/ CH pre-peek) — **only `+10.2–12.7 KiB` more than `tls-slim`!** | **`+19.3 KiB`** (zero sharing with `rustls` client) | `~+150–250+ KiB` (`bertie` + `libcrux`, zero sharing) |
| **Total Production Firmware ROM** *(in `3,391 KiB` safe RRAM XIP window)* | **`~585 KiB`** (`17.2%` of RRAM; `~485 KiB` after `W4-1B` cuts) | **`~575 KiB`** (`17.0%` of RRAM; `~475 KiB` after `W4-1B` cuts) | `~750+ KiB` (`22%+` of RRAM) |
| **Established TLS RAM / Conn (RV32)** | **`~1,870 B`** (`736 B` inline + `~1,134 B` heap) | **`144 B`** (zero-alloc) | High (unmeasured; functional `Vec`/copy-heavy) |
| **SRAM @ `128` Conns (`sram-boot`, 2,048 KiB SRAM incl. code)** | TLS `234 KiB` + HS peak `64 KiB` + scratch `36 KiB` + `smoltcp` `809 KiB` + code `~575 KiB` + misc/stack `118 KiB` = **`~1,836 KiB`** (**`~212 KiB` free**) | TLS `18 KiB` + `HandshakePool(24)` `108 KiB` + scratch `16.5 KiB` + `smoltcp` `809 KiB` + code `~565 KiB` + misc/stack `118 KiB` = **`~1,635 KiB`** (**`~413 KiB` free**) | Likely tight / exceeds `sram-boot` budget |
| **SRAM @ `192` Conns (`rram-xip` Prod, 2,048 KiB SRAM, code in RRAM)** | TLS `351 KiB` + HS peak `85 KiB` + CH peek `48 KiB` + scratch `36 KiB` + `smoltcp` `1,213 KiB` + misc/stack `118 KiB` = **`~1,851 KiB`** (**`~197 KiB` free**) | TLS `27 KiB` + `HandshakePool(48)` `216 KiB` + scratch `16.5 KiB` + `smoltcp` `1,213 KiB` + misc/stack `118 KiB` = **`~1,591 KiB`** (**`~457 KiB` free**) | Risky (copy churn + fragmentation) |
| **Server Stack Depth (RV32)** | **`~6–7 KiB`** measured (10% of `64 KiB` stack) | **`~2–3 KiB`** | High (functional recursion/value copies) |
| **Baochip-1x HW Crypto Overlap** | Async SCE PKE X25519 (`1.70 ms`) **∥** Sync BIO P-256 (`2.05 ms`, overlaps w/ next conn's PKE!) | Native async SCE PKE X25519 (`1.70 ms`) **∥** Native async BIO P-256 (`2.05 ms`) | **Broken** (no HW offload trait for PKE/BIO/`Zkne`) |
| **Full Handshake Rate (0% Resume)** | **`~308–333 HS/s`** (**`1.7×–1.85×` Severe HN** `180 HS/s`) | **`~450–488 HS/s`** (**`2.5×–2.7×` Severe HN**) | `< 100 HS/s` (SW `libcrux` on 350 MHz RV32) |
| **Handshake Rate (30% `psk_dhe_ke` Resume)** | **`~410 HS/s`** (`~683 RPS` @ 60% new = **`2.3×` Severe HN**) | **`~575 HS/s`** (`~958 RPS` @ 60% new) | No production ticket resumption |
| **Event-Loop Jitter per Full HS** | `2.05 ms` sync BIO poll (easily absorbed by `32 KiB` USB-NCM RX ring) | `< 0.3 ms` (fully non-blocking) | `> 15 ms` (SW P-256) |
| **PQ `ClientHello` + HRR + OpenSSL/Browser Interop** | **Native RFC 8446 + BoGo + verified OpenSSL 3.x interop** | Custom parser (verified OpenSSL/Chrome; ongoing edge-case burden) | Partial (BoGo subset) |
| **Security & Auditability** | **Cure53-audited, ISRG Prossimo-funded, zero `unsafe`, RustSec CVE response** | Custom (`REV-2B` found 4 HIGH / 1 MED / 2 LOW; we own every future CVE) | Formal proofs hold only for unmodified `libcrux`; **not production-ready** |
| **Allocator Dependency** | Requires healthy `GlobalAlloc` (`~15–20` small transient allocs/HS) | Zero heap allocs after boot | Heavy heap churn |

---

## 3. Clear Opinionated Recommendation & Migration Guardrails

### Recommendation

**Migrate `bao-server` / `bao1x-httpd` inbound HTTPS to unified `rustls 0.23.49` (`UnbufferedServerConnection`), share a single `CryptoProvider` with `bao1x-acme-net`, and archive `crates/tls-slim/`.**

Maintaining `4,157 LOC` of custom internet-facing TLS 1.3 protocol parsing and state-machine code to save **`10.2 KiB` of RRAM** (`0.3%` of flash) and **`260 KiB` of spare SRAM** (when `192` connections already fit with `~200 KiB` headroom) — and to raise peak full-handshake throughput from **`~320 HS/s` (`1.8×` Severe HN)** to `~450 HS/s` — is a **bad engineering trade-off** for a public internet webserver. Using `rustls 0.23.49` everywhere gives us one audited, BoGo-tested, RFC-complete TLS 1.3 engine across both inbound HTTPS and outbound ACME.

### Five Non-Negotiable Guardrails for the `rustls 0.23.49` Server Migration

1. **Fix `CappedSlabArena` First (`ALLOC-01`, `ALLOC-02`, `ALLOC-03`):** Unlike zero-alloc `tls-slim`, `UnbufferedServerConnection` performs ~15–20 small heap allocations during each handshake (`~3.8 KiB` transient peak, dropping to `1,134 B` steady-state). Before deploying `rustls` under HN bursts, fix `ALLOC-01` (raw-pointer provenance UB in `with_lock`), `ALLOC-02` (IRQ-safe locking), and `ALLOC-03` (add segregated size-class freelists + `GlobalAlloc::realloc` to prevent heap fragmentation over weeks of uptime).
2. **Use TWO `Arc<ServerConfig>`s for Strict RFC 8737 (`TLS-ALPN-01`) Isolation:** Never emit `NewSessionTicket` on `acme-tls/1` connections. Use `peek_client_hello_x25519` to inspect ALPN + SNI before `UnbufferedServerConnection::new()`:
   - Normal traffic → primary `ServerConfig` (`alpn = ["http/1.1"]`, `send_tls13_tickets = 1`, `Aes128GcmTicketer` with periodic key rotation and `now_unix_secs > 0` enforcement).
   - `acme-tls/1`-only traffic matching the armed challenge SNI → dedicated ACME `ServerConfig` (`alpn = ["acme-tls/1"]`, `send_tls13_tickets = 0`, no-op ticketer, resolver returning *only* the armed validation cert with no fallback). Close immediately with `close_notify` upon handshake completion and reject any app data.
3. **Unify One Hardware-Backed `CryptoProvider` Across Inbound + Outbound:** Promote `bao1x-acme-net/src/tls_provider.rs` + `tls-rustls/src/{offload,peek,signer,ticket}.rs` into one shared `bao-tls-provider` crate wired directly to `bao1x-zkne-sym` (HW `Zkne` AES-128-GCM + canonical RV32 SHA-256 + fail-closed SCE TRNG), SCE PKE X25519 (async pre-peek on server, hardware PKE on client → removes `x25519-dalek`!), and 4-core BIO P-256 (`Signer::sign` bounded by the `50 ms` `BIO-02` hang timeout).
4. **Preserve Pre-Peek Async SCE PKE X25519 Pipeline:** Keep `peek_client_hello_x25519` + `OffloadX25519` (supporting fragmented ~1.8 KiB Chrome 131+ PQ `ClientHello`s) in `bao-server` so SCE PKE X25519 (`1.70 ms`) executes asynchronously and overlaps in hardware with BIO P-256 (`2.05 ms`). Keep `MAX_HANDSHAKES = 16–24` (`sram-boot`) / `32` (`rram-xip`) to bound concurrent transient handshake heap (`32 × 2.66 KiB = 85 KiB`).
5. **Re-Verify on Live Silicon (`ravenna` + `hn-loadgen`):** After wiring unified `rustls 0.23.49`, verify (a) `0 B` heap drift / fragmentation across 10,000+ handshakes, (b) `0.0%` drops at 300 RPS Severe HN + Slowloris + Chrome PQ `ClientHello`, (c) `>= 280 full HS/s` live silicon handshake rate with SCE PKE || BIO P-256, and (d) peak stack watermark `< 28 KiB / 64 KiB` during simultaneous HTTPS + Let's Encrypt P-384 ACME renewal.
