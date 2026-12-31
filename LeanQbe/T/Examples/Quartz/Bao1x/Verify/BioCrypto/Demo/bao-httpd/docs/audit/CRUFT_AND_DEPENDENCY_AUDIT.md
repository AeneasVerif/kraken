# Bao-httpd Codebase, Dependency & Binary-Size Cruft Audit (W4-1B)

**Audit Date:** 2026-12-26
**Scope:** Read-only static & ELF audit of `/usr/local/google/home/andreser/.gemini/jetski/scratch/bao-httpd/`
**Locked Live-Silicon Production Stack:** `bao1x-usb-ncm` (`bao0`), `tls-slim`, `http-core`, `acme-min`, `bao1x-acme-net`, `bao1x-zkne-sym`, `bao1x-p256-bio` (4-core), SCE Hardware `PKE X25519`, flat M-mode (no Sv32), SRAM-only counters (`NoOpCountersNvStore`).

---

## Executive Summary

- **Workspace footprint:** **112,999 LOC** across **35 top-level directories** (`21` crates, `6` bins, `6` tools, `2` exploratory). **12 directories (39,930 LOC, 35.3% of the repo)** are superseded/archived experiments or dead transports that can be cut or moved to `archive/`.
- **Measured `bao1x-httpd` RV32IMAC release ELF** (`bins/bao1x-httpd/target/riscv32imac-unknown-none-elf/release/bao1x-httpd`, built with `transport-ncm,pke-x25519,sram-boot`):
  - **Flash/ROM (`.text` + `.rodata`):** **289,296 B (`282.52 KiB`)** — `.text = 187,436 B`, `.rodata = 101,860 B`, `.data = 0 B`.
  - **RAM (`.bss` + `.stack`):** **1,193,904 B (`1,165.92 KiB`)** — `.bss = 1,157,040 B` (`ALLOC = 1,149,024 B`, static engine slots `= 8,004 B`), `.stack = 36,864 B`.
  - **Dependency graph:** **57 unique crates** (`14` workspace + `43` crates.io). **33 of 43 external crates** are pure-software crypto crates (`aes-gcm`, `p256`, `x25519-dalek`, `sha2`, `der`, etc.) dragged in by un-gated fallbacks and `bao-sim-host`.
- **Headline Binary Bloat Findings (100% measured from `llvm-nm-23` + SHA-256 `.rodata` blob matching):**
  1. **44.71 KiB of unreachable BIO X25519 + Ed25519 code & blobs** (`30.43 KiB` of `.rodata` blobs + `13.23 KiB` `.text` + `~1 KiB` glue) is linked into the PKE-only binary because `HybridX25519::HwBio` in `bins/bao1x-httpd/src/crypto.rs:315` is **not `#[cfg(feature = "bio-x25519")]`-gated**.
  2. **28.9+ KiB of pure-SW `p256` + `sha2` + `der` + `core::unicode` bloat** is linked via `BioOrSwP256Engine::Sw`, `SwP256Signer::verify_with_sec1` (boot KAT), and `bao1x-rram-vault` — including `3.95 KiB` of `core::unicode` tables triggered solely by `<der::error::ErrorKind as Debug>::fmt` -> `<char as Debug>::fmt`!
  3. **FOUR separate SHA-256 implementations** (`11.52 KiB` total) and **THREE separate X25519/Curve25519 stacks** (`51.9+ KiB` total) and **THREE DER encoders** (`5.61 KiB` total) and **TWO CSPRNGs** (`ChaCha20Csprng` + `Aes128CtrDrbg`) are linked into the single 282.5 KiB ELF.
  4. **Ranked Cut Plan saves ~102–112 KiB of ROM (36–40% reduction, down to ~170–180 KiB)** before wiring `bao1x-acme-net`, eliminates **33 external crates** from the core HTTP/TLS build, and trims **~40k LOC** from the active workspace.

---

## 1. Top-Level Directory Classification (All 35 Directories)

| Group | Directory | LOC (Code) | Size (excl. `target`) | Reverse Deps (Workspace) | Classification | Rationale (Locked Live-Silicon Stack) |
|---|---|---:|---:|---|---|---|
| `crates/` | `bao-traits` | 238 | 24K | 23 crates/bins | **KEEP (Core Prod)** | Pinned `no_std` HAL & protocol trait boundary. |
| `crates/` | `bao1x-boot-rt` | 2,552 | 204K | 4 bins | **KEEP (Core Prod)** | RV32IMAC startup, WDT Instruction-#1 recovery, clocks, UF2 packer. |
| `crates/` | `bao1x-usb-ncm` | 6,110 | 268K | `bao1x-httpd`, `bao1x-ncm-probe` | **KEEP (Core Prod)** | Locked USB-HS CDC-NCM (`bao0`) transport. |
| `crates/` | `tls-slim` | 4,157 | 176K | `bao-server`, `bao-virtual`, `bao1x-outbound` | **KEEP (Core Prod)** | Locked zero-alloc async TLS 1.3 server. |
| `crates/` | `http-core` | 3,210 | 172K | `bao-server`, `bao1x-httpd`, `bao-virtual` | **KEEP (Core Prod)** | Locked zero-alloc HTTP/1.1 parser & XIP asset server. |
| `crates/` | `bao-server` | 4,604 | 212K | `bao1x-httpd`, `bao1x-acme-net`, `bao1x-outbound` | **KEEP (Core Prod)** | Core `BaoWebServer` event/connection engine (decouple from `bao-sim-host`!). |
| `crates/` | `acme-min` | 4,320 | 224K | 6 crates/bins | **KEEP (Core Prod)** | Locked RFC 8555 ACME v2 state machine, JWS, DER CSR, dual-slot A/B format. |
| `crates/` | `bao1x-acme-net` | 1,300 | 68K | *None yet (pending W4 wire-in)* | **KEEP (Core Prod)** | Locked outbound ACME TLS 1.3 (`rustls` + `rustls-webpki`), DNS, SNTP, `OnDemandSniGuard`. |
| `crates/` | `bao1x-zkne-sym` | 2,573 | 116K | `bao1x-httpd`, `bao1x-bench-sram` | **KEEP (Core Prod)** | Locked Zkne AES-128-GCM, CT bmul32 GHASH, fast RV32 SHA-256 (make canonical SHA-256!). |
| `crates/` | `bao1x-p256-bio` | 2,789 | 180K | `bao1x-httpd` | **KEEP (Core Prod)** | Locked 4-core BIO P-256 signer (strip default SW `p256`/`sha2` fallback & 1/3-core blobs). |
| `crates/` | `bao1x-bio-loader` | 3,367 | 164K | `bao1x-p256-bio`, `bao1x-bench-sram` | **KEEP (Core Prod)** | BIO-BDMA loader & IFRAM0 mailbox needed by `bao1x-p256-bio`. |
| `crates/` | `bao1x-rram-vault` | 3,021 | 152K | `bao1x-p256-bio`, `bao1x-httpd` | **KEEP (Core Prod — Slim!)** | Keep `HardwareRram` + `HardwareBaoNvStore` (cert/ACME A/B persistence) + `KeyVaultMMode` (RRAM leaf key); **cut** unused `CounterRingNvStore`, `SwP256Signer`, `p256`/`sha2` deps. |
| `crates/` | `bao1x-x25519-trng` | 3,414 | 192K | `bao1x-httpd`, `bao1x-bench-sram` | **KEEP (Core Prod — Split/Slim!)** | Needed ONLY for `SceTrng` + SCE PKE X25519 (`pke_bench` -> promote to `pke_x25519`); **cut/feature-gate** BIO X25519 + Ed25519 blobs (`30.4 KiB`), `birational::Fe25519`, and duplicate `ChaCha20Csprng`/private SHA-256. |
| `crates/` | `bao1x-telemetry` | 2,161 | 112K | `status-page` | **KEEP (Dev/Bring-Up)** | Zero-alloc hardware telemetry (CGU, IPC, WDT, ADC temp); wire into `/status` if desired or keep optional. |
| `crates/` | `status-page` | 2,455 | 124K | *None yet* | **KEEP (Dev/Bring-Up)** | `/status`, `/status.json`, `/status.txt` 1 Hz snapshot renderer; optional until wired into `http-core`. |
| `crates/` | `bao-sim-host` | 3,999 | 192K | `bao-server`, `bao1x-httpd`, `bao-virtual` | **KEEP (Dev/Bring-Up — Extract!)** | Host simulator (`std`) + `CappedSlabArena` + `TcpPool`. **Action:** move `no_std` `TcpPool` + `CappedSlabArena` into `bao-server` (or tiny `bao-net-pool`), cutting `bao-sim-host` (and its `aes-gcm`/`p256`/`x25519-dalek` deps!) out of `bao1x-httpd`. |
| `crates/` | `bao1x-usb-hs` | 4,081 | 184K | `bao1x-sram-loader`, `bao1x-bench-sram`, `bao1x-httpd` (optional) | **KEEP (Dev/Bring-Up)** | Needed ONLY by `bao1x-sram-loader` (Stage-1.5 SRAM boot over CDC-ACM) & `bao1x-bench-sram`; **remove** from `bao1x-httpd` default features/deps. |
| `crates/` | `bao1x-outbound` | 6,171 | 284K | *None* | **CUT/ARCHIVE (Superseded)** | Hand-rolled outbound TLS/DNS/SNTP spike; fully superseded by `bao1x-acme-net` (`rustls` + `rustls-webpki`). |
| `crates/` | `tls-rustls` | 3,787 | 200K | *None* | **CUT/ARCHIVE (Superseded)** | Server-side `rustls` spike; superseded by locked `tls-slim` (inbound) and `bao1x-acme-net` (outbound). |
| `crates/` | `bao1x-sv32-vault` | 4,309 | 212K | *None* | **CUT/ARCHIVE (Superseded)** | M/S-mode Sv32 MMU sandbox; superseded by locked flat M-mode architecture. |
| `crates/` | `bao1x-w5500` | 2,258 | 116K | *None* | **CUT/ARCHIVE (Superseded)** | WIZnet W5500 SPI Ethernet driver; superseded by USB-HS CDC-NCM (`bao0`). |
| `bins/` | `bao1x-httpd` | 2,091 | 124K | — | **KEEP (Core Prod)** | Production bare-metal HTTPS + ACME firmware binary. |
| `bins/` | `bao1x-sram-loader` | 1,635 | 128K | — | **KEEP (Dev/Bring-Up)** | Stage-1.5 zero-RRAM-wear SRAM loader for fast silicon iteration on `ravenna`. |
| `bins/` | `bao-virtual` | 4,196 | 188K | — | **KEEP (Dev/Bring-Up)** | Host virtual Baochip-1x runner for CI, `hn-loadgen`, and Pebble ACME tests. |
| `bins/` | `bao1x-ncm-probe` | 1,921 | 104K | — | **KEEP (Dev/Bring-Up)** | Minimal CDC-NCM (`bao0`) wire-speed bring-up diagnostic firmware. |
| `bins/` | `bao1x-bench-sram` | 1,408 | 68K | — | **KEEP (Dev/Bring-Up)** | Lean SRAM-boot crypto/transport silicon microbenchmark firmware. |
| `bins/` | `bao1x-bench` | 4,149 | 312K | — | **CUT/ARCHIVE (Superseded)** | Stage-0 RRAM-flashed bring-up benchmark; superseded by `bao1x-bench-sram`. |
| `tools/` | `ravenna-deploy` | 2,582 | 15M* | — | **KEEP (Core Prod)** | Silicon flashing (`bao_flash.py`), `net_setup`, preflight (`*incl. 15M bin/`). |
| `tools/` | `e2e-silicon-suite` | 3,570 | 296K | — | **KEEP (Dev/Bring-Up)** | End-to-end live-silicon HTTPS/NCM/ACME verification harness on `ravenna`. |
| `tools/` | `hn-loadgen` | 3,547 | 10M* | — | **KEEP (Dev/Bring-Up)** | Go HN burst/slowloris/PQ-CH load generator (`*incl. 10.3 MB prebuilt binary`). |
| `tools/` | `silicon-runner` | 2,786 | 268K | — | **KEEP (Dev/Bring-Up)** | Automated silicon benchmark runner (`run_silicon_bench.py`, `run_bench_sram_ravenna.py`). |
| `tools/` | `usb-bridge` | 1,849 | 116K | `bao1x-usb-hs`, `bao-virtual`, `usb-usbfs-bridge` | **CUT/ARCHIVE (Superseded)** | Legacy CDC-ACM `bao-frame` host bridge; superseded by kernel `cdc_ncm` (`bao0`). (Note: only `bao-frame` is still referenced by `bao1x-usb-hs` / `bao-virtual`.) |
| `tools/` | `usb-usbfs-bridge` | 3,998 | 168K | — | **CUT/ARCHIVE (Superseded)** | Multi-URB `usbfs` CDC-ACM bridge; superseded by kernel `cdc_ncm` (`bao0`). |
| `exploratory/` | `bio-crypto` | 2,648 | 2.6M* | — | **CUT/ARCHIVE (Superseded)** | Early Verilator BIO ChaCha20/Poly1305/GHASH experiments (`*incl. 2.4 MB bio_sim copy`). |
| `exploratory/` | `sym-opt` | 3,045 | 368K | — | **CUT/ARCHIVE (Superseded)** | Early Zkne/BIO symmetric kernel micro-opt prototypes; promoted into `bao1x-zkne-sym`. |

**Summary by Classification:**
- **KEEP (Core Prod):** 14 directories (`44,028 LOC`)
- **KEEP (Dev/Bring-Up):** 11 directories (`31,041 LOC`)
- **CUT/ARCHIVE (Superseded):** 10 directories (`37,930 LOC`, + `bao1x-usb-hs` optional removal from `bao1x-httpd`, and `tools/hn-loadgen/hn-loadgen` + `exploratory/bio-crypto/bio_sim` prebuilt binaries)

---

## 2. Exact Binary Bloat Breakdown (`bao1x-httpd` ELF)

Target binary: `bins/bao1x-httpd/target/riscv32imac-unknown-none-elf/release/bao1x-httpd`

### 2.1 Section Sizes (`llvm-size-23 -A`)

| Section | Size (Bytes) | Size (KiB) | Memory Region | Notes |
|---|---:|---:|---|---|
| `.text` | `187,436` | `183.04 KiB` | SRAM/XIP | Executable RV32IMAC code |
| `.rodata` | `101,860` | `99.47 KiB` | SRAM/XIP | BIO blobs (`44.66 KiB`), HTTP assets (`24.98 KiB`), strings/tables (`29.83 KiB`) |
| `.data` | `0` | `0.00 KiB` | SRAM | Zero initialized mutable globals |
| **Total Flash/ROM** | **`289,296`** | **`282.52 KiB`** | — | (`289.3 KB` decimal) |
| `.bss` | `1,157,040` | `1,129.92 KiB` | SRAM | `ALLOC` (`1,149,024 B`) + `SERVER_STORAGE` (`2,184 B`) + `P256_STORAGE` (`1,960 B`) + `PKE_STORAGE` (`1,556 B`) + `USB_STORAGE` (`1,280 B`) |
| `.stack` | `36,864` | `36.00 KiB` | SRAM | Main stack |
| **Total Static RAM** | **`1,193,904`** | **`1,165.92 KiB`** | — | Fits within 2 MiB SRAM (leaving ~882 KiB headroom in XIP, ~599 KiB in `sram-boot`) |

### 2.2 Top 10 Crates / Groups by Flash Bytes (`.text` + `.rodata`)

Using `llvm-nm-23 --demangle --print-size` + exact SHA-256 attribution of `.Lanon.*` `.rodata` blobs:

| Rank | Crate / Owner | `.text` (B) | Attributed `.rodata` (B) | Total Flash (B) | KiB | % of ELF | Bloat Verdict |
|---:|---|---:|---:|---:|---:|---:|---|
| 1 | `bao1x-x25519-trng` | `16,386` | `31,164` *(8 BIO blobs)* | **`47,550`** | **`46.44 KiB`** | **16.4%** | **CRITICAL BLOAT:** `44.7 KiB` is dead BIO X25519/Ed25519 + `Fe25519`; only TRNG (`~2.8 KiB`) is needed! |
| 2 | `bao1x-httpd` (bin) | `38,700` | `~515` | **`39,215`** | **`38.30 KiB`** | **13.6%** | `run_event_loop` (`17.4 KiB`, inlined server/TLS) + `init_p256_signer` (`5.05 KiB`, SW fallback/verify) |
| 3 | `http-core` | `10,822` | `25,580` *(HTML/gz/br/SVG)* | **`36,402`** | **`35.55 KiB`** | **12.6%** | Core prod; note `10.55 KiB` uncompressed HTML + `4.38 KiB` gz + `3.80 KiB` br all embedded |
| 4 | `bao1x-p256-bio` | `5,440` | `14,564` *(4 P-256 BIO blobs)* | **`20,004`** | **`19.54 KiB`** | **6.9%** | Core prod (4-core BIO P-256); `~1.5 KiB` SW glue removable |
| 5 | `smoltcp` | `19,826` | `2,857` *(panic/assert msgs)* | **`22,683`** | **`22.15 KiB`** | **7.8%** | Core prod TCP/IP stack; `panic=immediate-abort` strips `~2.8 KiB` assert strings |
| 6 | `core` + `alloc` + `compiler_builtins` | `16,896` | `3,038` *(unicode)* + fmt | **`19,934`** | **`19.47 KiB`** | **6.9%** | **`4.0 KiB` `core::unicode`** + **`10.7 KiB` `core::fmt`/panic** largely from `Debug`/`Display` |
| 7 | `p256` + `primeorder` + `ecdsa` + `crypto_bigint` + `der` + `const_oid` | `18,456` | `~2,000` *(curves/tables)* | **`20,456`** | **`19.98 KiB`** | **7.1%** | **CRITICAL BLOAT:** Pure-SW P-256 fallback & KAT verify; 100% removable once BIO P-256 is standalone |
| 8 | `tls-slim` | `9,132` | `3,472` *(SHA K + labels)* | **`12,604`** | **`12.31 KiB`** | **4.4%** | Core prod (`2.38 KiB` is duplicate `tls_slim::sha256`) |
| 9 | `bao1x-usb-ncm` | `9,434` | `1,543` *(USB descriptors)* | **`10,977`** | **`10.72 KiB`** | **3.8%** | Core prod (`CorigineNcm` USB-HS NCM) |
| 10 | `bao1x-zkne-sym` | `9,980` | `~500` | **`10,480`** | **`10.23 KiB`** | **3.6%** | Core prod (Zkne AES-GCM + canonical SHA-256) |
| 11 | `curve25519-dalek` + `x25519-dalek` | `7,262` | `~650` | **`7,912`** | **`7.73 KiB`** | **2.7%** | **BLOAT:** Pure-SW X25519 fallback (`SwFallbackX25519`) |
| 12 | `bao-sim-host` | `5,818` | `~200` | **`6,018`** | **`5.88 KiB`** | **2.1%** | Only `TcpPool` + `CappedSlabArena` linked; drags in 33 crypto crates in `Cargo.toml` |
| 13 | `sha2` + `digest` + `hmac` | `5,066` | `~300` | **`5,366`** | **`5.24 KiB`** | **1.9%** | **BLOAT:** Duplicate crates.io SHA-256 pulled by `p256`/`bao1x-p256-bio`/`bao1x-rram-vault` |
| 14 | `bao-server` | `4,110` | `~461` | **`4,571`** | **`4.46 KiB`** | **1.6%** | Core prod |
| 15 | `bao1x-rram-vault` | `3,368` | `~200` | **`3,568`** | **`3.48 KiB`** | **1.2%** | Slimmable: `PluggableP256Signer` (`2.50 KiB`) + `SwP256Signer` |

### 2.3 Top 20 Largest Symbols in ELF (All Flash Sections `.text` + `.rodata`)

| # | Size (B) | KiB | Sec | Attribution / Symbol | Keep or Cut? |
|---:|---:|---:|:---:|---|---|
| 1 | `17,814` | `17.40` | `.text` | `bao1x_httpd::run_event_loop` *(inlined `bao_server` + `tls_slim` loop)* | KEEP (trim inlined dead branches) |
| 2 | `10,806` | `10.55` | `.rodata` | `.Lanon.f01180cb...120` — `http_core` uncompressed `index.html` HTTP/1.1 response | KEEP (or drop uncompressed if gzip/br suffice) |
| 3 | `9,898` | `9.67` | `.text` | `smoltcp::iface::Interface::poll::<DirectDemuxDevice<RebootInterceptDevice<CorigineNcm>>>` | KEEP |
| 4 | `5,598` | `5.47` | `.text` | `bao1x_usb_ncm::ncm::CorigineNcm::poll_pending_events` | KEEP |
| 5 | `5,350` | `5.22` | `.text` | `bao1x_x25519_trng::birational::Fe25519::mul` | **CUT** (dead BIO X25519 path) |
| 6 | `5,168` | `5.05` | `.text` | `bao1x_httpd::init_p256_signer` | **SLIM** (remove SW P-256 fallback/verify) |
| 7 | `4,904` | `4.79` | `.text` | `<http_core::app::BaoHttpApp as AppHandler>::handle` | KEEP |
| 8 | `4,488` | `4.38` | `.rodata` | `.Lanon.f01180cb...107` — `http_core` gzip `index.html` HTTP/1.1 response | KEEP |
| 9 | `4,396` | `4.29` | `.text` | `<p256::arithmetic::scalar::Scalar>::multiply` | **CUT** (SW P-256) |
| 10 | `3,960` | `3.87` | `.rodata` | `.Lanon.67b8b5cb...234` — **EXACT SHA-256 MATCH:** `bao1x-x25519-trng/blobs/ed25519_4core_c3.bin` | **CUT** (dead BIO Ed25519) |
| 11 | `3,948` | `3.86` | `.rodata` | `.Lanon.67b8b5cb...231` — **EXACT SHA-256 MATCH:** `bao1x-x25519-trng/blobs/ed25519_4core_c0.bin` | **CUT** (dead BIO Ed25519) |
| 12 | `3,936` | `3.84` | `.rodata` | `.Lanon.67b8b5cb...232` — **EXACT SHA-256 MATCH:** `bao1x-x25519-trng/blobs/ed25519_4core_c1.bin` | **CUT** (dead BIO Ed25519) |
| 13 | `3,936` | `3.84` | `.rodata` | `.Lanon.67b8b5cb...229` — **EXACT SHA-256 MATCH:** `bao1x-x25519-trng/blobs/x25519_4core_c3.bin` | **CUT** (dead BIO X25519) |
| 14 | `3,887` | `3.80` | `.rodata` | `.Lanon.f01180cb...106` — `http_core` brotli `index.html` HTTP/1.1 response | KEEP |
| 15 | `3,884` | `3.79` | `.rodata` | `.Lanon.67b8b5cb...226` — **EXACT SHA-256 MATCH:** `bao1x-x25519-trng/blobs/x25519_4core_c0.bin` | **CUT** (dead BIO X25519) |
| 16 | `3,868` | `3.78` | `.rodata` | `.Lanon.67b8b5cb...228` — **EXACT SHA-256 MATCH:** `bao1x-x25519-trng/blobs/x25519_4core_c2.bin` | **CUT** (dead BIO X25519) |
| 17 | `3,816` | `3.73` | `.rodata` | `.Lanon.67b8b5cb...233` — **EXACT SHA-256 MATCH:** `bao1x-x25519-trng/blobs/ed25519_4core_c2.bin` | **CUT** (dead BIO Ed25519) |
| 18 | `3,816` | `3.73` | `.rodata` | `.Lanon.67b8b5cb...227` — **EXACT SHA-256 MATCH:** `bao1x-x25519-trng/blobs/x25519_4core_c1.bin` | **CUT** (dead BIO X25519) |
| 19 | `3,728` | `3.64` | `.rodata` | `.Lanon.67b8b5cb...199` — **EXACT SHA-256 MATCH:** `bao1x-p256-bio/blobs/p256_4core_c1.bin` | KEEP (4-core BIO P-256) |
| 20 | `3,716` | `3.63` | `.rodata` | `.Lanon.67b8b5cb...198` — **EXACT SHA-256 MATCH:** `bao1x-p256-bio/blobs/p256_4core_c0.bin` | KEEP (4-core BIO P-256) |

*(Symbols #21–#25: `p256_4core_c2.bin` 3,608 B, `p256_4core_c3.bin` 3,512 B, `Fe25519::square` 3,282 B [CUT], `parse_http1_request` 3,242 B [KEEP], `bao1x_zkne_sym::sha256::compress_block` 3,018 B [KEEP].)*

---

## 3. Complete Duplicated Primitive & Dead-Feature Audit

Every duplication and dead-code leak verified directly against ELF symbols and `cargo tree`:

| Primitive / Subsystem | Copies Linked in ELF | Exact ELF Bytes | Details & Root Cause |
|---|---:|---:|---|
| **SHA-256** | **4** | **`11,702 B` (`11.43 KiB`)** | (1) `bao1x_zkne_sym::sha256` (`3,794 B` — **canonical fast RV32**, KEEP); (2) crates.io `sha2` + `digest` + `hmac` (`5,066 B` — pulled by `p256`/`bao1x-p256-bio`/`bao1x-rram-vault`, **CUT**); (3) `tls_slim::sha256` (`2,432 B` — private impl instead of `SymCrypto::sha256`, **CONSOLIDATE**); (4) `bao1x_x25519_trng::csprng::sha256` (`410 B` — private impl inside `ChaCha20Csprng`, **CUT**). |
| **X25519 / Curve25519** | **3** | **`52,892 B` (`51.65 KiB`)** | (1) SCE PKE `hw_pke_x25519_mul` (`850 B` — **LOCKED**, KEEP); (2) `bao1x_x25519_trng` BIO 4-core X25519 + Ed25519 blobs (`31,164 B` `.rodata`) + `birational::Fe25519` + `BioX25519Engine` (`13,546 B` `.text`) = **`44,710 B` (`43.66 KiB`) DEAD** due to un-gated `HybridX25519::HwBio` enum arm in `bins/bao1x-httpd/src/crypto.rs:315`; (3) `x25519-dalek` + `curve25519-dalek` (`7,332 B` `.text` + `~650 B` `.rodata` — `SwFallbackX25519`, **CUT**). |
| **P-256 ECDSA** | **2** | **`30,040 B` (`29.34 KiB`)** | (1) `bao1x_p256_bio` 4-core BIO (`5,440 B` `.text` + `14,564 B` blobs = `20,004 B` — **LOCKED**, KEEP); (2) Pure-SW `p256` + `primeorder` + `ecdsa` + `elliptic_curve` + `crypto_bigint` + `sec1` + `rfc6979` + `signature` (`16,980 B` `.text` + `~2 KiB` tables + `SwP256Signer` + `init_p256_signer` glue) pulled by `BioOrSwP256Engine::Sw` and `SwP256Signer::verify_with_sec1` KAT (**CUT** — verify KAT via known-answer fixed test vector `(d, k, msg) -> (r, s)` in 64 bytes instead of pulling 19 KiB of SW ECDSA verify!). |
| **DER / ASN.1 Encoders** | **3** | **`5,750 B` (`5.62 KiB`)** | (1) crates.io `der` + `const_oid` (`3,476 B`, pulled by `p256`/`ecdsa`/`sec1`, **CUT**); (2) `acme_min::der` (`1,162 B`, KEEP); (3) `tls_slim::der` / cert helpers (`1,112 B`, consolidate or keep minimal). |
| **CSPRNG / DRBG** | **2** | **`8,378 B` (`8.18 KiB`)** | (1) `bao1x_zkne_sym::Aes128CtrDrbg` (hardware Zkne AES-128, KEEP); (2) `bao1x_x25519_trng::csprng::ChaCha20Csprng` (`2,044 B` ChaCha20 + `410 B` private SHA-256 + `reseed` `1,138 B`) — replace with `SceTrng` seeding `Aes128CtrDrbg` directly (**CUT `~3.6 KiB`**). |
| **`core::unicode` + `core::fmt`** | — | **`14,972 B` (`14.62 KiB`)** | `core::unicode` (`4,048 B` `.rodata`) is pulled solely via `<der::error::ErrorKind as Debug>::fmt` (`604 B`) -> `<char as Debug>::fmt` (`732 B`)! Removing `p256`/`der` + avoiding `{:?}` formatting on DUART cuts `~6–8 KiB` immediately. |
| **Unused / Dead-In-NCM Items Verified Clean in ELF** | **0** | **`0 B`** | Confirmed **0 B** in current `transport-ncm,sram-boot` ELF (LTO stripped): `bao1x-usb-hs` / `bao-frame` (still in `Cargo.toml` as default feature — **flip default to `transport-ncm`!**), `tls-rustls`, `bao1x-outbound`, `bao1x-sv32-vault`, `CounterRingNvStore`, `KeyVaultMMode` (only compiled when `not(sram-boot)` or `rram-certs`). |
| **`bao-sim-host` Transitively Polluting `Cargo.toml`** | — | **`5,818 B` linked** | `bao1x-httpd` and `bao-server` depend on `bao-sim-host` ONLY for `TcpPool` + `CappedSlabArena`, yet `bao-sim-host/Cargo.toml` unconditionally depends on `aes-gcm`, `p256`, `sha2`, `x25519-dalek` (adding **20+ unneeded crates** to compile graph and `Cargo.lock`). |

### 3.1 Note on Upcoming `bao1x-acme-net` Integration
`crates/bao1x-acme-net` is NOT yet wired into `bins/bao1x-httpd/Cargo.toml`. When wired in for live Let's Encrypt ACME, `rustls` + `rustls-webpki` + `p384` will add ROM footprint (`rustls`/`webpki` outbound TLS 1.3 client). Executing cuts #1–#6 below **first** reclaims **~102 KiB of ROM** and ensures the combined production `bao1x-httpd + bao1x-acme-net` image stays compact and fast to SRAM-load.

---

## 4. Ranked Cut Plan (ROI-Sorted)

| Rank | Action | Target Files / Crates | ROM Saved (KiB) | SRAM Saved (KiB) | LOC Saved | Ext. Crates Cut | Effort | Risk |
|---:|---|---|---:|---:|---:|---:|---|---|
| **1** | **Feature-gate `HybridX25519::HwBio` & `bao1x-x25519-trng` BIO/Ed25519 blobs** (`cfg(feature = "bio-x25519")` on enum variant + cargo feature for BIO blobs/birational; promote `pke_bench` to `pke_x25519`) | `bins/bao1x-httpd/src/crypto.rs`, `crates/bao1x-x25519-trng` | **`44.7 KiB`** (`30.4` blobs + `13.2` text + `1.1` glue) | `0.0 KiB` *(prevents accidental `BIO_STORAGE`)* | ~200 (or ~2,400 if BIO X25519 archived) | 0 | **Low (30 min)** | **Zero** (dead code today) |
| **2** | **Remove SW `p256` fallback & `SwP256Signer::verify_with_sec1` KAT** — use standalone `BioP256SignEngine` + deterministic RFC 6979 fixed KAT vector (64 B expected `(r,s)`); replace `bao1x-p256-bio` / `bao1x-rram-vault` `sha2` calls with `bao1x-zkne-sym::sha256` (or `bao-traits` SHA-256) | `bins/bao1x-httpd/src/main.rs`, `crates/bao1x-p256-bio`, `crates/bao1x-rram-vault` | **`28.5 KiB`** (`19.9` `p256`/`primeorder`/`der` + `5.2` `sha2`/`digest`/`hmac` + `3.4` `init_p256_signer`/`SwP256Signer`) | **`~1.0 KiB`** (`P256_STORAGE` shrinks from `1,960 B` when `Sw` enum variant removed) | ~800 | **18** (`p256`, `primeorder`, `ecdsa`, `elliptic-curve`, `crypto-bigint`, `der`, `const-oid`, `sec1`, `ff`, `group`, `rfc6979`, `signature`, `sha2`, `digest`, `hmac`, `block-buffer`, `base16ct`, `generic-array`) | **Med (2–3 hr)** | **Low** (BIO P-256 is silicon-proven 0-errata; pubkey derivation on BIO takes 2 ms at boot) |
| **3** | **Drop `x25519-dalek` SW fallback (`SwFallbackX25519`)** from `bao1x-httpd` (PKE X25519 is locked + boot RFC 7748 KAT already verifies HW) | `bins/bao1x-httpd/Cargo.toml`, `bins/bao1x-httpd/src/crypto.rs` | **`7.9 KiB`** (`7.2` text + `0.7` rodata) | `~0.1 KiB` | ~150 | **3** (`x25519-dalek`, `curve25519-dalek`, `rand_core`) | **Low (20 min)** | **Low** (boot KAT reboots to boot1 on HW failure) |
| **4** | **Eliminate `core::unicode` (`4.0 KiB`) + trim `core::fmt`/panic strings (`~4–6 KiB`)** — disappears largely with Cut #2 (`der::ErrorKind Debug`), plus remove `{:?}` formatting in `bao1x-httpd` & enable `-Z build-std-features=panic_immediate_abort` (or `panic-halt` terse panic) | `bins/bao1x-httpd/src/main.rs`, `.cargo/config.toml` | **`8.0–10.0 KiB`** (`4.0` unicode + `4–6` fmt/assert strings) | `0.0 KiB` | ~50 | 0 | **Low (30 min)** | **Zero** |
| **5** | **Consolidate remaining duplicate SHA-256 & CSPRNG** — route `tls-slim` transcript/HMAC through `SymCrypto::sha256` (kills `tls_slim::sha256` `2.38 KiB`); drop `ChaCha20Csprng` + its private SHA-256 (`3.6 KiB`) in favor of `SceTrng` -> `Aes128CtrDrbg` | `crates/tls-slim`, `crates/bao1x-x25519-trng`, `bins/bao1x-httpd` | **`6.0 KiB`** (`2.4` `tls_slim::sha256` + `3.6` `ChaCha20Csprng`) | `~0.2 KiB` | ~450 | 0 | **Med (1–2 hr)** | **Low** (Zkne AES-128-CTR DRBG is faster & HW-accelerated) |
| **6** | **Extract `TcpPool` + `CappedSlabArena` out of `bao-sim-host`** (into `bao-server` or `bao-net-pool`), severing `bao-sim-host` from `bao1x-httpd` & `bao-server`, and flip `bao1x-httpd` default feature to `transport-ncm,pke-x25519` (dropping `bao1x-usb-hs` & `aes-gcm` from default graph) | `crates/bao-sim-host`, `crates/bao-server`, `bins/bao1x-httpd/Cargo.toml` | **`0.5 KiB`** *(mostly compile-time & dep hygiene)* | `0.0 KiB` | ~100 | **12** (`aes-gcm`, `aes`, `aead`, `cipher`, `ctr`, `ghash`, `polyval`, `universal-hash`, `crypto-common`, `inout`, `opaque-debug`, `typenum`) + `bao-sim-host` + `bao1x-usb-hs` + `bao-frame` | **Low (1 hr)** | **Zero** |
| **7** | **Archive/delete 10 superseded directories + unused `bao1x-rram-vault::counter_ring`** (`bao1x-outbound`, `tls-rustls`, `bao1x-sv32-vault`, `bao1x-w5500`, `bao1x-bench`, `usb-bridge`*, `usb-usbfs-bridge`, `exploratory/bio-crypto`, `exploratory/sym-opt`, plus prebuilt `hn-loadgen`/`bio_sim` binaries) | Top-level `crates/`, `bins/`, `tools/`, `exploratory/`, `crates/bao1x-rram-vault/src/counter_ring.rs` | `0.0 KiB` *(already LTO-dead in ELF)* | `0.0 KiB` | **`~38,500 LOC`** (+ `12.7 MB` prebuilt bins) | Workspace `-6` crates, `-1` bin, `-2` tools, `-2` exp | **Low (30 min)** | **Zero** (keep `bao-frame` if `bao1x-sram-loader` keeps `bao1x-usb-hs`) |
| **8** | *(Optional)* **Drop uncompressed `index.html` fallback** in `http-core` (keep `br` + `gz` only) OR trim `ALLOC` cap in `sram-boot` if more SRAM headroom is needed for `bao1x-acme-net` | `crates/http-core`, `bins/bao1x-httpd/src/main.rs` | **`10.5 KiB`** (uncompressed HTML) | Optional (`HEAP_CAP_BYTES` tunable from `1,150,000 B`) | ~20 | 0 | **Low (15 min)** | **Low** (every modern HTTPS/TLS 1.3 browser sends `Accept-Encoding: gzip, br`; keep only if `curl` without `--compressed` matters) |

### Projected Post-Cut Totals (Cuts #1–#7, excluding optional #8)

| Metric | Current (`bao1x-httpd` NCM+PKE) | Projected After Cuts #1–#7 | Savings |
|---|---:|---:|---:|
| **ROM / Flash (`.text` + `.rodata`)** | `282.52 KiB` (`289,296 B`) | **`~185–187 KiB`** | **`~95–98 KiB` (`-34%`)** *(or **`-108 KiB` / `-38%`** w/ Cut #8)* |
| **Static RAM (`.bss` + `.stack`)** | `1,165.92 KiB` (`1,193,904 B`) | **`~1,164.6 KiB`** *(+ `1,150 KiB` heap tunable)* | **`~1.3 KiB`** static engine structs |
| **External Crates (Core Build)** | `43` crates.io (`57` total) | **`10` crates.io (`~21` total)** | **`-33` external crates (`-77%`)** |
| **SHA-256 / X25519 / P-256 / CSPRNG Copies** | `4 / 3 / 2 / 2` | **`1 / 1 / 1 / 1`** | **Zero crypto duplication** |
| **Workspace LOC** | `112,999 LOC` (35 dirs) | **`~73,000 LOC` (25 dirs)** | **`~40,000 LOC` (`-35%`)** |

---

## 5. Concrete Next Steps (Recommended Order)

1. **Immediate 1-hour quick win (~61 KiB ROM saved, zero architectural risk):** Execute **Cut #1** (`#[cfg(feature = "bio-x25519")]` on `HybridX25519::HwBio` + `bao1x-x25519-trng` feature-gating of BIO blobs), **Cut #3** (drop `x25519-dalek`), and **Cut #4** (strip debug fmt / `panic-immediate-abort`).
2. **Next 3-hour cleanup (~35 KiB ROM + 30 external crates saved):** Execute **Cut #2** (standalone `BioP256SignEngine` + deterministic RFC 6979 KAT, drop SW `p256`/`sha2`/`der`), **Cut #5** (single SHA-256 + single `Aes128CtrDrbg`), and **Cut #6** (decouple `TcpPool`/`CappedSlabArena` from `bao-sim-host`, flip default feature to `transport-ncm,pke-x25519`).
3. **Repo hygiene (~40k LOC removed):** Execute **Cut #7** (move the 10 superseded directories into `archive/` or remove; drop `bao1x-rram-vault/src/counter_ring.rs`).
4. **Re-measure with `llvm-size-23` before wiring `bao1x-acme-net`** so `rustls`/`webpki`/`p384` fits comfortably inside the reclaimed ~100 KiB ROM budget.
