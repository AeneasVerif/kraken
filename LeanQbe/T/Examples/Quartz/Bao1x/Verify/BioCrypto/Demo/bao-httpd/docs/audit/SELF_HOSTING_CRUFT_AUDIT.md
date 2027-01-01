# Bao-httpd Wave-2 Cruft, Clean-Repo Packaging & Self-Hosting Feasibility Audit (CRUFT-2)

**Audit Date:** 2026-12-26
**Scope:** Read-only static, ELF, dependency, and archive audit of `/usr/local/google/home/andreser/.gemini/jetski/scratch/bao-httpd/` (post-`W3-1B` slim-down, post-`W4-2` `bao1x-acme-net`, post-`status-page` wire-in, and `crates/src-browser` review)
**Target:** Self-hosting the complete, reproducibly buildable `bao-httpd` source codebase directly from Baochip-1x (`bao.andres.systems`) XIP RRAM with **zero extra SRAM**.

---

## Executive Summary

1. **Self-Hosting Is 100% Feasible With >1.0–2.2 MiB RRAM Headroom — Zero Extra SRAM:**
   - Safe firmware + XIP RRAM window (`0x6006_0300..0x603B_0000` in ``bao1x.x``): **`3,472,640 B` (`3,391.25 KiB` = `3.31 MiB`)** (strictly protecting the `168 KiB` Vault at `0x603B_0000..0x603D_A000`, of which only `16 KiB` ACME A/B + `4 KiB` Key-Vault = `20 KiB` is actively used; raw safe RRAM minus `20 KiB` is `3,539.25 KiB` = `3.46 MiB`).
   - Current **live measured combined RV32IMAC ELF** (`bao1x-httpd + bao1x-acme-net + status-page + bao1x-telemetry`, RRAM XIP): **`673,932 B` (`658.14 KiB`)** flash ROM, **`1,890,384 B` (`1,846.08 KiB`)** static SRAM (`201.92 KiB` free SRAM in 2 MiB). After Wave-2 cuts (`~50–58 KiB`), core firmware drops to **`~600–608 KiB`**.
   - **Exact measured clean reproducible source tree (`142` files, `1,991,329 B` / `1,944.66 KiB` raw)** needed to build `bao1x-httpd` + `bao1x-sram-loader` + `bao_flash.py` from scratch:
     - **`/src.tar.gz` (gzip -9, deterministic USTAR):** **`480,862 B` (`469.59 KiB`)** (`24.1%` of raw)
     - **`/src.tar.br` (Brotli -11):** **`351,959 B` (`343.71 KiB`)** (`17.7%` of raw)
     - **Dumb-HTTP `/repo.git/` (`git gc --aggressive`, 5 wire files):** **`528,218 B` (`515.84 KiB`)**
   - **Recommended Sweet-Spot Self-Hosting Budget (`~605 KiB` firmware + `470 KiB` `/src.tar.gz` + `516 KiB` `/repo.git/` + `4 KiB` `/src/` index):** **`~1,595 KiB` (`1.56 MiB`)**, leaving **`1,796 KiB` (`1.75 MiB`) free RRAM**! Even adding gzip-only browseable HTML for all 142 source files (`~780 KiB`) totals **`~2.32 MiB`** (`~1.00 MiB` free RRAM).
2. **Two Critical Blockers Caught Before Shipping Self-Hosting:**
   - **P0 Zero-SRAM OOM Trap in ``crates/bao-server/src/lib.rs:2076-2085``:** `begin_borrowed_prebaked_response` copies any unsent tail exceeding the `4 KiB` TCP TX ring into a heap `Vec<u8>` (`TxStream::Dynamic`). Serving a `470 KiB` `/src.tar.gz` via borrowed `ResponseBody::Prebaked(&'a [u8])` allocates **`466 KiB` of heap per client** -> **4 concurrent downloads trigger `CappedSlabArena` OOM!** Fix: route static XIP assets through `ResponseBody::Static(&'static [u8])` -> `begin_prebaked_response` -> `TxStream::Prebaked` (**0 B heap**).
   - **P0 Reproducibility Gap & `.rodata` Bloat in ``crates/src-browser/build.rs``:** The current `src-browser` `/src.tar.gz` (`389.8 KiB`) **cannot compile from scratch** because it omits 8 build-required inputs (`p256_4core_c{0..3}.bin`, `isrg_root_x2.der`, `http-core/site/*` or feature-gate off, `src-browser` itself, `bao1x-usb-hs`, `bao-frame`, `bao-sim-host` until extracted, `bao_flash.py`, and unified `Cargo.lock`). Meanwhile, `src-browser` embeds **both** Brotli (`606.1 KiB`) and Gzip (`717.9 KiB`) for all 166 HTML routes (**`1,737.05 KiB` total `.rodata`**); switching `/src/*` HTML to Gzip-only immediately saves **`606.1 KiB` of RRAM**.
3. **Wave-2 Cruft Still Linked Into the Combined `658.14 KiB` ELF (`~50–58 KiB` Removable):**
   - `http-core` still embeds **`18.65 KiB` `.rodata` + `~3–5 KiB` `.text` (`~22–24 KiB`)** of obsolete static `site/index.html` (raw+gz+br) even though `status-page` now serves plain-HTML `/` and `/status`.
   - `bao1x-acme-net` already dropped `aes-gcm` (good!), but still duplicates **`curve25519-dalek`/`x25519-dalek` (`~6.0 KiB`)**, **`sha2::sha256` + `hmac` (`~4.5 KiB`)**, and monomorphizes a `27.1 KiB` `drive_server` + second `smoltcp` copy.
   - `tls_slim::sha256` (`~2.4 KiB`) leaves **3 SHA-256 implementations** in the ELF (`bao1x_zkne_sym::sha256`, `sha2::sha256`, `tls_slim::sha256`).
   - `bao1x-p256-bio` + `bao1x-rram-vault` still pull `p256`/`sha2`/`SigningKey::from_bytes` (`~20.8 KiB` in non-ACME builds; `~3.5 KiB` SW signing + `~2.5 KiB` duplicate `BioP256SignEngine::<1>` vs `::<16>` monomorphization in ACME builds).
   - `bao-sim-host` still pulls **12 dead `aes-gcm` crates** into `bins/bao1x-httpd/Cargo.lock` (`94` crates.io packages total, also polluted by `rustls-webpki`'s optional `ring` + `windows-*` entries).

---

## 1. Exact Self-Hosted Production Tree Definition

The full workspace currently contains **458 non-`target` files totaling `33,614,471 B` (`32.06 MiB`)**, of which **`27,977,371 B` (`26.68 MiB`, 83.2%)** are prebuilt x86_64/Verilator binaries (`hn-loadgen`, `bao-mock-ca`, `bao-usb-bridge`, `bio_sim`) and **`~4.0 MiB`** are superseded experiments, dev harnesses, duplicate lockfiles, and internal docs.

### 1.1 Exact Minimal Self-Hosted File Manifest (`minimal_clean_w2`)

The minimal tree required to reproducibly build **`bao1x-httpd`** (production HTTPS + Let's Encrypt ACME + plain-HTML `/` & `/status` + self-hosted `/src`) + **`bao1x-sram-loader`** (Stage-1.5 SRAM loader + `sram_upload.py`) + **`bao_flash.py`** (UF2 flasher) from scratch:

| Component | Path | Files | Raw Bytes | Role in Reproducible Production Build |
|---|---|---:|---:|---|
| Core Traits | `crates/bao-traits/{Cargo.toml,src/lib.rs}` | 2 | 7,881 | Pinned `no_std` HAL & protocol trait boundary |
| Boot Runtime | `crates/bao1x-boot-rt/{Cargo.toml,build.rs,link/bao1x.x,link/bao1x_sram.x,src/*.rs,tools/mkuf2.py}` | 15 | 115,855 | RV32IMAC startup, WDT Instruction-#1, linker scripts, UF2 packer |
| USB-HS NCM | `crates/bao1x-usb-ncm/{Cargo.toml,src/*.rs}` | 9 | 260,136 | Locked USB-HS CDC-NCM (`bao0`) `NetDevice` |
| USB-HS CDC-ACM | `crates/bao1x-usb-hs/{Cargo.toml,src/*.rs}` | 10 | 160,657 | Needed by `bao1x-sram-loader` (Stage-1.5 SRAM upload) |
| Frame Codec* | `tools/usb-bridge/bao-frame/{Cargo.toml,src/lib.rs}` | 2 | 22,827 | *Transitive dep of `bao1x-usb-hs`; **0 refs** in `bao1x-sram-loader` — drop once feature-gated!* |
| TLS 1.3 Server | `crates/tls-slim/{Cargo.toml,src/*.rs}` | 5 | 80,552 | Locked zero-alloc async inbound TLS 1.3 server |
| HTTP/1.1 Core | `crates/http-core/{Cargo.toml,build.rs,src/*.rs}` | 8 | 67,065 | HTTP/1.1 parser & framing (`site/` dropped when `status-page` serves `/`) |
| Server Engine | `crates/bao-server/{Cargo.toml,src/*.rs}` | 7 | 144,270 | `BaoWebServer` (+ extracted `TcpPool` & `CappedSlabArena` from `bao-sim-host`) |
| ACME v2 Core | `crates/acme-min/{Cargo.toml,src/*.rs}` | 12 | 119,333 | RFC 8555 ACME v2 state machine, JWS, DER CSR, dual-slot A/B format |
| Outbound ACME | `crates/bao1x-acme-net/{Cargo.toml,certs/isrg_root_x2.der,src/*.rs}` | 8 | 161,112 | Outbound ACME TLS 1.3 (`rustls`+`webpki`), DNS, SNTP, `OnDemandSniGuard`, ISRG Root X2 |
| Symmetric Crypto | `crates/bao1x-zkne-sym/{Cargo.toml,src/*.rs}` | 6 | 94,964 | VexRiscv `Zkne` AES-128-GCM, CT `bmul32` GHASH, canonical SHA-256, `Aes128CtrDrbg` |
| BIO Loader | `crates/bao1x-bio-loader/{Cargo.toml,src/*.rs}` | 7 | 136,162 | BIO-BDMA controller & IFRAM0 DMA mailbox |
| BIO P-256 Signer | `crates/bao1x-p256-bio/{Cargo.toml,src/*.rs,blobs/p256_4core_c{0..3}.bin}` | 10 | 129,276 | Locked 4-core BIO ECDSA P-256 signer + **only** 4 audited 4-core blobs (`14,564 B`) |
| RRAM Vault | `crates/bao1x-rram-vault/{Cargo.toml,src/{lib,rram,nv_store,keyvault,signer}.rs}` | 6 | 71,495 | Anti-brick RRAM driver, 16 KiB ACME A/B, 4 KiB `"BKV1"` Key-Vault (`counter_ring.rs` cut) |
| HW Telemetry | `crates/bao1x-telemetry/{Cargo.toml,src/*.rs}` | 7 | 82,930 | Zero-alloc CGU, IPC, WDT, PMU, ADC die-temp telemetry |
| Plain-HTML UI | `crates/status-page/{Cargo.toml,src/*.rs}` | 8 | 60,220 | Zero-alloc plain-HTML `/`, `/status`, `/status.json`, `/status.txt` + 1 Hz cache |
| Self-Host Server | `crates/src-browser/{Cargo.toml,build.rs,src/lib.rs}` | 3 | 67,598 | XIP RRAM source-hosting packer & zero-copy route responder |
| HTTPD Binary | `bins/bao1x-httpd/{Cargo.toml,build.rs,src/*.rs}` | 9 | 103,019 | Production bare-metal HTTPS + ACME firmware binary |
| SRAM Loader | `bins/bao1x-sram-loader/{Cargo.toml,build.rs,link/bao1x_sram_loader.x,src/*.rs,sram_upload.py}` | 7 | 58,303 | Stage-1.5 zero-RRAM-wear SRAM loader + host uploader |
| UF2 Flasher | `tools/ravenna-deploy/bao_flash.py` | 1 | 47,674 | Unprivileged UF2 static safety gate & flasher (`boot1` MSC + CDC REPL) |
| Unified Lockfile | `Cargo.lock` *(single workspace root lockfile)* | 1 | ~22,742 | Reproducible `--locked` build pin *(drops to ~14 KiB after `bao-sim-host`/`ring` cleanup)* |
| **TOTAL (`minimal_clean_w2`)** | **19 crates/bins + 1 flasher + 1 `Cargo.lock`** | **142** | **1,991,329 B** | **`1,944.66 KiB` (`1.90 MiB`) raw** *(140 files / `1,968.5 KiB` once `bao-frame` is feature-gated)* |

*(Note: Today's `minimal_asis` before extracting `TcpPool`/`CappedSlabArena` from `bao-sim-host` and dropping `http-core/site/` + `counter_ring.rs` is **154 files / `2,134,217 B` (`2,084.20 KiB`) raw**.)*

### 1.2 Mandatory Exclusions / Deletions Before Self-Hosting

Every item below MUST be **excluded** from the self-hosted archive (and deleted or moved to `archive/`):

| Category | Exact Paths / Items | Raw Bytes Excluded | Why Exclude / Delete |
|---|---|---:|---|
| **Prebuilt Binaries (CRITICAL)** | `tools/ravenna-deploy/net_setup/bin/{bao-mock-ca,hn-loadgen}` (`14.56 MB`), `tools/ravenna-deploy/bin/bao-usb-bridge` (`692 KB`), `tools/hn-loadgen/hn-loadgen` (`10.33 MB`), `exploratory/bio-crypto/bio_sim` (`2.39 MB`) | **`27,977,371 B`** (`26.68 MiB`) | Host/Verilator ELF binaries — non-source, platform-specific, 8× larger than entire RRAM! |
| **Superseded Crates (5)** | `crates/bao1x-outbound` (`235 KB`), `crates/tls-rustls` (`152 KB`), `crates/bao1x-sv32-vault` (`176 KB`), `crates/bao1x-w5500` (`93 KB`), `crates/bao1x-x25519-trng` (`169 KB`, incl. `31.2 KB` dead BIO X25519/Ed25519 blobs — superseded by SCE PKE in `bao1x-httpd`) | **`824,995 B`** (`805.66 KiB`) | 100% superseded by locked production stack |
| **Dev/Bench Bins (4)** | `bins/bao1x-bench` (`198 KB`), `bins/bao1x-bench-sram` (`49 KB`), `bins/bao1x-ncm-probe` (`76 KB`), `bins/bao-virtual` (`165 KB`) | **`487,708 B`** (`476.28 KiB`) | Bring-up diagnostics / host simulator; not needed to build/flash production firmware |
| **Dev/Legacy Tools (5)** | `tools/usb-bridge/bao-usb-bridge` (`47 KB`), `tools/usb-usbfs-bridge` (`140 KB`), `tools/e2e-silicon-suite` (`145 KB`), `tools/silicon-runner` (`118 KB`), `tools/hn-loadgen/*.go` (`100 KB`), `tools/ravenna-deploy/{bridge_tap.sh,preflight.sh,net_setup/mock_ca/*}` (`84 KB`) | **`634,000+ B`** (`~619 KiB`) | Legacy CDC-ACM host bridges, loadgen, and `ravenna`-specific test harnesses (also risk leaking hostnames like `ravenna.andres.systems`!) |
| **Exploratory Prototypes (2)** | `exploratory/bio-crypto` (`148 KB` src/blobs), `exploratory/sym-opt` (`218 KB`) | **`366,427 B`** (`357.84 KiB`) | Early Verilator / micro-opt spikes |
| **Internal Docs & Perf Logs** | `docs/{audit,bsp_recon,errata,perf,security_reviews,pro_crypto_audits,telemetry,transport}` | **`~640,000+ B`** (`~625+ KiB`) | Internal reviews, JSON sim dumps (`sim_results.json`), host paths |
| **Unused BIO Blobs & Dead Files Inside Core Crates** | `crates/bao1x-p256-bio/blobs/p256_{1core,3core}_*.bin` (`18,216 B`), `crates/bao1x-rram-vault/src/counter_ring.rs` (`13,878 B`), `crates/http-core/site/*` (`9,311 B`), `crates/bao-sim-host` (`160,155 B`, once extracted), `**/Cargo.lock` duplicates (`~115 KB` across 20 files), `**/__pycache__/*.pyc` (`~56 KB`), `**/examples/` (`~30 KB`) | **`~402,000 B`** (`~393 KiB`) | Unused 1/3-core blobs, SRAM-only counter ring, replaced `index.html`, duplicate lockfiles, Python bytecode |
| **Unused Cargo Features to Strip/Prune** | `bao1x-httpd`: `transport-cdc-framed`, `pipelined-4k`, `bio-x25519`, `dev-udp-reboot`; `bao1x-p256-bio`: `embed-1core`, `embed-3core`; `bao1x-usb-hs`: feature-gate `bao-frame` behind `net-device` (OFF for `bao1x-sram-loader`) | *(build hygiene)* | Removes `bao1x-x25519-trng`, `bao-frame`, and `dev-udp-reboot` attack surface from production |
| **Host/Secret Scrub Gate (Mandatory)** | Block `.pem`/`.key`/`.p12`/`.pfx`/`.crt`/`.env` (explicitly allow ONLY public root `crates/bao1x-acme-net/certs/isrg_root_x2.der` by SHA-256!) and reject `/usr/local/google/`, `/home/andreser`, `ravenna.andres.systems`, `PRIVATE KEY` | — | Prevents accidental secret or internal-hostname leakage into public RRAM image |

### 1.3 Exact Measured Archive & Dumb-HTTP `repo.git` Sizes vs. RRAM Budget

All figures below were **directly measured** via deterministic POSIX USTAR `tar` (`mtime=0, uid=0`), `gzip -9`, `brotli -11` (`lgwin=22`), and `git gc --aggressive --prune=now` + `git update-server-info`:

| Packaging Tier | Files | Raw Size | USTAR `.tar` | `tar.gz` (lvl 9) | `tar.br` (q=11) | Dumb-HTTP `repo.git` (5 wire files)* |
|---|---:|---:|---:|---:|---:|---:|
| **`minimal_asis`** *(reproducible today, incl. `bao-sim-host` & `site/`)* | 154 | `2,134,217 B` (`2,084.2 KiB`) | `2,252,800 B` | **`518,269 B` (`506.12 KiB`)** | **`378,468 B` (`369.60 KiB`)** | **`570,341 B` (`556.97 KiB`)** |
| **`minimal_clean_w2`** *(recommended prod build tree)* | **142** | **`1,991,329 B` (`1,944.7 KiB`)** | `2,109,440 B` | **`480,862 B` (`469.59 KiB`)** | **`351,959 B` (`343.71 KiB`)** | **`528,218 B` (`515.84 KiB`)** |
| **`minimal_clean_w2_no_sramloader`** *(RRAM `bao1x-httpd` + `bao_flash.py` only)* | 123 | `1,749,542 B` (`1,708.5 KiB`) | `1,843,200 B` | **`422,052 B` (`412.16 KiB`)** | **`322,427 B` (`314.87 KiB`)** | **`478,410 B` (`467.20 KiB`)** |
| **`clean_w2_with_tests`** *(`minimal_clean_w2` + all `tests/` + host `net_setup/`)* | 160 | `2,424,196 B` (`2,367.4 KiB`) | `2,549,760 B` | **`583,196 B` (`569.53 KiB`)** | **`424,096 B` (`414.16 KiB`)** | **`640,227 B` (`625.22 KiB`)** |

*\*Exact Dumb-HTTP `repo.git` 5-file wire breakdown for `minimal_clean_w2`: `HEAD` (`25 B`) + `info/refs` (`57 B`) + `objects/info/packs` (`54 B`) + `objects/pack/pack-*.idx` (`6,448 B`) + `objects/pack/pack-*.pack` (`521,634 B`) = **`528,218 B` (`515.84 KiB`)**. Note: `git gc` also emits `.bitmap` (`982 B`) and `.rev` (`820 B`), which are Smart-HTTP server-only artifacts and MUST NOT be embedded for Dumb-HTTP!*

### 1.4 Critical Audit of Existing ``crates/src-browser/build.rs``

Measured directly from its compiled RV32IMAC artifact (`libsrc_browser.rlib`):
- **Current `.rodata` = `1,778,741 B` (`1,737.05 KiB` = `1.70 MiB`)**, `.text = 3,806 B` (`3.72 KiB`), `.bss = 0 B`:
  - `/src.tar.gz`: `399,145 B` (`389.79 KiB`, `125` files)
  - `/src/*` HTML (Brotli-11, 166 routes): `620,648 B` (`606.10 KiB`)
  - `/src/*` HTML (Gzip-9, 166 routes): `735,139 B` (`717.91 KiB`)
- **8 Reproducibility Bugs Found (Current `/src.tar.gz` Fails `cargo build`!):**
  1. Omits `crates/bao1x-p256-bio/blobs/p256_4core_c{0..3}.bin` (`14,564 B`) — `.bin` missing from `ALLOWED_EXTS` (`include_bytes!` fails!).
  2. Omits `crates/bao1x-acme-net/certs/isrg_root_x2.der` (`543 B`) — blocked by `FORBIDDEN_EXTS` `.der` (`include_bytes!` fails!).
  3. Omits `crates/http-core/site/*` (`9,311 B`) — `http-core/build.rs` reads `site/` unless feature-gated OFF.
  4. Omits `crates/src-browser/` itself (self-hosted build cannot compile itself!).
  5. Omits `crates/bao1x-usb-hs/` & `tools/usb-bridge/bao-frame/` (`bins/bao1x-sram-loader` fails to compile!).
  6. Omits `crates/bao-sim-host/` (still required by `bao-server` & `bao1x-httpd` until extracted!).
  7. Omits `tools/ravenna-deploy/bao_flash.py` (needed to flash the built UF2!).
  8. Omits unified `Cargo.lock` (needed for reproducible `--locked` builds!).
- **Dual-Encoding Waste:** Embedding BOTH `br` AND `gz` for 166 `/src/*` HTML routes wastes **`606.1 KiB`** (if keeping Gzip-only) or **`717.9 KiB`** (if keeping Brotli-only). For `/src/*` source-browsing pages, **Gzip-9 only** is universally supported by every browser and `curl --compressed` while reclaiming **`606.1 KiB` of RRAM**!

---

## 2. Remaining Dependency & Binary Cruft (Wave-2 Delta vs. W4-1B)

### 2.1 Measured RV32IMAC ELF Progression (Three Real Milestones)

| Build Milestone (`bins/bao1x-httpd`, `opt-level="z"`, `lto=true`) | `.text` | `.rodata` | `.data` | **Total ROM (Flash)** | `.bss` | `.stack` | **Total Static SRAM** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **1. W4-1B Baseline** *(pre-`W3-1B`, `sram-boot`)* | `187,436 B` | `101,860 B` | `0 B` | **`289,296 B` (`282.52 KiB`)** | `1,157,040 B` | `36,864 B` | `1,193,904 B` (`1,165.92 KiB`) |
| **2. Post-W3-1B Slim-Down** *(RRAM-XIP, before ACME/status)* | `159,820 B` | `68,544 B` | `0 B` | **`228,364 B` (`223.01 KiB`)** *(`-59.5 KiB` net / `-67.5 KiB` gross)* | `1,810,896 B` | `36,864 B` | `1,847,760 B` (`1,804.45 KiB`) |
| **3. Current Combined Build** *(RRAM-XIP + `bao1x-acme-net` + `status-page` + `bao1x-telemetry`)* | **`561,040 B`** | **`112,876 B`** | **`16 B`** | **`673,932 B` (`658.14 KiB`)** | **`1,820,736 B`** | **`69,632 B`** | **`1,890,384 B` (`1,846.08 KiB`)** |

*Note on Stage 2 -> Stage 3 (`+435.13 KiB` ROM, `+41.63 KiB` SRAM):*
- `bao1x-acme-net` adds outbound `rustls` (`88.96 KiB`), `p384` (`66.62 KiB`) + `sha2::sha512` (`14.61 KiB`), `bao1x_acme_net` (`71.35 KiB`), `webpki`+`pki_types` (`26.78 KiB`), `smoltcp` UDP/DNS delta (`+9.4 KiB`), `core`/`alloc` delta (`+46.8 KiB`), and `acme_min` full client (`+7.2 KiB`). **`aes-gcm` was ALREADY eliminated from `bao1x-acme-net`** (0 B in ELF!).
- `status-page` + `bao1x-telemetry` add only **`~8.5 KiB` ROM** after LTO (`3.10 KiB` `status_page` + `~5.4 KiB` templates/telemetry) and **`7,984 B` (`7.80 KiB`) `.bss`** (`STATUS_CACHE_STORAGE`), while `.stack` increased from `36 KiB` to `68 KiB` (`64 KiB` main + `4 KiB` trap per `DEP-01` for `rustls-webpki` P-384 verify).
- `bao1x-sram-loader` (separate Stage-1.5 binary) measures **`20,780 B` (`20.29 KiB`) ROM**, **`4,456 B` `.bss`**, **`0` crates.io deps**.

### 2.2 Wave-2 Remaining Cruft Audit (Measured Inside the `658.14 KiB` Combined ELF)

| # | Cruft Source | Exact Measured ELF Cost | Root Cause & Verification | Action & Savings |
|---:|---|---:|---|---|
| **1** | **`http-core` obsolete static `site/` HTML** | **`~22–24 KiB`** (`18.65 KiB` `.rodata`: `9,387 B` raw + `3,948 B` gz + `3,445 B` br `index.html` + `1,872 B` `favicon`/`robots`; plus `~3–5 KiB` `.text`) | `status-page` now serves plain-HTML `/` (`<1.75 KiB`) and `/status`, yet `http-core/build.rs` unconditionally bakes & embeds all 3 encodings of old `site/index.html`! | Feature-gate `embed-default-site` OFF in `http-core` -> **`-22 to -24 KiB` ROM** |
| **2** | **`bao1x-acme-net` duplicate `x25519-dalek` / `curve25519-dalek`** | **`~6.0 KiB`** (`4,684 B` `curve25519_dalek` + glue/tables) | `bao1x-acme-net/src/tls_provider.rs:416` uses SW `x25519-dalek` instead of a `register_x25519_fn` hook into `bao1x-httpd`'s existing SCE PKE X25519 hardware engine. | Add `register_x25519` hook + feature-gate SW fallback -> **`-6.0 KiB` ROM**, `-3` ext. crates |
| **3** | **3× SHA-256 copies + duplicate `hmac`** | **`~7.6 KiB`** (`sha2::sha256` `~4.5 KiB` + `hmac` `0.7 KiB` + `tls_slim::sha256` `~2.4 KiB`) | `bao1x_zkne_sym::sha256` (`3.8 KiB`), `sha2::sha256`, and `tls_slim::sha256` are ALL linked! *(Note: `sha2::sha512::compress512` `14.61 KiB` stays needed for Let's Encrypt P-384/SHA-384 WebPKI verify.)* | Route `bao1x-acme-net`, `bao1x-p256-bio`, `bao1x-rram-vault`, and `tls-slim` SHA-256/HMAC through `bao1x-zkne-sym` -> **`-7.0 to -7.6 KiB` ROM** |
| **4** | **`bao1x-p256-bio` + `bao1x-rram-vault` pulling `p256` + `BioP256SignEngine` double-monomorphization** | **`~6.0 KiB`** in ACME build *(`~23 KiB` in non-ACME build!)* | `BioP256SignEngine::new` & `KeyVaultMMode::provision` call `p256::ecdsa::SigningKey::from_bytes` to derive pubkey; `ACME_ACCT_SIGNER_STORAGE` (`316 B` `.bss`) uses SW P-256 sign; `run_bio_p256_rfc6979_kat` instantiates `BioP256SignEngine::<1>` alongside runtime `::<16>`, duplicating `tick()` (`1,604 B` + `1,644 B`)! *(Note: `p256` **verify** `~10.8 KiB` + `p384` **verify** `66.6 KiB` stay needed in `bao1x-acme-net` for Let's Encrypt/mock-CA WebPKI chain verification.)* | Unify KAT on `MAX_JOBS=16` (`-2.5 KiB`); derive pubkey & sign ACME JWS via BIO P-256 -> **`-6.0 KiB` ROM** in ACME build (**`-23 KiB`** in non-ACME build!) |
| **5** | **`bao1x_acme_net::drive_server` mega-inline & 2× `smoltcp` monomorphization** | **`~10–14 KiB`** (`drive_server` alone is **`27,752 B`**; `smoltcp` jumped `19.4 -> 28.8 KiB`) | `AcmeNetRunner::drive_server` is generic over `DemuxNetPort<CorigineNcm>` and inlines DNS/SNTP/HTTP/TLS client paths; `smoltcp::Interface::poll` is instantiated twice (`DirectDemuxDevice<DemuxNetPort<...>>` + `DemuxNetPort<...>`). | Add `#[inline(never)]` on cold DNS/SNTP/HTTP helpers + erase `NetDevice` with `&mut dyn NetDevice` in ACME -> **`-10 to -14 KiB` ROM** |
| **6** | **`bao-sim-host` & `rustls-webpki` `Cargo.lock` pollution** | **`0 B` linked** *(35+ dead crates in `Cargo.lock`!)* | `bins/bao1x-httpd/Cargo.lock` has **`113` total (`94` crates.io)** packages because: (a) `bao-sim-host` unconditionally depends on `aes-gcm` (+12 crates) + `x25519-dalek` + `p256` + `sha2` even though `bao1x-httpd` only uses `TcpPool` + `CappedSlabArena` (`4.25 KiB`); (b) `rustls-webpki` declares optional `ring` (+ `cc`, `getrandom`, `libc`, 9× `windows-*` = 14 crates in `Cargo.lock`, unused on RV32); (c) `http-core` & `src-browser` build-deps add `brotli`/`flate2` (host-only). | Extract `TcpPool` + `CappedSlabArena` into `bao-server`, severing `bao-sim-host` from `bao1x-httpd` & `bao-server` (**`-15` crates** from build graph, shrinks `Cargo.lock` by `~6–8 KiB`!) |
| **TOTAL WAVE-2 ROM SAVINGS** | — | **`~51–59 KiB`** | Combined `bao1x-httpd + bao1x-acme-net + status-page + bao1x-telemetry` drops **`658.14 KiB -> ~600–607 KiB`** | — |

### 2.3 Final Combined RRAM & SRAM Budget Across All 4 Self-Hosting Options

**Hardware RRAM Ceiling (`bao1x.x`):** `0x6006_0300..0x603B_0000` = **`3,472,640 B` (`3,391.25 KiB` = `3.31 MiB`)**
*(Protected persistent Vault `0x603B_0000..0x603D_A000` = `168 KiB`: `16 KiB` ACME A/B + `4 KiB` Key-Vault + `148 KiB` unused counter-ring/reserved. Theoretical ceiling if unused `148 KiB` were ever reclaimed = `3,539.25 KiB` = `3.46 MiB`.)*

| Self-Hosting Configuration (`minimal_clean_w2`, 142 reproducible files) | Core Firmware (Post-W2) | Self-Hosted `.rodata` | **Total RRAM Used** | **Free RRAM (vs `3,391 KiB`)** | **Total Static SRAM (vs `2,048 KiB`)** |
|---|---:|---:|---:|---:|---:|
| **Option A — Tarball + Index Only** (`/src.tar.gz` + plain-HTML `/src/` manifest) | `~605 KiB` | `474 KiB` (`470` tgz + `4` index) | **`1,079 KiB` (`1.05 MiB`)** | **`2,312 KiB` (`2.26 MiB`)** | **`1,846.1 KiB`** *(+0 B; `201.9 KiB` free)* |
| **Option B ★ Recommended — Tarball + Dumb-HTTP `git clone` + Index** (`/src.tar.gz` + `/repo.git/` + `/src/`) | `~605 KiB` | `990 KiB` (`470` tgz + `516` git + `4` idx) | **`1,595 KiB` (`1.56 MiB`)** | **`1,796 KiB` (`1.75 MiB`)** | **`1,846.1 KiB`** *(+0 B; `201.9 KiB` free)* |
| **Option C — Tarball + Browseable `src-browser` (Gzip-Only HTML)** (`/src.tar.gz` + `/src/*` gzip HTML) | `~605 KiB` | `~1,255 KiB` (`470` tgz + `~785` gz HTML) | **`1,860 KiB` (`1.82 MiB`)** | **`1,531 KiB` (`1.50 MiB`)** | **`1,846.1 KiB`** *(+0 B; `201.9 KiB` free)* |
| **Option D — Full Kitchen Sink** (`/src.tar.gz` + `/repo.git/` + Gzip-Only `/src/*` HTML) | `~605 KiB` | `~1,771 KiB` (`470` + `516` + `~785`) | **`2,376 KiB` (`2.32 MiB`)** | **`1,015 KiB` (`0.99 MiB`)** | **`1,846.1 KiB`** *(+0 B; `201.9 KiB` free)* |
| *Status Quo (Unoptimized `src-browser` dual br+gz, before W2 cuts)* | *`658 KiB`* | *`1,737 KiB`* | *`2,395 KiB` (`2.34 MiB`)* | *`996 KiB` (`0.97 MiB`)* | *`1,846.1 KiB`* |

*(Note: Adding full unit/integration tests (`clean_w2_with_tests`, 160 files) adds only **`+100 KiB`** to `/src.tar.gz` and **`+109 KiB`** to `/repo.git/` — still leaving **`>1.55 MiB` free RRAM** in Option B!)*

---

## 3. Self-Hosting Serving Design (Zero Extra SRAM!)

### 3.1 Exact Static XIP RRAM Layout & Linker/Flasher Adjustments

```text
0x6000_0000 .. 0x6001_FFFF  (128 KiB)  boot0 (immutable RoT — FORBIDDEN)
0x6002_0000 .. 0x6005_FFFF  (256 KiB)  boot1 (USB/UF2/REPL — FORBIDDEN)
0x6006_0000 .. 0x6006_02FF  (768 B)    SIGBLOCK (Ed25519ph SignatureInFlash, mkuf2.py)
0x6006_0300 .. 0x600F_CFFF  (~605 KiB) .text + core .rodata (bao1x-httpd + acme-net + status-page)
0x600F_D000 .. 0x601F_4FFF  (~990 KiB) .rodata.selfhost (XIP: /src.tar.gz + /repo.git/* + /src/)
0x601F_5000 .. 0x603A_FFFF  (~1.76 MiB) Free RRAM headroom (future growth / browseable HTML)
0x603B_0000 .. 0x603B_3FFF  (16 KiB)   ACME + Cert Dual-Slot A/B (PROTECTED by bao1x.x)
0x603B_4000 .. 0x603D_8FFF  (148 KiB)  Unused Counter Ring (64 KiB) + Reserved (84 KiB)
0x603D_9000 .. 0x603D_9FFF  (4 KiB)    Key-Vault ("BKV1" TLS leaf + ACME acct keys)
0x603D_A000 .. 0x6040_03FF  (153 KiB)  OWC / ACL / Data Slots / IFR — HARD FORBIDDEN
```

**Required Build/Flash Ceiling Override:** Because any self-hosted image (`1.05–2.32 MiB`) exceeds `bao1x.x`'s Day-1 `1 MiB` soft cap (`_bao1x_program_limit = 0x6016_0000`):
1. Pass `-C link-arg=--defsym=_bao1x_program_limit=0x603B0000` (still strictly enforcing `_bao1x_rram_hard_limit = 0x603B_0000` so the persistent Vault can never be touched!).
2. Invoke `mkuf2.py --max-addr 0x603B0000` and `bao_flash.py --max-addr 0x603B0000`.

### 3.2 Mandatory P0 Fix for True Zero-SRAM Streaming

In ``crates/bao-server/src/lib.rs:2076-2085``, custom `AppHandler` responses returning `ResponseBody::Prebaked(&'a [u8])` currently go through `begin_borrowed_prebaked_response()`, which **copies any unsent tail beyond the `4 KiB` TCP TX ring onto the heap (`Vec::with_capacity(tail.len())`)**.

**Fix (10 LOC, zero extra SRAM):**
- Add `ResponseBody::Static(&'static [u8])` to ``crates/bao-traits/src/lib.rs:190`` (keeping `ResponseBody::Prebaked(&'a [u8])` for 1 Hz mutable `status-page` buffers `<= 2.5 KiB`).
- In `bao-server`, dispatch `ResponseBody::Static(slice)` straight to the existing `self.begin_prebaked_response(idx, slice, close_after, now_ms, sym, summary)` -> `TxStream::Prebaked { data: &'static [u8], offset: 0, close_after }`.
- Result: Streaming a `470 KiB` `/src.tar.gz` or `516 KiB` `.pack` file encrypts `<= 4,074 B` chunks directly from XIP RRAM into the single shared `16.5 KiB` `RecordScratch` and `smoltcp` TX ring with **0 bytes of per-connection heap allocation**!

### 3.3 Pre-Baked HTTP/1.1 Routes & Exact Wire Headers

All responses are pre-baked at compile time in `.rodata` (headers + body concatenated, with a zero-copy `head_len` prefix slice for `HEAD` and `If-None-Match` strong-ETag matching -> zero-alloc `304 Not Modified`):

| Route | Content-Type | Additional Required Headers | Size (Clean W2) |
|---|---|---|---:|
| `GET/HEAD /src/` | `text/html; charset=utf-8` | `Content-Encoding: gzip`, `Vary: Accept-Encoding`, `ETag: "<sha16>-gz"`, `Cache-Control: public, max-age=3600`, `CSP: default-src 'none'; style-src 'unsafe-inline'` | `~4.0 KiB` |
| `GET/HEAD /src.tar.gz` | `application/gzip` | `Content-Disposition: attachment; filename="bao-httpd-src.tar.gz"`, `ETag: "<sha16>"`, `Cache-Control: public, max-age=86400, immutable`, `X-Content-Type-Options: nosniff` *(NO `Content-Encoding`!)* | **`481.2 KiB`** |
| `GET/HEAD /repo.git/HEAD` | `text/plain; charset=utf-8` | `ETag: "<sha16>"`, `Cache-Control: public, max-age=3600` | `~0.4 KiB` |
| `GET/HEAD /repo.git/info/refs` | `text/plain; charset=utf-8` | `ETag: "<sha16>"`, `Cache-Control: public, max-age=3600` *(ignore `?service=git-upload-pack` query string so git auto-falls back cleanly to Dumb-HTTP!)* | `~0.4 KiB` |
| `GET/HEAD /repo.git/objects/info/packs` | `text/plain; charset=utf-8` | `ETag: "<sha16>"`, `Cache-Control: public, max-age=3600` | `~0.4 KiB` |
| `GET/HEAD /repo.git/objects/pack/pack-<h>.idx` | `application/x-git-packed-objects-toc` | `ETag: "<sha16>"`, `Cache-Control: public, max-age=31536000, immutable` | **`6.7 KiB`** |
| `GET/HEAD /repo.git/objects/pack/pack-<h>.pack` | `application/x-git-packed-objects` | `ETag: "<sha16>"`, `Cache-Control: public, max-age=31536000, immutable` | **`522.0 KiB`** |

*Note on Smart-HTTP query fallback:* `git clone https://bao.andres.systems/repo.git` first requests `GET /repo.git/info/refs?service=git-upload-pack`. Returning `200 OK` with `Content-Type: text/plain; charset=utf-8` and the `git update-server-info` body causes Git to seamlessly execute Dumb-HTTP (`HEAD` -> `objects/info/packs` -> `.idx` -> `.pack`) in 5 static `GET`s with zero server-side CGI or compression!

### 3.4 Bandwidth / DoS Guardrails & BIO Shoup GHASH Upgrade Threshold

Serving a `470–516 KiB` binary archive is **~270× larger** than serving plain-HTML `/` (`~1.7 KiB`). On 350 MHz VexRiscv with `Zkne` AES-128-CTR (`20.4–24.4 MB/s`) + constant-time software `CtBmulGhash` (`~2–3 MB/s` effective AES-128-GCM on 350 MHz RV32IMAC), an unbounded flood of `/src.tar.gz` or `git clone` requests will saturate VexRiscv CPU inside GHASH long before USB-HS CDC-NCM (`~180 Mbps` / `22 MB/s`).

**Four Concrete Production Guardrails (Zero Extra SRAM):**
1. **Bulk-Transfer Concurrency Cap (`MAX_BULK_STREAMS = 4`):** Track an `active_bulk_streams: u8` counter in `BaoWebServer` for any `TxStream::Prebaked` with `data.len() >= 32_768`. When `active_bulk_streams >= 4`, immediately return a pre-baked static `HTTP/1.1 503 Service Unavailable\r\nRetry-After: 5\r\n...` (0 B heap) — preserving the remaining `188` connection slots and 100% of TLS handshake capacity for `/` and `/status` during an HN front-page spike!
2. **Per-Tick Fair TX Quantum (`1 TLS record <= 4,074 B` per bulk slot per poll tick):** Bounds single-tick VexRiscv GHASH latency to **`~1.5 ms`**, keeping `poll_transport()` (USB-HS NCM), `wdt_feed()`, and interactive `/` latency under `< 15 ms` p99 even with 4 bulk streams running concurrently.
3. **Slow-Reader Bulk Eviction (`10 s` TX progress timeout):** If a bulk-stream socket fails to drain at least 1 byte for `10,000 ms`, abort & release its `active_bulk_streams` slot immediately (prevents 4 slow readers from pinning all bulk slots).
4. **BIO Shoup GHASH Upgrade Threshold (Data-Driven Decision Rule):**
   - **Keep Day-1 `CtBmulGhash` (4-core BIO P-256 = `488.6 signs/s`)** as long as bulk egress stays below **`1.5 MB/s` (`~3` concurrent `/src.tar.gz` or `git clone` completions/sec)** — `Zkne + CtBmulGhash` handles `100+ RPS` of `1.7 KiB` `/` (`~170 KB/s`) at **< 10% CPU**!
   - **Upgrade to `1× BIO ghash_shoup22_1core` (Core 3) + `3× BIO P-256` (Cores 0..2)** ONLY if live telemetry shows sustained bulk egress `>= 2.0 MB/s` (or `> 50%` VexRiscv CPU spent in GHASH during `git clone` bursts):
     - Measured cost: **`+684 B` RRAM** (`ghash_shoup22_1core.S` blob) + **`-31%` P-256 peak** (`488.6 -> 336.4 signs/s`, still >2× Severe HN Burst!).
     - Measured gain: **`6.89 MB/s` (`55.1 Mbps`)** constant-time GHASH at only **31% VexRiscv CPU** (~`13` full `/src.tar.gz` downloads/sec concurrently with `336` TLS handshakes/sec, **0 µs IMEM reload**!).
     - Set `BioGhashBackend::with_threshold(..., 16)` (`256 B` / 16 blocks minimum record size; fix stack `H` zeroization from `PRO-06-01` before enabling).

---

## 4. Concrete Action Checklist (Prioritized Execution Order)

1. **P0 (30 min — Prevents OOM DoS):** Add `ResponseBody::Static(&'static [u8])` in `bao-traits` and wire it to `begin_prebaked_response` (`TxStream::Prebaked`, 0 B heap) in `bao-server`, plus `MAX_BULK_STREAMS = 4` + 1-record/tick quantum.
2. **P0 (1 hr — Makes `/src.tar.gz` Actually Reproducible & Cuts `606 KiB` RRAM):** Update `crates/src-browser/build.rs` to include the 8 missing build-critical inputs (`p256_4core_c{0..3}.bin`, SHA-256-allowlisted `isrg_root_x2.der`, `src-browser`, `bao1x-usb-hs`, `bao-frame`, `bao_flash.py`, unified `Cargo.lock`), drop duplicate Brotli HTML (or ship Option B: `/src.tar.gz` + Dumb-HTTP `/repo.git/` + `/src/` index = **`990 KiB`**), and override `_bao1x_program_limit = 0x603B0000`.
3. **P1 (2 hr — Reclaims `~51–59 KiB` Core Firmware ROM & Cleans `Cargo.lock`):**
   - Feature-gate `http-core` `embed-default-site` OFF (`-22–24 KiB`).
   - Extract `TcpPool` + `CappedSlabArena` from `bao-sim-host` into `bao-server` (removes `bao-sim-host` + 12 dead `aes-gcm` crates from `Cargo.lock`!).
   - Add `register_x25519` + `bao1x-zkne-sym` SHA-256/HMAC hooks in `bao1x-acme-net` (`-10.5 KiB`) and unify `tls-slim::sha256` (`-2.4 KiB`).
   - Unify `BioP256SignEngine::<16>` in KAT (`-2.5 KiB`) and feature-gate `bao-frame` in `bao1x-usb-hs` (so `bao1x-sram-loader` drops `tools/usb-bridge/bao-frame`).
4. **P2 (30 min — Repo Hygiene):** Delete/archive the 10 superseded directories + `26.68 MiB` of prebuilt binaries (`tools/ravenna-deploy/net_setup/bin/`, `tools/ravenna-deploy/bin/`, `tools/hn-loadgen/hn-loadgen`, `exploratory/bio-crypto/bio_sim`), unused 1/3-core BIO blobs, and `bao1x-rram-vault/src/counter_ring.rs`.
