# Baochip-1x (`bao-httpd`) End-to-End Capacity, Bottleneck & Latency Model

> **Simulator:** [`model.py`](model.py) · **Wave 2 Override Template:** [`measured_template.json`](measured_template.json) · **Raw Sweep Data:** ``sim_results.json``
>
> **Hardware Grounding:** Verilated `bio_sim` cycle counts from `bao1x_crypto_manifest.json` and RTL FIFO/IMEM architecture from `bio_bdma.sv`.

---

## 1. Executive Summary & Recommended Architecture

A single **Baochip-1x** SoC (350 MHz VexRiscv + 4× 700 MHz BIO + SCE HW crypto + 2 MiB SRAM / 4 MiB RRAM) can **comfortably survive both Hacker News #1 (100 RPS) and a severe HN + Twitter burst (300 RPS, 60% new TLS 1.3) with 0.0% drops and ~12.6 ms server p99 latency**—*provided five non-negotiable architectural choices are made*. Getting any single one of these five wrong collapses capacity by 3×–11× or causes a 98.7% Slowloris outage.

### Locked Production Recommendation (Pareto-Optimal Point)

| Subsystem | Recommended Choice | Why (Quantitative Margin) |
| :--- | :--- | :--- |
| **Page Architecture** | **Single-request inlined Brotli (≤ 10 KB)** | Fits in **1 TCP IW10 window (14.6 KB)**; **5.8×–11.1× capacity multiplier** over 6-asset 120 KB pages (10.3 vs 110 Mbps; 10% vs 86% CPU; 7.4 vs 209 ms srv p99). |
| **TLS Stack** | **`tls-slim` (~6.8 KiB/conn w/ smoltcp rings → 200 slots)** | 2.2× concurrency over `rustls` (14.8 KiB/conn → 91 slots); eliminates SRAM-wall goodput collapse under 450 RPS overload and Slowloris bursts. |
| **Transport** | **USB-HS `CDC-NCM` (180 Mbps) or `CDC-ECM` (120 Mbps)** | 300 RPS burst requires **33.5 Mbps** wire rate. SPI W5500 (25 MHz = 17.5 Mbps, 36 MHz = 25.2 Mbps) drops **23%–44%**; USB-HS CDC-ACM (32 Mbps) saturates at 289 RPS. |
| **X25519 ECDHE** | **`x25519_4bio` (2.83 ms) + 256-key Ephemeral Pool (16 KiB) refilled via batched `ed25519_4bio` fixed-base birational map (0.78 ms)** | Raises Severe Burst ceiling **295 → 463 RPS (+57%)**; slashes srv p50/p99 from **51.2 / 179.9 ms → 5.1 / 12.6 ms (14×)**; drops BIO util from **100% → 64%**. |
| **P-256 Signing & Sym Crypto** | **SCE PKE (parallel w/ BIO) + SCE AES-128-GCM / SHA-256** *(fallback: `bio_p256` + 30–60% ticket resumption)* | SCE PKE runs **concurrently** with BIO X25519 with **zero BIO IMEM swaps** (463 RPS ceiling). Pure SW VexRiscv P-256 (15 ms blocking) collapses at 98–135 RPS (34%–41% drops). |
| **Admission & DoS Defense** | **Adaptive Keep-Alive (`5s → 1s → 0s` at 50%/75% util) + 1s stalled header timeout + 15% stalled-slot cap + Handshake Queue `Q = 32`** | Turns **98.7% Slowloris outage** (`rustls` static 5s KA) into **0.0% legitimate drops (7.9 ms p99)**; `Q = 32` bounds overload latency without starving active connections. |

---

## 2. Hardware Ground Truth & RTL Architectural Findings

### 2.1 BIO Coprocessor Architecture (`bio_bdma.sv` & `bao1x_crypto_manifest.json`)

Inspecting `bio_bdma.sv` (lines 160–165, 379–387) and `bao1x_crypto_manifest.json` reveals a **critical hardware constraint**:

1. **4 BIO Cores, 4 KiB Per-Core IMEM (`MEM_SIZE_BYTES = 0x1000`), but Only 4 Shared Hardware FIFOs Total (`regfifo[0..3]`)**:
   - `x25519_1bio` (`7,303,327` cycles = **10.433 ms** @ 700 MHz) uses **all 4 FIFOs** as register scratchpad (`FIFO0..FIFO3`).
   - Consequently, **you CANNOT run 4× `x25519_1bio` in parallel**. BIO crypto execution is serialized across the shared 4-FIFO fabric.
   - Therefore, **`x25519_4bio` (`1,979,013` cycles = 2.827 ms)** is strictly **3.69× higher throughput and 3.69× lower latency** than `x25519_1bio`.
2. **Birational Fixed-Base Ephemeral X25519 Keygen Trick (`3.65×` Faster Refill)**:
   - `ed25519_4bio` Phase A (`R = r·B`) is already verified in `bao1x_crypto_manifest.json` at **`541,483` cycles = 0.774 ms** @ 700 MHz (combined Phase A+B = `548,348` cycles = 0.783 ms; `ed25519_1bio` = `2,574,549` cycles = 3.678 ms).
   - Because Ed25519 and X25519 share the same basepoint and prime $p = 2^{255}-19$, computing an ephemeral X25519 keypair via `ed25519_4bio` Phase A + Montgomery birational map $u = (1+y)/(1-y) \bmod p$ (~0.04 ms on VexRiscv) takes **0.78 ms** vs **2.83 ms** for arbitrary-point `x25519_4bio`.
   - Batch-refilling 32 ephemeral keys per IMEM swap amortizes the ~60 µs APB IMEM reload (`15.5 KiB` over APB) to **2 µs/key**, keeping sustained ECDHE BIO time at `2.83 + 0.78 = 3.61 ms` (**277 HS/s sustained**, **354 HS/s burst** while the 256-key pool drains) vs `5.65 ms` (**177 HS/s**) for naive online `x25519_4bio`.
3. **True Hardware Parallelism (`VexRiscv` ∥ `BIO` ∥ `SCE PKE` ∥ `USB DMA`)**:
   - When BIO stays loaded with `x25519_4bio` and **SCE PKE** executes ECDSA P-256 `CertificateVerify` signing (~2.50 ms), BIO and SCE PKE run **simultaneously** while the 350 MHz VexRiscv handles `smoltcp`, HTTP/1.1, and SCE AES-128-GCM/SHA-256—eliminating IMEM reloads on the handshake critical path.

### 2.2 Memory Budgets (2 MiB SRAM / 4 MiB RRAM)

| SRAM Region (2,048 KiB Total) | Budget (KiB) | Notes |
| :--- | ---: | :--- |
| Kernel / Runtime / Stacks / Page Tables | 256 | Bare-metal / minimal Xous server |
| Static TLS Certs, ACME State, Ticket Keys | 96 | Pre-encoded ECDSA P-256 chain + session ticket anti-replay |
| Network DMA Frame Rings (`smoltcp` pool) | 64 | ~32× 1.6 KiB Ethernet frames + descriptors |
| Shared Handshake Scratchpad | 64 | Temporary transcript / handshake buffers |
| Ephemeral X25519 Key Pool (256 × 64 B) | 16 | Absorbs ~1.4s of 180 HS/s burst at 0 ms keygen latency |
| Fragmentation & Burst Safety Headroom | 192 | ~10% guard band |
| **Usable Active Connection Pool SRAM** | **1,360** | **`rustls` @ 14.8 KiB/conn → 91 conns** · **`tls-slim` @ 6.8 KiB/conn → 200 conns** |

- **RRAM (4,096 KiB Total)** is **never a bottleneck**: `tls-slim` firmware (~240 KiB) + BIO blobs (52 KiB) + Brotli site (10–120 KiB) + certs (16 KiB) = **~318–428 KiB (< 11% of 4 MiB)** (`rustls` ≈ ~658–768 KiB, < 19%).

---

## 3. Master Pareto Table Across All 4 Hacker News Traffic Profiles

All results below are from `model.py --sim-seconds 20` (causally-faithful multi-resource DES with independent FIFO queues for CPU, BIO, SCE PKE, and Network Link, plus Little's Law & analytical bottleneck bounds).

### 3.1 Profile A: Normal HN #1 (`100 RPS, 40% new TLS 1.3, 10 KB Brotli`)

| Configuration | MaxConn | MaxRPS (Analyt.) | Bottleneck | Goodput (RPS) | Drop% | Srv p50/p99 (ms) | Cli p99 (ms) | Util CPU/BIO/SCE/Link | PeakConn |
| :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `naive_rustls_swp256_w5500_25` | 92 | 45 | `SRAM_Conns` | 85.1 | **17.8%** | 13.6 / 211.0 | 350 | 47 / 47 / 0 / 50% | 92/92 |
| `rustls_staticKA5s_usbNCM_sce` | 91 | 44 | `SRAM_Conns` | 83.9 | **15.3%** | 1.2 / 6.7 | 218 | 9 / 8 / 4 / 5% | 91/91 |
| `slim_staticKA5s_usbNCM_sce_res30` | 200 | 97 | `SRAM_Conns` | 99.4 | **2.2%** | 1.2 / 7.3 | 226 | 10 / 14 / 7 / 6% | 200/200 |
| `rustls_adaptKA_usbNCM_sce` | 91 | 694 | `BIO_Crypto` | 102.2 | 0.0% | 1.2 / 7.7 | 229 | 12 / 15 / 7 / 6% | 70/91 |
| `slim_w5500_25_sce_pool` | 200 | 166 | `Network_Link` | 102.2 | 0.0% | 11.9 / 46.8 | 244 | 16 / 15 / 7 / 61% | 134/200 |
| `slim_w5500_36_sce_pool` | 200 | 240 | `Network_Link` | 102.2 | 0.0% | 7.6 / 22.4 | 238 | 15 / 15 / 7 / 43% | 135/200 |
| `slim_usbACM_sce_pool` | 200 | 304 | `Network_Link` | 102.2 | 0.0% | 5.8 / 16.8 | 239 | 18 / 15 / 7 / 34% | 135/200 |
| `slim_usbNCM_swP256_pool` | 200 | 193 | `VexRiscv_CPU` | 102.2 | 0.0% | 7.9 / 81.7 | 269 | 53 / 15 / 0 / 6% | 123/200 |
| `slim_usbNCM_sce_1bio_online` | 202 | 120 | `BIO_Crypto` | 102.2 | 0.0% | 1.2 / 220.8 | 369 | 10 / 85 / 7 / 6% | 122/202 |
| `slim_usbNCM_bioP256_pool` | 200 | 505 | `BIO_Crypto` | 102.2 | 0.0% | 1.2 / 11.4 | 231 | 10 / 20 / 0 / 6% | 136/200 |
| **`RECOMMENDED_slim_usbNCM_sce_res30_Q32`** | **200** | **694** | **`BIO_Crypto`** | **102.2** | **0.0%** | **1.2 / 7.4** | **229** | **10 / 15 / 7 / 6%** | **136/200** |

### 3.2 Profile B: Severe HN + Twitter Burst (`300 RPS, 60% new TLS 1.3, 10 KB Brotli`)

| Configuration | MaxConn | MaxRPS (Analyt.) | Bottleneck | Goodput (RPS) | Drop% | Srv p50/p99 (ms) | Cli p99 (ms) | Util CPU/BIO/SCE/Link | PeakConn |
| :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `naive_rustls_swp256_w5500_25` | 92 | 30 | `SRAM_Conns` | 159.7 | **46.1%** | 66.6 / 893.0 | 1022 | 86 / 88 / 0 / 96% | 92/92 |
| `rustls_staticKA5s_usbNCM_sce` | 91 | 30 | `SRAM_Conns` | 160.9 | **46.0%** | 1.2 / 7.4 | 244 | 16 / 14 / 7 / 9% | 91/91 |
| `slim_staticKA5s_usbNCM_sce_res30` | 200 | 65 | `SRAM_Conns` | 158.1 | **46.5%** | 1.2 / 7.2 | 232 | 14 / 14 / 7 / 9% | 200/200 |
| `slim_w5500_25_sce_pool` | 200 | 158 | `Network_Link` | 162.7 | **43.5%** | 592.8 / 1218.3 | 1398 | 24 / 20 / 10 / **100%** | 153/200 |
| `slim_w5500_36_sce_pool` | 200 | 228 | `Network_Link` | 228.7 | **22.8%** | 317.8 / 603.9 | 792 | 36 / 42 / 20 / **100%** | 157/200 |
| `slim_usbACM_sce_pool` | 200 | 289 | `Network_Link` | 287.4 | **1.7%** | 169.2 / 338.8 | 535 | 57 / 62 / 30 / **100%** | 159/200 |
| `slim_usbNCM_swP256_pool` | 200 | 135 | `VexRiscv_CPU` | 193.6 | **34.3%** | 223.9 / 748.0 | 904 | **100%** / 28 / 0 / 11% | 154/200 |
| `slim_usbNCM_sce_1bio_online` | 202 | 80 | `BIO_Crypto` | 166.1 | **43.4%** | 1.2 / 668.8 | 894 | 15 / **100%** / 8 / 10% | 113/202 |
| `slim_usbNCM_sce_4bio_online` | 202 | 295 | `BIO_Crypto` | 291.8 | **1.2%** | 51.2 / 179.9 | 383 | 34 / **100%** / 31 / 18% | 164/202 |
| `slim_usbNCM_sce_4bio_poolX25519` | 200 | 295 | `BIO_Crypto` | 295.1 | 0.0% | 6.4 / 92.4 | 279 | 34 / 97 / 31 / 18% | 157/200 |
| `slim_usbNCM_bioP256_pool` | 200 | 337 | `BIO_Crypto` | 295.7 | 0.0% | 7.3 / 30.5 | 264 | 36 / 89 / 0 / 18% | 157/200 |
| `slim_usbNCM_bioEd25519_pool` | 200 | 394 | `BIO_Crypto` | 295.9 | 0.0% | 6.1 / 19.3 | 258 | 36 / 76 / 0 / 18% | 157/200 |
| `slim_usbNCM_sce_SWsym_res30` | 200 | 407 | `VexRiscv_CPU` | 295.8 | 0.0% | 7.4 / 24.2 | 262 | 73 / 64 / 31 / 18% | 158/200 |
| `slim_usbECM_sce_pool` | 200 | 463 | `BIO_Crypto` | 295.9 | 0.0% | 5.7 / 13.1 | 256 | 39 / 64 / 31 / 27% | 157/200 |
| `rustls_adaptKA_usbNCM_sce` | 91 | 463 | `BIO_Crypto` | 295.8 | 0.0% | 5.6 / 12.9 | 256 | 43 / 64 / 31 / 18% | 79/91 |
| **`RECOMMENDED_slim_usbNCM_sce_res30_Q32`** | **200** | **463** | **`BIO_Crypto`** | **295.9** | **0.0%** | **5.1 / 12.6** | **255** | **35 / 64 / 31 / 18%** | **157/200** |
| `RECOMMENDED_slim_usbNCM_sce_pskKE_res60` | 200 | 929 | `VexRiscv_CPU` | 295.9 | 0.0% | 1.8 / 8.0 | 253 | 32 / 26 / 18 / 18% | 157/200 |

### 3.3 Profile C: Heavy-Asset Anti-Pattern (`100 views/s × 6 requests / 120 KB page`)

| Configuration | MaxConn | MaxRPS (Analyt.) | Bottleneck | Goodput (views/s) | Drop% | Srv p50/p99 (ms) | Cli p99 (ms) | Util CPU/BIO/SCE/Link | PeakConn |
| :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `slim_w5500_25_sce_pool` | 200 | **15** | `Network_Link` | 9.3 | **85.7%** | 3836 / 7527 | 7910 | 21 / 9 / 2 / **100%** | 165/200 |
| `slim_w5500_36_sce_pool` | 200 | **22** | `Network_Link` | 15.7 | **79.0%** | 2610 / 5087 | 5516 | 28 / 13 / 4 / **100%** | 165/200 |
| `slim_usbACM_sce_pool` | 200 | **28** | `Network_Link` | 22.0 | **72.2%** | 3839 / 3978 | 4390 | 43 / 17 / 5 / **100%** | 169/200 |
| `slim_usbNCM_swP256_pool` | 200 | **40** | `VexRiscv_CPU` | 58.3 | **38.9%** | 1532 / 1778 | 2165 | **100%** / 20 / 0 / 39% | 169/200 |
| `slim_usbNCM_sce_SWsym_res30` | 200 | **45** | `VexRiscv_CPU` | 40.4 | **54.5%** | 2259 / 2378 | 2825 | **100%** / 15 / 6 / 29% | 170/200 |
| `rustls_adaptKA_usbNCM_sce` | 91 | 111 | `VexRiscv_CPU` | 93.9 | **4.5%** | 49.6 / 220.9 | 608 | 89 / 67 / 28 / 60% | **91/91** |
| `slim_usbECM_sce_pool` | 200 | 104 | `VexRiscv_CPU` | 99.6 | **0.9%** | 174.5 / 360.9 | 769 | **97%** / 59 / 29 / 95% | 177/200 |
| **`RECOMMENDED_slim_usbNCM_sce_res30_Q32`** | **200** | **120** | **`VexRiscv_CPU`** | **101.4** | **0.0%** | **43.3 / 209.1** | **630** | **86 / 60 / 30 / 64%** | **178/200** |

### 3.4 Profile D: Slowloris + HN Flood (`100 stuck tabs + 150 RPS legitimate`)

| Configuration | MaxConn | MaxRPS (Analyt.) | Bottleneck | Goodput (RPS) | Drop% | Srv p50/p99 (ms) | Cli p99 (ms) | Util CPU/BIO/SCE/Link | PeakConn |
| :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `naive_rustls_swp256_w5500_25` | 92 | **0** | `SRAM_Conns` | 8.6 | **94.3%** | 6.5 / 56.1 | 270 | 2 / 4 / 0 / 5% | **92/92** |
| `rustls_staticKA5s_usbNCM_sce` | 91 | **0** | `SRAM_Conns` | **1.9** | **98.7%** | 1.2 / 5.6 | 254 | 0 / 0 / 0 / 0% | **91/91** |
| `slim_staticKA5s_usbNCM_sce_res30` | 200 | 49 | `SRAM_Conns` | 120.3 | **19.6%** | 1.2 / 6.3 | 233 | 11 / 11 / 6 / 7% | **200/200** |
| `slim_w5500_25_sce_pool` | 200 | 166 | `Network_Link` | 150.3 | 0.0% | 30.4 / 171.8 | 334 | 23 / 21 / 10 / 90% | 142/200 |
| `slim_usbNCM_swP256_pool` | 200 | 193 | `VexRiscv_CPU` | 150.4 | 0.0% | 20.0 / 252.6 | 380 | 77 / 21 / 0 / 9% | 137/200 |
| `rustls_adaptKA_usbNCM_sce` | 91 | 694 | `BIO_Crypto` | 148.6 | 0.0% | 1.3 / 8.3 | 247 | 18 / 22 / 11 / 9% | 74/91 |
| **`RECOMMENDED_slim_usbNCM_sce_res30_Q32`** | **200** | **694** | **`BIO_Crypto`** | **150.4** | **0.0%** | **1.2 / 7.9** | **235** | **15 / 21 / 10 / 9%** | **135/200** |

---

## 4. Deep-Dive on Each Design Lever

### 4.1 Proof: Why Single-Request Inlined Brotli (10 KB) Is a ~10× Force Multiplier

Comparing **Normal HN (`100 views/s × 1 req, 10 KB`)** vs **Heavy-Asset Anti-Pattern (`100 views/s × 6 reqs, 120 KB`)**:

| Metric (at 100 page views/sec) | Inlined 10 KB Brotli | Heavy 6-Asset 120 KB | Multiplier Penalty |
| :--- | ---: | ---: | ---: |
| Aggregate Wire Bandwidth | **10.3 Mbps** | **110.2 Mbps** | **10.7×** |
| VexRiscv CPU Util (Recommended, SCE sym) | **10%** | **86%** | **8.6×** |
| Max RPS on `SPI W5500 @ 25 MHz` | **166 RPS** (0% drop) | **15 RPS** (85.7% drop) | **11.1×** |
| Max RPS on `USB-HS CDC-ACM` | **304 RPS** (0% drop) | **28 RPS** (72.2% drop) | **10.9×** |
| Max RPS without SCE Sym Offload (SW ChaCha20) | **447 RPS** (0% drop) | **45 RPS** (54.5% drop) | **9.9×** |
| Max RPS on Recommended (`USB-NCM + SCE`) | **694 RPS** | **120 RPS** | **5.8×** |
| Server p99 Latency (Recommended) | **7.4 ms** | **209.1 ms** | **28.3×** |
| TCP Slow-Start RTTs (`IW10 = 14.6 KB`) | **1 RTT** | **4 RTTs + 4 parallel conns** | **4×+ slot hold time** |

**Takeaway:** Inlining CSS/SVG/JS into a single pre-compressed ≤ 10 KB Brotli payload in RRAM is the **single highest-ROI optimization in the entire system**. It shrinks wire traffic by 10.7×, cuts VexRiscv TCP/AEAD CPU by 8.6×, avoids HTTP/1.1 multi-connection browser fan-out (4× TLS handshakes), and fits the entire response inside one TCP Initial Window (`IW10 = 14.6 KB`).

### 4.2 Transport Bottleneck Analysis (`USB-NCM/ECM` vs `CDC-ACM` vs `SPI W5500`)

At Severe HN Burst (`300 RPS × (60% new × 15.4 KB + 40% KA × 11.8 KB)`), wire demand is **33.5 Mbps** aggregate (TX+RX):
- **SPI W5500 `MACRAW` @ 25 MHz** (~17.5 Mbps effective half-duplex after SPI cmd/reg overhead): saturates at **158 RPS** (43.5% drops at 300 RPS).
- **SPI W5500 `MACRAW` @ 36 MHz** (~25.2 Mbps effective): saturates at **228 RPS** (22.8% drops at 300 RPS).
- **USB-HS `CDC-ACM` framed** (~32 Mbps effective after COBS/SLIP byte-framing + host TTY bridge): sits at **100% saturation** at 300 RPS (**289 RPS ceiling**, 339 ms srv p99, 57% CPU).
- **USB-HS `CDC-ECM` (120 Mbps)** and **`CDC-NCM` (180 Mbps)**: both cruise at **18%–27% link utilization** with **12.6–13.1 ms srv p99** and zero link queueing. **Target `CDC-NCM` (or `CDC-ECM`) for production.**

### 4.3 Signing Backend × TLS 1.3 Session Resumption (`0%, 30%, 60%`)

Note a crucial RFC 8446 browser behavior: Chrome/Firefox/Safari resume TLS 1.3 using **`psk_dhe_ke`** (skips ECDSA P-256 `CertificateVerify` + 2.2 KB cert chain, **still performs X25519 ECDHE** for forward secrecy). Sensitivity at Severe Burst (`300 RPS`, `tls-slim`, `USB-NCM`, `BIO 4-core + pool`):

| Signing Backend | Resume% (`psk_dhe_ke`) | MaxRPS | Bottleneck | Goodput | Drop% | Srv p50/p99 (ms) | CPU% | BIO% | SCE% |
| :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `sce_pke` (2.5 ms, parallel) | 0% | **463** | `BIO_Crypto` | 295.8 | 0.0% | 5.1 / 12.7 | 37% | 64% | 45% |
| `sce_pke` (2.5 ms, parallel) | 30% | **463** | `BIO_Crypto` | 295.9 | 0.0% | 5.1 / 12.6 | 35% | 64% | 32% |
| `sce_pke` (2.5 ms, parallel) | 60% | **463** | `BIO_Crypto` | 295.9 | 0.0% | 5.1 / 12.4 | 33% | 64% | 18% |
| `bio_p256` (1.8 ms, serialized) | 0% | **302** | `BIO_Crypto` | 295.6 | 0.0% | 8.9 / **94.7** | 38% | **98%** | 0% |
| `bio_p256` (1.8 ms, serialized) | 30% | **337** | `BIO_Crypto` | 295.7 | 0.0% | 7.3 / **30.5** | 36% | 89% | 0% |
| `bio_p256` (1.8 ms, serialized) | 60% | **381** | `BIO_Crypto` | 295.9 | 0.0% | 5.4 / **21.7** | 34% | 78% | 0% |
| `sw_p256` (15 ms, blocking CPU) | 0% | **98** | `VexRiscv_CPU` | 171.8 | **41.3%** | 284.0 / 864.1 | **100%** | 20% | 0% |
| `sw_p256` (15 ms, blocking CPU) | 30% | **135** | `VexRiscv_CPU` | 193.6 | **34.3%** | 223.9 / 748.0 | **100%** | 28% | 0% |
| `sw_p256` (15 ms, blocking CPU) | 60% | **214** | `VexRiscv_CPU` | 245.0 | **18.0%** | 176.5 / 451.2 | **100%** | 45% | 0% |

**Takeaways:**
- **SW VexRiscv P-256 is disqualifying**—even at 60% resumption it locks up VexRiscv at 100% and drops 18% of requests with 451 ms p99.
- **SCE PKE** is the ideal signing backend because it runs **concurrently with BIO X25519** and keeps BIO permanently loaded with X25519 (463 RPS ceiling even at 0% resumption).
- **`bio_p256` is a viable fallback** if SCE PKE driver access is blocked, *especially with TLS 1.3 session tickets enabled* (30%–60% resumption cuts BIO p99 from 94.7 ms → 21.7–30.5 ms and adds +26% headroom).
- **If `psk_ke` (no DHE) is negotiated** by repeat clients at 60% resumption, ceiling leaps from **463 → 929 RPS** (CPU-limited, BIO at 26%).

### 4.4 `rustls` vs `tls-slim`, Adaptive Keep-Alive & Handshake Queue Limit `Q ∈ {16, 32, 64}`

Sensitivity at **Severe Burst (300 RPS)** and **Extreme Overload Spike (450 RPS, 60% new TLS = 270 HS/s)**:

| Stack | Keygen Mode | `Q` | MaxConn | 300 RPS Drop% | 300 RPS p99 | 450 RPS Goodput | 450 RPS Drop% | 450 RPS p99 | 450 PeakConn | Slowloris Drop% |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `rustls` | `online_x25519` | 16 | 92 | 2.1% | 90.4 ms | 357.2 | 21.2% | 91.9 ms | 74/92 | 0.0% |
| `rustls` | `online_x25519` | 32 | 92 | 1.4% | 180.1 ms | 353.6 | 22.1% | 182.4 ms | 74/92 | 0.0% |
| `rustls` | `online_x25519` | **64** | 92 | **32.2%** | **363.3 ms** | **173.3** | **61.2%** | **363.4 ms** | **91/92** | 0.0% |
| `rustls` | `pool_ed25519_fb` | 16 | 91 | 0.0% | 12.9 ms | 444.4 | 0.9% | 56.8 ms | 80/91 | 0.0% |
| `rustls` | `pool_ed25519_fb` | 32 | 91 | 0.0% | 12.9 ms | 441.7 | 0.8% | 113.7 ms | 80/91 | 0.0% |
| `rustls` | `pool_ed25519_fb` | **64** | 91 | 0.0% | 12.9 ms | **399.1** | **10.2%** | **227.7 ms** | **91/91** | 0.0% |
| `tls_slim` | `online_x25519` | 16 | 202 | 2.4% | 90.7 ms | 356.1 | 21.4% | 91.7 ms | 157/202 | 0.0% |
| `tls_slim` | `online_x25519` | 32 | 202 | 1.2% | 179.9 ms | 356.1 | 21.0% | 182.2 ms | 156/202 | 0.0% |
| `tls_slim` | `online_x25519` | 64 | 202 | 0.2% | 354.0 ms | 352.6 | 21.3% | 363.2 ms | 159/202 | 0.0% |
| `tls_slim` | `pool_ed25519_fb` | **16** | 200 | **0.0%** | **12.6 ms** | **446.6** | **0.5%** | **54.7 ms** | 160/200 | **0.0%** |
| **`tls_slim`** | **`pool_ed25519_fb`** | **32** | **200** | **0.0%** | **12.6 ms** | **445.2** | **0.3%** | **109.5 ms** | **160/200** | **0.0%** |
| `tls_slim` | `pool_ed25519_fb` | 64 | 200 | 0.0% | 12.6 ms | 445.9 | 0.0% | 163.5 ms | 160/200 | 0.0% |

**Takeaways:**
1. **Static Keep-Alive (5s) is lethal on 2 MiB SRAM**: by Little's Law, 180 new conns/s × 5s = 900 slots needed, causing **46% drops** in Severe Burst on *both* `rustls` and `tls-slim`, and a **98.7% Slowloris outage** on `rustls`.
2. **Beware `Q = 64` bufferbloat & slot starvation**: On `rustls` (91 slots), `Q = 64` allows queued handshakes to monopolize 70% of SRAM slots, collapsing 450 RPS goodput from **444 → 399 RPS** (with keypool) and **357 → 173 RPS** (online keygen).
3. **Lock `Q = 32` on `tls-slim`** (or **`Q = 16`** for tightest tail latency ~55 ms under extreme overload, or if constrained to `rustls`).

---

## 5. Wave 2 Integration Guide (`--measured-json`)

In Wave 2, replace estimates with real bench/hardware measurements without touching `model.py`:

```bash
# 1. Inspect / copy default measured parameter schema
python3 docs/perf/model.py --dump-schema > wave2_measured.json
# (or start from docs/perf/measured_template.json)

# 2. Re-run full sweep & lock production parameters
python3 docs/perf/model.py \
  --measured-json wave2_measured.json \
  --sim-seconds 20 \
  --json-out docs/perf/wave2_locked.json
```

### Parameter Ownership by Wave 2 Subagent

| Subagent | JSON Keys to Populate in `--measured-json` |
| :--- | :--- |
| **SA-2A / SA-2B** (Crypto / BIO / SCE) | `sce_pke_p256_sign_ms`, `sce_pke_dispatch_cpu_ms`, `bio_p256_4core_sign_ms`, `sw_vexriscv_p256_sign_ms`, `bio_imem_reload_ms`, `cpu_aead_per_kb_sce_ms`, `cpu_aead_per_kb_sw_ms`, `cpu_hkdf_sha256_sce_ms`, `cpu_hkdf_sha256_sw_ms` |
| **SA-4 / SA-5** (TLS Stack / HTTP) | `conn_ram_rustls_kb`, `conn_ram_tls_slim_kb`, `cpu_tls_hs_parse_rustls_ms`, `cpu_tls_hs_parse_slim_ms`, `cpu_http_req_parse_ms`, `rram_firmware_rustls_kb`, `rram_firmware_tls_slim_kb`, `sram_hs_scratch_kb` |
| **SA-7** (Transport / smoltcp / Bridge) | `link_usb_ncm_mbps`, `link_usb_ecm_mbps`, `link_usb_acm_mbps`, `link_w5500_25mhz_mbps`, `link_w5500_36mhz_mbps`, `link_*_cpu_pkt_ms`, `link_*_rtt_ms`, `cpu_smoltcp_per_pkt_ms`, `sram_net_dma_rings_kb` |
