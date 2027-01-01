# Baochip-1x (`bao1x` / Dabao) Ground-Truth BSP, Hardware Driver & OS Recon Matrix

> **Scope & Provenance**: All hardware claims below are grounded directly in upstream source code and RTL inspected on 2026-12-26:
> - `betrusted-io/xous-core` (shallow clone `/tmp/bao-bsp-recon/xous-core`)
> - `baochip/baochip-1x` (shallow clone `/tmp/bao-bsp-recon/baochip-1x`)
> - `baochip/dabao` (shallow clone `/tmp/bao-bsp-recon/dabao`)
> - `ArmstrongSubero/dabao-sdk` (shallow clone `/tmp/bao-bsp-recon/dabao-sdk`)
> - `tana_ash/baochip-bm-rs` (`bao1x-bm-hal` v0.2.1 / `bao1x-bm-pac` v0.1.0 on crates.io & Codeberg, `/tmp/bao-bsp-recon/baochip-bm-rs`)
> - Read-only RTL reference `bio_bdma.sv` (`/usr/local/google/home/andreser/.gemini/jetski/brain/b0c2372d-ded5-4db1-907a-459a4d8114a5/scratch/bio-sim/rtl/bio_bdma.sv`)

---

## Executive Readiness Matrix

| Subsystem | Hardware Capability (Verified RTL / Docs) | `xous-core` (`bao1x-hal` / services) | `dabao-sdk` (Bare-Metal C) | `bao1x-bm-hal` (Bare-Metal Rust) | Verdict for `bao-httpd` |
|---|---|---|---|---|---|
| **CPU Core & Crypto ISA** | VexRiscv RV32IMAC + **Zknd/Zkne** (`AesZknPlugin`) ONLY; 16 KiB 4-way I$, 16 KiB 4-way D$, Sv32 MMU (8-entry I/D TLB). **No `Zbkc` (`clmul`), no `Zknh`, no `Zbb`.** | Uses `Zknd`/`Zkne` in `services/aes/src/zkn*.rs` | Standard RV32IMAC (software mbedTLS AES/GCM) | Standard RV32IMAC | Use CPU `Zknd`/`Zkne` for AES blocks; **no HW GHASH** (`clmul` absent) |
| **SCE AES** (`0x4002_D000`) | ECB, CBC, CTR, CFB, OFB (128/192/256-bit). **NO GCM / NO GHASH.** 256 B AIB/AOB segments. | **Not exposed** (uses VexRiscv `zkn` instead) | Full driver (`hardware_aes/aes.c`) | None | Optional; CPU `Zknd`/`Zkne` avoids SCE reset/bus contention |
| **SCE HASH** (`0x4002_B000`) | SHA-256, SHA-512, BLAKE2s/2b/3, SHA-3, HMAC-SHA256/512; 512 B MSG segment. | Bootloader-only `no_std` (`bao1x-boot/sha2-bao1x`); **not in userspace** | Full streaming SHA-256/512 + HMAC (`hardware_sha/sha_stream.c`) | None | **Ready** — port `sha_stream.c` / `sha2-bao1x` to Rust |
| **SCE PKE** (`0x4002_C000`) | Modular math (up to 4096/6144b), ECC P-256/P-384/P-521/secp256k1, **X25519**, **Ed25519**, RSA modexp. | **Not implemented anywhere** | Full driver (`hardware_pke/{pke,pke_ecc}.c`, `hardware_sign/{ecdsa,ed25519}.c`) | None | **Ready with mandatory PLL1/errata workarounds** (port from `dabao-sdk`) |
| **SCE TRNG** (`0x4002_E000`) | Ring-oscillator TRNG + LFSR/AES-128 DRBG postproc; 2×1 KiB buffers. | Raw mode only (`bao1x-hal/src/sce/trng.rs`); `_Lfsr`/`_Aes` `todo!()` | Postproc opt 2 via FIFO5 (`hardware_trng/trng.c`) | None | **Ready** — always feed raw TRNG into CSPRNG/CTR-DRBG |
| **USB 2.0 HS (Corigine UDC)** (`0x5020_2000`) | USB 2.0 **HS (480 Mbps)** + FS; EP0 (64 B) + **4 IN / 4 OUT** Bulk/Intr EPs; xHCI-like TRB DMA in IFRAM. | Working HS 512 B in `usb-bao1x` (Xous) & `boot1`/`baremetal` (`no_std`); 1 in-flight 512 B pkt/EP | **None** (only BIO bit-banged USB Host) | None | **Ready** — reuse `bao1x-hal/src/usb/driver.rs` + `baremetal/.../usb/` |
| **SPI Master (UDMA SPIM)** (`0x5010_5000..8000`) | 4× SPIM (3-ch UDMA CMD/TX/RX in IFRAM, <64 KiB/xfer). Electrical spec **Tclk ≥ 40 ns (25 MHz max)**. Dabao exposes **SPIM2** (`PC0..PC3`). | Working `no_std`+`std` (`bao1x-hal/src/udma/spim.rs`) | Working C (`hardware_spi/spi.c`, capped at 256 B) | Working `embedded-hal` + async (`bao1x-bm-hal/src/spim.rs`) | **Ready for W5500 `MACRAW` @ 25 MHz** on SPIM2 |
| **ReRAM** (`0x6000_0000`, 4 MiB) | 32 B atomic write (no erase needed), 50–200 µs/32 B, **≤10k writes/word**. Key slots (`0x603F_0000`) **DEPRECATED (HW bug)**. | Working (`bao1x-hal/src/rram.rs`); 872 KiB app region on Dabao | Working (`hardware_rram/rram.c`, I-cache safe); **3.48 MiB** free | None | **Ready with strict anti-brick discipline** (never write `<0x6006_0000` or `≥0x603D_A000`) |
| **BIO-BDMA** (`0x5012_4000`) | 4× RV32IM cores, 4 KiB IMEM/core, 4×8-word FIFOs, shared single-beat AXI4-Lite/AHB DMA. | Working (`bao1x-hal/src/bio_hw.rs`) | Working (`hardware_bio/`, `hardware_bio_dma/`) | Working (`bao1x-bm-hal/src/bio.rs`) | **Ready** — APB IMEM load (~50–80 µs), BIO DMA to IFRAM needs 0 cache flush |
| **Sv32 MMU Key Isolation** | VexRiscv Sv32 MMU + `COREUSER` (ASID/PPN/priv hardware tag for RRAM Data Slots & SCE). | Full multi-process OS; `COREUSER` locked to PID 3 (`keystore`) | Working M-mode/S-mode Sv32 Key-Vault (`src/mmu/bao_{mmu,keyvault}.c`) | None | Both Xous 2-process and bare-metal M/S-mode Sv32 are proven on silicon |

---

## 1. Crypto Hardware Readiness

### 1.1 CPU Core & RISC-V Scalar Crypto (`GenCramSoC.scala`, `riscv.md`, `services/aes/`)
- **Verified CPU configuration** (`baochip-1x/VexRiscv/GenCramSoC.scala:87-195`):
  - **VexRiscv** RV32IMAC with **16 KiB 4-way I-cache** (`cacheSize = 4096*4`, 32 B lines, 64-bit AXI4) and **16 KiB 4-way D-cache** (`cacheSize = 4096*4`, 32 B lines, 32-bit AXI4, LR/SC + AMO). *(Note: `riscv.md:26-27` writes "4k, 4-way" meaning 4 KiB per way × 4 ways = 16 KiB.)*
  - **Uncached I/O regions** (`GenCramSoC.scala:171-181`): `0x4000_0000–0x5FFF_FFFF` (including **IFRAM0/1**, **SCE**, **UDMA**, **USB**, **BIO**) and `0xA000_0000–0xFFFF_FFFF`. Main SRAM (`0x6100_0000`) and RRAM (`0x6000_0000`) are **cached**.
  - **Scalar Crypto Plugin**: Line 159 instantiates `new AesZknPlugin` — **Zknd + Zkne (`aes32esi`, `aes32esmi`, `aes32dsi`, `aes32dsmi`) ONLY** (`riscv.md:5,29`).
  - **Confirmed Absent**: **No `Zbkc` (`clmul`/`clmulh`)**, **no `Zknh` (SHA-256)**, and **no `Zbb` (`rol`/`ror`)** — confirmed in `xous-core/services/aes/src/zkn.rs:101-104`, which manually emulates 32-bit rotate with `srli`/`slli`/`or`.
  - In `xous-core/services/aes/src/lib.rs:57-66`, `bao1x` uses CPU `zkn` (or `zkn_chaff` with TRNG chaffing), **not** SCE AES.

### 1.2 SCE AES (`0x4002_D000`) — **NO Hardware AES-GCM / GHASH**
- **Verified Hardware Modes** (`baochip-1x/docs/src/cryptographic-processor.md:1410-1431`):
  - `AES_OPT1` bits `[6:4]` support **only** `0: MODE_ECB`, `1: MODE_CBC`, `2: MODE_CTR`, `3: MODE_CFB`, `4: MODE_OFB` with 128/192/256-bit keys (`AES_OPT1[1:0]`).
  - **There is NO hardware GHASH multiplier and NO AES-GCM mode anywhere in the SCE.**
  - SCERAM buffers (`cryptographic-processor.md:82-84`): `SEG_AKEY` (`+0x1C00`, 256 B), `SEG_AIB` (`+0x1D00`, 256 B), `SEG_AOB` (`+0x1E00`, 256 B). Longer payloads must be chunked in 256 B pieces (or streamed via FIFO-2/3 + SDMA).
- **Driver Status**:
  - `xous-core` (`libs/bao1x-hal`): **Not implemented/exposed** (only `sce::trng` exists in `libs/bao1x-hal/src/sce.rs:1`).
  - `dabao-sdk` (`src/bao1x/hardware_aes/aes.c:70-189`): Cleanly implemented for ECB, CBC, CTR (`AES_OPT3_CTR_WORD3 = 1<<5`), CFB in 256 B chunks.
  - `bao1x-bm-hal`: **None**.
- **TLS 1.3 Cipher Suite Impact**:
  - `TLS_AES_128_GCM_SHA256` can use CPU `Zknd`/`Zkne` (fastest, ~zero bus overhead, no SCE contention) or SCE AES-CTR for encryption, **but GHASH must execute in software on VexRiscv** (or on BIO cores if offloaded) because neither CPU nor SCE has `GF(2^128)` multiply.
  - `TLS_CHACHA20_POLY1305_SHA256` avoids GHASH entirely and runs constant-time on RV32IM (or BIO-accelerated) with small footprint.

### 1.3 SCE HASH (`0x4002_B000`) — SHA-256, SHA-512, HMAC
- **Verified Hardware** (`cryptographic-processor.md:712-1007`): Supports SHA-256 (`0x00`), SHA-512 (`0x01`), RIPEMD (`0x02`), BLAKE2s/2b/3 (`0x03-0x05`), SHA-3 (`0x06`), and hardware HMAC-SHA256/512 (`0x40/0x50/0x60`, `0x41/0x51/0x61`). `SEG_MSG` (`+0x0400`, 512 B = 8×64 B SHA-256 blocks), `SEG_HOUT` (`+0x0600`, 256 B).
- **Driver Status**:
  - `xous-core/bao1x-boot/sha2-bao1x/src/sha256.rs:28-95`: Working Rust `no_std` hardware SHA-256/SHA-512 (`digest` crate traits), **machine-mode / single-threaded only**; NOT exposed to Xous userspace services.
  - `dabao-sdk/src/bao1x/hardware_sha/sha_stream.c:1-627`: Full streaming SHA-256, SHA-512, and HMAC-SHA256/512 with per-context state save/restore (`HOUT`) so multiple TLS handshake transcripts can interleave safely!
- **Gotcha**: `HASH_FUNC_INIT` (`0xFF`) must load `H` and `K` constants into `SEG_LKEY` before use (`sha_stream.c:7`, `combohash.rs:53-65`). Any SCE reset (`SCE_RESETRAM = 0x5A`, e.g. from PKE!) wipes these constants, requiring re-init.

### 1.4 SCE TRNG (`0x4002_E000`)
- **Verified Hardware** (`cryptographic-processor.md:1543-1779`): 2–8 analog ring oscillators, parity filter, health test, LFSR or AES-128 DRBG post-processing, 2×1 KiB buffers (`SEG_RNGA` `+0x1F00`, `SEG_RNGB` `+0x2300`, FIFO-4/5).
- **Driver Status**:
  - `xous-core/libs/bao1x-hal/src/sce/trng.rs:117-197`: Implements `Mode::Raw` (`PARITY_FILTER_EN`, all RO chains enabled); `_Lfsr` and `_Aes` are `todo!()`.
  - `dabao-sdk/src/bao1x/hardware_trng/trng.c:35-93`: Uses `TRNG_POSTPROC = 0xF821` (postproc opt 2 = AUTO-AES128, health test off), reads `RNG_BUF_B` via FIFO-5.
- **Gotcha** (`trng.rs:158-163`): Raw TRNG output on silicon has subtle biases (~>0.5 bit/bit entropy); **always condition raw samples through a CSPRNG (e.g., ChaCha20/HMAC-DRBG/CTR-DRBG)** before generating TLS nonces or ephemeral keys.

### 1.5 SCE PKE (`0x4002_C000`) — P-256 ECDSA, X25519, Ed25519, RSA
- **Verified Hardware** (`cryptographic-processor.md:1008-1316`): Dedicated public-key accelerator supporting modular arithmetic (64–4096/6144 bits), prime-curve ECC (`secp192/224/256k1/256r1/384r1/521r1` via `PIR_ECINIT`/`ECPM`/`ECPA`/`ECPD`), **X25519 (`PIR_X25519 = 0x3B`)**, **Ed25519 (`PIR_EDPM = 0x2B`)**, and RSA (`PIR_RSAME`).
- **Driver Status**:
  - `xous-core` & `bao1x-bm-hal`: **ZERO PKE code** (`grep` across all of `xous-core` found no references to `HW_PKE_BASE` — only clock/SRAM trim boilerplate).
  - `dabao-sdk`: **Complete, hardware-tested C drivers** ported from CrossBar Daric SDK:
    - `src/bao1x/hardware_pke/pke.c` (clock setup, mod add/sub/mul/inv/exp)
    - `src/bao1x/hardware_pke/pke_ecc.c` (`pke_ecc_point_mul`, `pke_x25519`, `pke_ed25519_*`)
    - `src/bao1x/hardware_sign/ecdsa.c` (RFC 6979 deterministic ECDSA sign/verify for P-256/secp256k1/P-384)
    - `src/bao1x/hardware_sign/ed25519.c` (RFC 8032 Ed25519 sign/verify)
- **CRITICAL PKE Silicon Gotchas (Verified in `dabao-sdk`)**:
  1. **PKE fails at `boot1` default PLL1 clock (`pke.c:103-164`)**: `boot1` / `xous-core/libs/bao1x-hal/src/clocks.rs:190` sets PLL1 to 1/4 of PLL0 ("cheeseballed" TODO). You **must** take CPU off PLL, power down PLL, write `CGU_PLLQ` upper byte `0x2300` (divide VCO by 12), re-lock PLL, clear `CGU_SEC` bit 12 (disable PKE clock-skipping cipher hardening), and write `CGU_FDPKE = 0xFF` (`sram.md:114`: PKERAM max 300 MHz).
  2. **`pke_sce_prepare()` wipes all SCERAM & resets SCE (`pke.c:190-218`)**: Issuing `SCE_RESETRAM = 0x5A` then `0xA5` destroys any active SCE AES key schedule and SHA constants. You must serialize SCE access and reload AES keys / re-run `HASH_FUNC_INIT` after PKE calls.
  3. **`SCE_SUBCLKEN` bit order differs from Daric docs (`pke.c:195-196`, `sce.h:27-31`)**: Verified RTL bits are `bit 0 = SDMA`, `bit 1 = AES`, `bit 2 = PKE`, `bit 3 = HASH`, `bit 4 = ALU` (`0x1F` enables all).
  4. **Multiplier cache silicon bug (`pke.c:261-271`)**: Fast 4-MAC modular multiplication requires a dummy 6144-bit `PKE_FN_RSAMM` (`mult_mod_ex()`) first to clear the multiplier cache.
  5. **Scalar `k = 1` bug (`pke_ecc.c:261-266`)**: Hardware returns garbage for `k = 1` on `pke_ecc_point_mul`; software must special-case `kbits == 1` and copy `P`.
  6. **Side-channel note (`ecdsa.c:6`)**: The `dabao-sdk` ECDSA software glue is explicitly marked **"Not constant time"** — harden scalar/nonce handling in our Rust `key-vault` port (and enable SCE `PKE_MIMMCR` `opt_sec` bit 3 where compatible).

---

## 2. USB 2.0 HS (Corigine UDC) Readiness

### 2.1 Hardware Architecture (`ch05-00-usb.md`, `usb/utra.rs`, `usb/driver.rs`)
- **Base Address & IRQ**: `CORIGINE_USB_BASE = 0x5020_2000`, length `0x3000` (`bao1x-hal/src/usb/utra.rs:197-200`), IRQ 145 wired to `IRQARRAY1` (`usb-bao1x/src/hw.rs:146`).
- **Speed & Endpoints** (`ch05-00-usb.md:23-28`, `driver.rs:1219-1220`):
  - USB 2.0 **High Speed (480 Mbps)** and **Full Speed (12 Mbps)** confirmed.
  - `DEVCAP = 0x20014401`: **1 Event Ring**, **EP0** (Control, 64 B MPS), plus **4 physical IN endpoints and 4 physical OUT endpoints** (EP1–EP4, Bulk & Interrupt; `CRG_EP_NUM = 8` PEI slots).
  - Internal USBRAM (`sram.md:131-136`): `1088×64b` share_mem + `1088×64b` odb_mem + `256×64b` idb_mem.
- **512 B High-Speed Bulk Confirmed**:
  - `bao1x-hal/src/usb/driver.rs:1310`: `DEVCONFIG` defaults to `CRG_UDC_CFG0_MAXSPEED_HS` (`3`).
  - `services/usb-bao1x/src/hw.rs:29`: `pub const SERIAL_MAX_PACKET_SIZE: usize = 512;` using Betrusted's forked `usb-device` (`betrusted-io/usb-device`) and `usbd-serial` (`v0.1.1-betrusted`).
  - `bao1x-boot/boot1/src/platform/bao1x/usb/handlers.rs:78` & `baremetal/src/platform/bao1x/usb/mod.rs:103`: `HS_MAX_PKT_SIZE / HS_BULK_MPS = 512` running live in `no_std` bare-metal!
- **Electrical Note** (`ch01-00-electrical-specifications.md:10-14`): Dabao is a 2-layer board; HS works on Dabao by default, and a persistent OWC (`UsbDefaultSpeed`, slot 18) exists to fall back to FS (`usb_speed full`) on poor cables/boards. Also `PC13` (`SE0_PIN`, `board/dabao.rs:35-50`) controls the USB switch/SE0 enumeration pin on Dabao and must be released to Input to enumerate!

### 2.2 DMA & IFRAM Buffer Constraints (`usb/driver.rs:49-81, 1113-1192`)
- **Mandatory IFRAM Placement**: All Corigine UDC DMA structures (ERST, Event Ring, Device Contexts, EP0/EP1–4 Transfer Rings, and Data Buffers) **must reside in IFRAM (`0x5000_0000–0x5003_FFFF`)**, verified by `udc_pointer_check!` (`driver.rs:106-109`). In Xous, IFRAM must be identity-mapped (`P == V`, `usb-bao1x/src/main.rs:101-106`).
- **IFRAM Footprint**:
  - Default `driver.rs:62`: `CRG_IFRAM_PAGES = 5` (20 KiB at top of IFRAM1) covers ERST (256 B) + Event Ring (512 B) + EP Contexts (512 B) + EP0 Ring (256 B) + 8×64 EP TRBs (8 KiB) + EP0 buf (256 B) + 8×512 B app bufs (4 KiB) = ~13.8 KiB.
  - Dabao board config (`board/dabao.rs:22-24`): Reserves `CRG_IFRAM_PAGES = 23` (92 KiB of IFRAM1), leaving **36 KiB in IFRAM1 + 112 KiB in IFRAM0** free for UDMA/BIO!
- **Single-In-Flight Bottleneck in Current `bao1x-hal`**:
  - `driver.rs:58, 1119-1123`: Because `CRG_UDC_APP_BUF_LEN = 512 == HS MPS`, `get_app_buf_ptr()` allows **only 1 in-flight 512 B packet per PEI** (returns `None` → `UsbError::WouldBlock` until the completion IRQ retires it, fix for `xous-core#1017`).
  - `driver.rs:81`: `MAX_TRB_XFER_LEN = 1024`, though the Corigine UDC TRB hardware supports arbitrary multi-packet Normal TRBs (up to 64 KiB/TRB or chained TDs) when buffers are enlarged in IFRAM!

### 2.3 Xous vs Bare-Metal USB Status & CDC-ACM vs CDC-ECM/NCM
- **Bare-metal ecosystem reality**:
  - `dabao-sdk` has **NO** Corigine UDC device driver (only BIO USB Host `hardware_bio_usbh`).
  - `bao1x-bm-hal` has **NO** USB driver.
  - **`xous-core/libs/bao1x-hal/src/usb/driver.rs`** + **`xous-core/baremetal/src/platform/bao1x/usb/`** (or `boot1/.../usb/`) IS the **only** existing `no_std` USB-HS driver for Baochip-1x!
- **Framed `CDC-ACM` Today**:
  - **Under Xous (`usb-bao1x`)**: Ready out of the box via `Opcode::SerialSendDataBlocking` / `SerialHookBinary` (`usb-bao1x/src/main.rs:763-854`), 4 KiB IPC pages chunked into 512 B HS packets. Limited by single-in-flight 512 B slot + Xous IPC page-lend + `usbd-serial` 1 KiB ring + IRQ-masking copies (`hw.rs:222-283`). Realistic throughput: **~1–4 MB/s** (plenty for Day-1 HTTP/TLS bring-up, **note**: `usb-bao1x` currently fills **all 4 EP pairs** with NKRO Keyboard + RawFido + CDC-ACM, `hw.rs:79-96`).
  - **Under Bare-Metal (`CorigineUsb` direct)**: Eliminating MSC/HID/Xous-IPC and expanding CDC Bulk IN/OUT IFRAM buffers from 512 B to 4–16 KiB (allowing multi-packet TRBs or 4–8×512 B pipelined TRBs per EP) can push **~10–25+ MB/s** sustained over USB-HS Bulk CDC-ACM (using SLIP/COBS/length-prefixed L2/L3 frames bridged to a host TUN/TAP daemon)!
- **`CDC-ECM` / `CDC-NCM` Effort**:
  - Requires: (a) removing HID/FIDO or MSC to free endpoints (only 4 IN/OUT pairs exist), (b) handling `SET_INTERFACE` alternate settings 0 (disabled) and 1 (active) + `SET_ETHERNET_PACKET_FILTER` on EP0 (`driver.rs` / `hw.rs:87-96` notes EP0 SETUP-OUT quirks in `usb-device`), (c) supporting ≥1514 B Ethernet frames (or 2–4 KiB NCM NTBs) across `CRG_UDC_APP_BUF_LEN` (requires bumping IFRAM per-EP buffer to ≥2048 B and fixing ZLP/short-packet boundaries via `CRG_XFER_AZP`), and (d) bypassing `CorigineWrapper::alloc_ep`'s IN/OUT-pair-only quirk (`driver.rs:2402-2405`).
  - **Verdict**: Use **framed CDC-ACM on Day 1** (zero USB descriptor risk, instant bring-up with `baremetal/.../usb/` or `usb-bao1x`), then upgrade the bare-metal Corigine descriptors to **CDC-NCM** (native Linux/macOS/Windows driver, zero host helper daemon, multi-frame USB-HS aggregation) in Phase 2.

---

## 3. SPI / UDMA & ReRAM Readiness

### 3.1 SPI Master (UDMA SPIM) — Ready for W5500 `MACRAW`
- **Hardware** (`baochip-1x/docs/src/spim.md:5-86`): 4× UDMA SPIM controllers (`SPIM0..3` at `0x5010_5000..0x5010_8000`, IRQs 80–95). Each has 3 UDMA channels (**CMD**, **TX**, **RX**) reading/writing **IFRAM** (`0x5000_0000–0x5003_FFFF`, max `< 65,536` B per DMA op, `bao1x-hal/src/udma/spim.rs:318-319`). Supports command lists (`CFG`, `SOT`, `SEND_CMD`, `TX_DATA`, `RX_DATA`, `FULL_DUPL`, `EOT` with `CS_KEEP`).
- **Dabao Breakout Pinout** (`dabao/docs/pinout/pins.csv:11-15, 19-20, 22-28`):
  - **SPIM2** is directly broken out on header pins 10–14 (`AF2` per `ch01-00-electrical-specifications.md:128-131`):
    - `PC0` (Pin 14) = `SPI2CLK`, `PC1` (Pin 12) = `SPI2D0` (MOSI), `PC2` (Pin 11) = `SPI2D1` (MISO), `PC3` (Pin 10) = `SPI2CS0` (plus `PB11`/`PB12` alt CS0/CS1).
    - `PB1–PB5` (Pins 29, 31–32, 34–35) are free GPIOs for W5500 `INTn` and `RSTn`.
  - **SPIM1** (QSPI) is also exposed on `PC7–PC13` (Pins 1–2, 4–7, 9) — avoid `PC13` because it is Dabao's USB `SE0` / `PROG` boot pin!
- **Max Reliable SPI Clock**:
  - `PERCLK` targets **100 MHz** (`bao1x-hal/src/clocks.rs:20, 116`).
  - Divider formula (`spim.md:101-103`): `clkdiv = 0` → `PERCLK` (100 MHz); `clkdiv ≥ 1` → `PERCLK / (2 * clkdiv)`.
  - **Electrical Specification Limit** (`ch01-00-electrical-specifications.md:258`): **SPI Master `Tclk` min = 40 ns → 25.0 MHz max guaranteed** (`clkdiv = 2` at `PERCLK = 100 MHz`).
  - Confirmed in production bootloader: `boot1/src/platform/bao1x/usb/glue.rs:43-47` passes `spi_clk_freq = perclk / 4` (25 MHz) and `sys_clk_freq = perclk / 2` (50 MHz) to `Spim::new_with_ifram()` (note `spim.rs:340` computes `clk_div = sys_clk_freq / spi_clk_freq`, so passing `perclk / 2` yields `clkdiv = 2` → 25 MHz!).
  - At **25 MHz** SPI, raw wire rate is **3.125 MB/s** (~20–22 Mbps effective W5500 `MACRAW` throughput with UDMA 1536 B single-burst transfers). *(Open question: whether `clkdiv = 1` = 50 MHz runs cleanly on short jumper wires to a W5500 module despite violating the 40 ns datasheet Tclk spec — test empirically after 25 MHz bring-up.)*
- **Driver Comparison & Quirk**:
  - `bao1x-hal/src/udma/spim.rs`: Full `no_std` + `std` driver with arbitrary IFRAM buffer sizing (`tx_data_async`, `tx_rx_data_async`).
  - `bao1x-bm-hal/src/spim.rs`: Clean `no_std` Rust `embedded-hal` + `async` SPIM driver with const-generic IFRAM `UdmaBuffer` sizes! Documents a **critical hardware quirk** (`spim.rs:235-251`): poll `REG_*_SADDR != 0` rather than `CFG_EN` to check channel completion.
  - `dabao-sdk/src/bao1x/hardware_spi/spi.c:22-24`: Hardcoded 256 B static buffers (too small for 1518 B Ethernet frames without modification).

### 3.2 ReRAM Write Granularity, Endurance, Bricking Rules & 4 MiB Map
- **Hardware Specs** (`baochip-1x/docs/src/rram.md:5-125`):
  - **Total Size**: 4 MiB at `0x6000_0000–0x603F_FFFF` (256-bit parallel array = **32-byte atomic write unit**; supports single 32 B write or page write up to 32×32 B = 1,024 B). **No erase required before overwrite.**
  - **Write Latency**:
    - 1×32 B word: ~50 µs avg (0→1) to ~120 µs avg (1→0), **<200 µs max**.
    - 32×32 B (1 KiB): ~800 µs avg (0→1) to ~1,500 µs avg (1→0), **<2,560 µs max**.
  - **Endurance** (`rram.md:26`, `bao1x-api/src/offsets/common.rs:188`): **≤ 10,000 writes per 256-bit (32 B) word.** Suitable for firmware, static web assets, TLS certs/keys, and infrequent config — **never** for per-request logs or counters!
  - **Silicon Bug Warning (`rram.md:44-49`)**: Crypto **Key Slots (`0x603F_0000–0x603F_FFFF`) are DEPRECATED due to a hardware bug — DO NOT USE.** Use **Crypto Data Slots** (`0x603E_0000–0x603E_FFFF`, 2,048 × 32 B = 64 KiB, ACL + `COREUSER` protected) or MMU-isolated RRAM pages (`0x603D_9000–0x603D_A000`).
- **Write Protocol & Bricking Hazards** (`bao1x-hal/src/rram.rs:50-95, 193-229`, `dabao-sdk/src/bao1x/hardware_rram/rram.c:8-20, 76-165`):
  1. **Address Guard**: Never write `< 0x6006_0000` (`boot0`/`boot1` — permanent brick!) or `≥ 0x603D_A000` (OWCs/ACLs/slots — irreversible!).
  2. **I-Cache & IRQ Atomicity**: RRAM commits to the *last RRAM address touched*. Steps: disable IRQs → write 8×32-bit (or 4×64-bit) words to target → **from I-cache (zero RRAM instruction fetches!)** write `RRCCR = 0xFC02` (`WRITE_CMD | SECURITY_MODE`), write `0x5200` (LOAD) to target, write `0x9528` (WRITE) to target, wait/NOPs, write `RRCCR = 0xFC00` (`NORMAL | SECURITY_MODE`) → `cache_flush()` (`fence.i` + `.word 0x500F`, `bao1x-hal/src/lib.rs:75-88`) → readback verify (retry up to 2×).
  3. **Do NOT read `RRC_CR`** (`dabao-sdk/.../rram.c:32, 135`): Always write the full constant `0xFC00 | mode` rather than RMW. (In Xous `std`, `bao1x-hal/src/rram.rs:67-95` runs the commit inside a software IRQ handler on `IRQARRAY11` to prevent preemption mid-write.)

#### Exact 4 MiB ReRAM Memory Map (`0x6000_0000–0x6040_03FF`)

| Address Range | Size | Region | Bare-Metal Availability | Xous Dabao Usage (`offsets/{common,dabao}.rs`) |
|---|---|---|---|---|
| `0x6000_0000–0x6001_FFFF` | 128 KiB | `boot0` (immutable RoT) | **FORBIDDEN** (HW RO) | `BOOT0_START` (immutable) |
| `0x6002_0000–0x6005_FFFF` | 256 KiB | `boot1` (UF2/USB/REPL) | **FORBIDDEN** (brick!) | `BOOT1_START` |
| `0x6006_0000–0x6009_FFFF` | 256 KiB | App start (`+0x300` sigblock) | **FREE** (`BAREMETAL_START`) | `LOADER_START` (`loader.uf2`) |
| `0x600A_0000–0x602F_FFFF` | 2,432 KiB | Main code / assets | **FREE** (code + static assets) | `KERNEL_START` + 6 OS services (`xous.uf2`) |
| `0x6030_0000–0x603D_8FFF` | 868 KiB | Upper storage / app | **FREE** (static assets / config) | Detached apps (`apps.uf2`, `APP_RRAM_LEN = 872 KiB` incl. `0x603D_9000`) |
| `0x603D_9000–0x603D_9FFF` | 4 KiB | Last user page | **FREE** (`dabao-sdk` Key-Vault) | End of `APP_RRAM` |
| `0x603D_A000–0x603D_BFFF` | 8 KiB | One-Way Counters (256×32 B) | Slots 128–255 user OWC | Slots 0–127 system, 128–255 user |
| `0x603D_C000–0x603D_FFFF` | 16 KiB | Access Control Bank | ACLs only (single write) | ACLs for Data Slots |
| `0x603E_0000–0x603E_FFFF` | 64 KiB | Crypto Data Slots (2048×32 B) | ACL/`COREUSER` protected | `keystore` (PID 3) secrets & pubkeys |
| `0x603F_0000–0x603F_FFFF` | 64 KiB | Crypto Key Slots | **DEPRECATED — DO NOT USE** | **DEPRECATED — DO NOT USE** |
| `0x6040_0000–0x6040_03FF` | 1 KiB | IFR (factory fuses/trim) | Read-only / factory | Read-only / factory |

**Safe Free RRAM Totals**: **3,559 KiB (3.48 MiB)** in bare-metal (`0x6006_0300–0x603D_A000`) vs **872 KiB** in stock Xous Dabao (`0x6030_0000–0x603D_A000`).

---

## 4. BIO APB vs DMA Host-to-BIO Loading Latency (`bio_bdma.sv`)

Verified directly from `bio_bdma.sv` and `bao1x-hal/src/bio_hw.rs`:

1. **Host → BIO IMEM Loading (`bio_bdma.sv:1705-1764`, `bio_hw.rs:262-288`) — APB Only, Core Halted**:
   - There is **NO DMA engine to load BIO IMEM**. Each core's 4 KiB (`1024 × 32-bit`) `Ram_1rw_s` is written over **APB (`apbs_imem[0..3]`, PCLK = 50 MHz)** while the core is stopped (`imem_wr_mode[j] = en_sync[j] == 0`, line 1738).
   - `apbx_imem[j].pready = 1'b1` (0 APB wait states), crossing a 2-stage `aclk` CDC (`psel_sync`/`penable_sync` → rising-edge `host_mem_wr_stb`, lines 1716-1734). Only full 32-bit writes are valid (`ram_wr_mask = 4'b1111`, line 1760).
   - **Latency**: Each uncached APB 32-bit write takes ≥2 PCLK cycles (40 ns @ 50 MHz) + bridge latency (~50–80 ns/word). Loading a full **4,096 B IMEM = ~50–80 µs** (or **~100–160 µs** with `BioSharedState::load_code()`'s readback `verify_code()`).
2. **Host ↔ BIO FIFOs (`bio_bdma.sv:632-652`) — APB 50 MHz**:
   - Page-mapped `apbs_fifo[0..3]` (8-word deep hardware FIFOs per channel) also run on PCLK (50 MHz) with `pready = 1'b1`, bounding CPU-driven FIFO streaming to ~15–20 Mwords/s (~60–80 MB/s peak, ~20–40 MB/s with polling).
3. **BIO-Initiated DMA (`bio_bdma.sv:27-31, 59, 1079-1336, 1766-1777`) — Single Non-Bursting AXI4-Lite / AHB Master**:
   - Any BIO core load/store with `addr[31:28] >= 1` (`≥ 0x1000_0000`, line 1770) triggers external DMA: `≥ 0x6000_0000` routes to `axim` (AXI4-Lite → SRAM0/1 & RRAM); `0x4000_0000–0x5FFF_FFFF` routes to `ahbm` (AHB → IFRAM0/1 & peripherals).
   - **Strict Single-Master Priority Arbitration** (`bio_bdma.sv:1079-1128`): Only **one core** can own the DMA engine at a time (`dma_active`), with fixed priority **Core 0 > Core 1 > Core 2 > Core 3** (`priority_demux`-safe concurrency is mandatory if multiple cores access external RAM!).
   - **Per-Word Latency**: Both `REGISTER_RAM` (line 27) and `PIPELINE_AXI_RD` (line 31) are enabled, plus `axil_cdc` (`aclk` → `hclk`, set to isochronous `clocking_mode = 3` in `bio_hw.rs:216`) + `axil_filter` (4 range filters). Because it is **non-bursting single-beat AXI4-Lite**, each external `lw`/`sw` stalls the BIO core ~10–15 `aclk` cycles (~30–45 ns @ 350 MHz → ~70–100 MB/s single-core peak, zero CPU cycles).
   - **Cache Coherency Critical Rule**: VexRiscv caches main SRAM (`0x6100_0000`, 16 KiB D-cache), so BIO DMA to/from SRAM requires explicit `cache_flush()` (`fence.i` + `.word 0x500F`). **Using IFRAM (`0x5000_0000–0x5003_FFFF`, uncached on VexRiscv) for BIO DMA buffers eliminates all cache coherency hazards and flush stalls!**

---

## 5. Memory & OS Tradeoff: Xous vs Bare-Metal Rust

### 5.1 On-Chip RAM Inventory (`baochip-1x/docs/src/sram.md:40-85`)
- **Main SRAM (Cached, AXI @ 350 MHz)**: `SRAM0` (1,024 KiB @ `0x6100_0000`) + `SRAM1` (1,024 KiB @ `0x6110_0000`) = **2,048 KiB (2 MiB)** contiguous.
- **IFRAM (Uncached DMA RAM, AHB @ 87.5–100 MHz)**: `IFRAM0` (128 KiB @ `0x5000_0000`) + `IFRAM1` (128 KiB @ `0x5002_0000`) = **256 KiB**.
- **BIO RAM**: 16 KiB (4×4 KiB). **AORAM**: 8 KiB (`0x5030_0000`). **SCERAM**: 9.75 KiB (fixed crypto segments).

### 5.2 Exact Budget Comparison

| Resource / Dimension | Minimal Xous on Dabao (`cargo xtask dabao`) | Bare-Metal Rust + M-Mode Sv32 Key-Vault |
|---|---|---|
| **Processes / Privilege Model** | Kernel (PID 1, S/M-mode) + 6 `IniF` XIP services (`xous-ticktimer`, `keystore` PID 3, `xous-log`, `xous-names`, `usb-bao1x`, `bao1x-hal-service`) + detached app(s) (`xtask/src/main.rs:1037`). | Single binary, 2 hardware domains via VexRiscv Sv32 MMU (modeled on `dabao-sdk/src/mmu/bao_mmu.c`): S-mode `httpd-tls` + M-mode `key-vault` via `ecall`. |
| **SRAM Overhead (Verified Mechanisms)** | Kernel image copied to SRAM (`phase2.rs:101`) + per-process Sv32 L1/L2 PTs (16–24 KiB/proc) + `ProcessImpl` (4 KiB/proc) + demand-paged stacks (`minielf.rs:176-203`, 4 KiB initial/thread; ~15–20 active threads across 6 services) + service heaps/queues (`usb-bao1x` 4 KiB RX + 2 KiB `usbd-serial`). **Est. ~350–550 KiB used** *(open: measure exact `test freemem` on board)*. | `bao1x_mmu_keyvault.ld:5-26`: M-mode data (16 KiB) + M-mode stack (16 KiB) + 32×4 KiB page tables (128 KiB) + S-mode main/trap stacks + guards (76 KiB) = **236 KiB total** (can shrink PT pool to 32–48 KiB → **~140 KiB**!). |
| **Free Main SRAM for `httpd-tls` + `smoltcp`** | **~1.45 – 1.65 MiB** (plenty for `httpd-tls` + `key-vault`, though tighter for large multi-connection buffers). | **~1.81 – 1.90 MiB** (`0x1C5000` = 1,812 KiB in `bao1x_mmu_keyvault.ld:26`). |
| **Free RRAM for App + Static Web Assets** | **872 KiB** (`APP_RRAM_LEN` at `0x6030_0000..0x603D_A000`, `offsets/dabao.rs:25-27`). | **3,559 KiB (3.48 MiB)** (`0x6006_0300..0x603D_A000`). **4× larger!** |
| **Networking (`smoltcp` / `services/net`)** | `services/net` (`device.rs`) is **Precursor/WF200-only** — zero `bao1x` support. Must embed `smoltcp` in `httpd-tls`. | Embed `smoltcp` (`no_std`) directly in S-mode app with zero IPC overhead. |
| **USB-HS & SPI Throughput** | IPC page-lend per 4 KiB + `usb-bao1x` 1-in-flight 512 B slot; `usb-bao1x` fills all 4 EP pairs (HID+FIDO+CDC). | Direct `CorigineUsb` (multi-TRB IFRAM pipelining, 10–25+ MB/s) & direct UDMA SPIM2 (W5500 @ 25 MHz). |
| **Hardware Crypto (SCE PKE / SHA)** | **NO PKE driver** and **NO userspace SHA driver** in `xous-core`! `keystore` (PID 3, `gen2_api.rs`) only offers AES/KWP/OWC/ephemeral ops. | Direct M-mode access to SCE PKE (P-256/X25519/Ed25519), SHA-256/512, AES, TRNG (ported from `dabao-sdk`). |
| **Key-Vault Isolation Feasibility** | **Feasible (2 options)**: (A) 2nd detached process `key-vault` (Sv32 isolated from `httpd-tls`, IPC signing), or (B) fork `keystore` (PID 3, **hardware `COREUSER` + RRAM Data Slot ACL** isolation — even kernel cannot read keys without ASID spoofing!). | **Proven on silicon (`dabao-sdk/src/mmu/`)**: S-mode `httpd-tls` page table never maps `KEYVAULT_BASE` (`0x603D_9000`) or SCE (`0x4002_0000`) or RRC (`0x4000_0000`); M-mode `ecall` signs via PKE and wipes SCERAM. |

### 5.3 Critical Insight on `COREUSER`
- `baochip-1x/docs/src/rram.md:276` & `xous-core/loader/src/platform/bao1x/bao1x.rs:297-325`: In Xous, `loader` locks `COREUSER` (`PROTECT = 1`) before jumping to the kernel so **only User-mode ASID = 3 (`keystore`)** gets `TRUSTED_USER` hardware access to protected RRAM Data Slots.
- In bare-metal (launched directly by `boot1` at `0x6006_0000`), `COREUSER` is **not** locked by Xous `loader` — so our bare-metal M-mode monitor can lock `COREUSER` itself (via `bao1x_hal::coreuser`, `PRIVILEGE = M-mode` or dedicated ASID/PPN window) **in addition to** Sv32 page-table isolation! *(Open question: verify whether factory `boot1` locks `COREUSER` before jumping to `BAREMETAL_START` on Dabao — check `bao1x-boot/boot1/src/secboot.rs` during bring-up!)*

---

## 6. Clear Recommendation & Day-1 Bring-Up Blueprint

### Recommendation: **Bare-Metal `no_std` Rust + M-Mode Sv32 Key-Vault for Day-1 Bring-Up** (with clean portability to Xous 2-Process Split in Phase 2)

**Why Bare-Metal Rust wins decisively for Day 1**:
1. **Unblocks Hardware Crypto immediately**: `xous-core` lacks SCE PKE and userspace SCE SHA drivers, and its `keystore` lacks ECDSA/X25519 signing. Bare-metal lets us port `dabao-sdk`'s verified PKE/SHA/TRNG register sequences (including the mandatory PLL1 fix!) directly into a tiny Rust M-mode crate without modifying Xous kernel/loader/keystore.
2. **Maximum Network & USB-HS Speed**: Direct `CorigineUsb` in `no_std` bypasses Xous IPC and `usb-bao1x`'s 4-EP-exhausted composite stack, allowing both immediate **framed HS CDC-ACM** bring-up AND easy expansion to multi-packet TRBs / **CDC-NCM**, alongside zero-overhead 25 MHz UDMA SPIM2 for **W5500 `MACRAW`**.
3. **4× RRAM Asset Capacity + ~1.85 MiB Free SRAM**: 3.48 MiB RRAM (vs 872 KiB in Xous Dabao) lets `bao-httpd` serve real static web apps/WASM/assets straight from XIP RRAM without external SPI flash.
4. **Real Sv32 Hardware Isolation on Day 1**: Modeling the privilege boundary directly on `dabao-sdk/src/mmu/{bao_mmu.c, bao_keyvault.c}` isolates TLS private keys + SCE + RRC in M-mode (~16–32 KiB TCB) while `smoltcp` + TLS + HTTP run in unprivileged S-mode (or U-mode) — giving the exact same hardware Sv32 security guarantee as a 2-process Xous split, with 10× less bring-up friction.
5. **Phase-2 Xous Portability**: Keep the transport (`smoltcp::phy::Device`) and signer (`KeyVaultSigner` trait: `public_key()`, `sign_hash()`, `ecdh_x25519()`) cleanly abstracted so the exact same `httpd-tls` + `smoltcp` crate can later drop onto Xous (using `usb-bao1x` + a Xous `key-vault` PID 3 service) with zero protocol changes.

### Exact Upstream Code Files to Build From

| Component | Exact Reference File(s) to Reuse / Port | Action |
|---|---|---|
| **Bare-Metal Boot, Clocks & UF2 Packaging** | `xous-core/baremetal/src/platform/bao1x/{bao1x.rs, link.x}` & `xous-core/libs/bao1x-hal/src/clocks.rs` | Reuse startup (`0x6006_0300`), UF2 sigblock header, `init_clock_asic()` (700 MHz fclk / 350 MHz aclk / 100 MHz perclk), and `bao1x-hal::cache_flush()`. |
| **USB 2.0 HS Framed CDC-ACM** | `xous-core/libs/bao1x-hal/src/usb/{driver.rs, utra.rs, compat.rs}` + `xous-core/baremetal/src/platform/bao1x/usb/{mod.rs, driver.rs, handlers.rs}` | Reuse `no_std` `CorigineUsb` directly; strip MSC, keep EP2/EP3 HS CDC-ACM (512 B MPS); expand IFRAM buffers in IFRAM1 (`0x5002_0000`) for multi-packet bulk TX/RX. Release `PC13` (`board/dabao.rs:35-50`). |
| **UDMA SPIM2 (W5500 `MACRAW`)** | `bao1x-bm-hal/src/spim.rs` (for `embedded-hal` + `SADDR != 0` quirk) + `xous-core/libs/bao1x-hal/src/udma/spim.rs` | Configure `SPIM2` on `PC0..PC3` (AF2) at **25 MHz** (`clkdiv = 2`), with 2×2 KiB TX/RX + 64 B CMD buffers in **IFRAM0** (`0x5000_0000`). |
| **SCE PKE (P-256 / X25519) & SHA-256 & TRNG** | `dabao-sdk/src/bao1x/hardware_pke/{pke.c, pke_ecc.c}`, `hardware_sign/ecdsa.c`, `hardware_sha/sha_stream.c`, `hardware_trng/trng.c`, `hardware_regs/include/hardware/regs/sce.h` | Port to `no_std` Rust inside M-mode `key-vault` module. **Must include** `pll1_setup()` (`PLL1_Q = 0x2300`, `CGU_SEC &= ~(1<<12)`, `CGU_FDPKE = 0xFF`), `mult_mod_ex()`, `k == 1` guard, and SCE mutex/re-init after PKE resets. |
| **CPU AES (`Zknd`/`Zkne`)** | `xous-core/services/aes/src/zkn.rs` | Reuse `aes32esi`/`aes32esmi` assembly for fast AES-128-GCM (paired with software/BIO GHASH) if `TLS_AES_128_GCM_SHA256` is enabled alongside `TLS_CHACHA20_POLY1305_SHA256`. |
| **RRAM Key/Config Writer** | `dabao-sdk/src/bao1x/hardware_rram/{rram.c, include/hardware/rram.h}` + `xous-core/libs/bao1x-hal/src/rram.rs` | Port I-cache-prewarmed `page_commands()` with hard address guards (`0x6006_0000..0x603D_A000`), no `RRC_CR` reads, `cache_flush()`, and readback verify. |
| **Sv32 MMU Key-Vault Sandbox** | `dabao-sdk/src/mmu/{bao_mmu.c, bao_keyvault.c, bao_mmu_stubs.S}` + `dabao-sdk/bao1x_mmu_keyvault.ld` | Port minimal Sv32 M/S-mode isolation (`ecall` trap gate) protecting `0x603D_9000–0x603D_9FFF`, SCE (`0x4002_0000`), and RRC (`0x4000_0000`). |
| **BIO Accelerator Loader** | `xous-core/libs/bao1x-hal/src/bio_hw.rs` | Use APB IMEM load + `SFR_CONFIG_CLOCKING_MODE = 3` + **IFRAM** DMA ring buffers (zero D-cache flushes) if offloading ChaCha20/GHASH/CRC to BIO cores. |

---

## 7. Verified Facts vs. Open Questions to Validate on Hardware

### Verified Facts (100% Grounded in Source/RTL)
1. SCE AES has **no hardware GHASH/GCM**; VexRiscv has **Zknd/Zkne only** (no `Zbkc` `clmul`).
2. SCE PKE supports **P-256, X25519, Ed25519, RSA**, works on Baochip-1x silicon (`dabao-sdk`), and **requires PLL1 reconfiguration** (`PLL1_Q = 0x2300`, `CGU_SEC[12]=0`, `FDPKE=0xFF`) because `boot1`'s PLL1 setting causes PKE failures.
3. Corigine UDC supports **USB 2.0 HS 512 B bulk**, has **EP0 + 4 IN / 4 OUT EPs**, requires **IFRAM** for all rings/buffers, and is only implemented in `xous-core` (`bao1x-hal` / `baremetal` / `boot1`).
4. Dabao exposes **SPIM2 (`PC0–PC3`)**; guaranteed SPI Master max clock is **25 MHz** (`Tclk ≥ 40 ns` at `PERCLK = 100 MHz`, `clkdiv = 2`).
5. RRAM is **4 MiB**, 32 B atomic write (no erase), **≤10k writes/word**, Key Slots (`0x603F_0000`) are **deprecated (HW bug)**, and writes must execute the command phase from I-cache with IRQs disabled.
6. Main SRAM is **2 MiB** (`SRAM0+SRAM1`) + **256 KiB IFRAM**; bare-metal leaves **~1.81–1.90 MiB SRAM & 3.48 MiB RRAM** (even with Sv32 MMU key-vault), vs Xous Dabao's **872 KiB app RRAM** and estimated **~1.45–1.65 MiB free SRAM**.

### Open Questions (Require Hardware / Empirical Validation)
1. **Exact `boot1` `COREUSER` lock state for bare-metal**: Verify in `bao1x-boot/boot1` whether `boot1` leaves `COREUSER_PROTECT = 0` when jumping to `BAREMETAL_START` (`0x6006_0000`), allowing bare-metal M-mode to lock `COREUSER` for RRAM Data Slots (`0x603E_0000`).
2. **Exact Xous Dabao free SRAM**: Run `test freemem` on Dabao running `cargo xtask dabao dabao-console` to confirm exact post-boot free SRAM bytes (our ~1.45–1.65 MiB figure is derived from loader/kernel/service code inspection, not live hardware telemetry).
3. **W5500 SPI Overclock Headroom**: Test whether `SPIM2` at `clkdiv = 1` (50 MHz, exceeding the 40 ns chip spec) is stable on Dabao jumper wires vs sticking strictly to `clkdiv = 2` (25 MHz).
4. **Corigine UDC Multi-Packet TRB Size**: Confirm on silicon whether setting `CRG_UDC_APP_BUF_LEN = 4096` (or chaining 8×512 B Normal TRBs per TD) achieves >15 MB/s over HS CDC-ACM/NCM without hitting Corigine UDC `odb_mem`/`idb_mem` FIFO limits.
5. **PKE P-256 Sign / X25519 Latency**: Measure exact wall-clock ms for `ecdsa_sign_hash(PKE_SECP256R1)` and `pke_x25519()` at `PLL1_Q = 0x2300` on real Dabao silicon.
