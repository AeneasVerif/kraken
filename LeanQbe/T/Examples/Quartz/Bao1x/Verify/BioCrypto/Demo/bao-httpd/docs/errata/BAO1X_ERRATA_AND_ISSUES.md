# Baochip-1x (`bao1x` / Dabao) Silicon Errata, Driver Workarounds, Upstream Issues & Remote-Flashing Safety Audit

> **Audit Scope & Provenance (`SA-11`)**
> Every hardware claim below is grounded directly in upstream RTL, official **BLEPs** (*Baochip Log of Errata Postings*, published 2026-12-26), source code, and GitHub issue trackers inspected on 2026-12-26:
> - **Official Silicon Errata (`BLEP-001`–`BLEP-007`)**: `baochip/baochip-1x` [PR #34](https://github.com/baochip/baochip-1x/pull/34) (merged), [PR #36](https://github.com/baochip/baochip-1x/pull/36) (open), [PR #21](https://github.com/baochip/baochip-1x/pull/21) (A1 metal mask ECO16), [Issue #28](https://github.com/baochip/baochip-1x/issues/28), and `/tmp/bao-bsp-recon/baochip-1x/docs/src/`.
> - **Xous Core & Bootchain**: `betrusted-io/xous-core` (`/tmp/bao-bsp-recon/xous-core`, commit `4effc60`) + GitHub issues/PRs.
> - **Bare-Metal C & Rust BSPs**: `ArmstrongSubero/dabao-sdk` (`/tmp/bao-bsp-recon/dabao-sdk`, commit `f01787b`), `tana_ash/baochip-bm-rs` (`/tmp/bao-bsp-recon/baochip-bm-rs`), `baochip/dabao`, `baochip/bio-sim`, `baochip/bio-loader`.
> - **Local Project Findings Cross-Referenced**: ``BSP_MATRIX.md``, ``TRANSPORT_AND_SECURITY.md``, ``BIO_TLS_SCHEDULER.md``, and ``bio_erratum_repro/README.md``.
>
> **Notation**: Verified facts are cited to exact files/lines/issues. Items requiring empirical verification on our live remote Dabao (`ravenna.andres.systems`) are explicitly marked **[OPEN CHECK]**.

---

## Executive Index: Official `BLEP-001` through `BLEP-007` (Published 2026-12-26)

On 2026-12-26, Baochip launched the official **Baochip Log of Errata Postings (BLEP)** in `baochip/baochip-1x` (`PR #34` & `PR #36`). Three of these BLEPs (`BLEP-005`, `BLEP-006`, `BLEP-007`) **directly impact `bao-httpd`'s cryptographic architecture**:

| BLEP | Title | Severity | Direct Impact on `bao-httpd` |
| :---: | :--- | :---: | :--- |
| **BLEP-001** | BIO Register Aliasing (BUG 1/2/3, `c.slli/srli/srai 20`, `fence`) | **P0** | Must run extended static scanner (`rs1 ∈ {16..20,30}`, `rs2 ∈ {20,30}`, `C-BUG2` compressed shift-20, BUG 3 multi-cycle FIFO, no `fence`) on every BIO binary. |
| **BLEP-002** | BDMA Filter Disable Bit (`SFR_CONFIG[6]` unconnected) | **P0** | Bit 7 (`DISABLE_FILTER_MEM`) disables **BOTH** memory & peripheral filters. Never set bit 7 — BIO bypasses CPU MMU and can brick RRAM! |
| **BLEP-003** | Missing Readback on BIO SFRs (`FILTER_BASE/BOUNDS`, `GUTTER`, `DBG_PAD*`) | **P1** | Write-only in silicon; reads return garbage/UB. Never read-modify-write or verify BIO filters via readback. |
| **BLEP-004** | A1 Metal-Mask Fixes vs A0 Errata (`ECO16a–e`) | **P0** | On **A0 (`-WA`)** silicon, `RRCCR[14:10]` allows bypassing all RRAM HW access controls; Key Slots (`0x603F_0000`) are broken on A0 & A1; ACRAM read-then-write bug on A0. Check `audit` stepping (`A0` vs `A1`). |
| **BLEP-005** | PKE Montgomery Multiplier (`mimm_sub`) Silent Wrong Result | **P0** | With `MIMMCR[8]=1` (`RSAMM`/`RSAME`), chosen operands trigger silent non-reduced wrong output (`t - (n mod 2^128)`) → **full RSA-CRT key recovery**! Safe only if `MIMMCR=0`, or avoid SCE PKE entirely. |
| **BLEP-006** | Non-Constant-Time Behavior in SCE PKE EC Engine | **P0** | **Official Baochip mitigation: *"Do not use the PKE block... Do not use the Daric-SDK C reference implementation drivers."* ** Modular add/sub/inv leak private key bits via timing. **Validates using our 0-jitter Open-RTL BIO / CT Rust crypto for TLS 1.3 `key-vault`!** |
| **BLEP-007** | SCE Hardware AES Engine Masking Is Inadequate | **P0** | SCE AES masking fails physical side-channel analysis (`zach.be`). **Official mitigation: Do not use SCE AES**; use VexRiscv `Zknd/Zkne` (chaffed) or BIO `ChaCha20-Poly1305`. |

---

## 1. P0 — Bricking, Data Loss, & Security-Critical Errata

### P0-1. Reading `RRC_CR` (`0x4000_0000`) Can Permanently Brick the Chip; `0x4000_00F0` Wipes All RRAM
- **Provenance**: `dabao-sdk/src/common/bao_base/include/bao/bao_forbidden.h:8-29, 71-79`, `dabao-sdk/src/bao1x/hardware_rram/rram.c:32, 135`, `xous-core/bao1x-boot/boot1/src/repl.rs:721-729`.
- **Root Cause & Behavior**:
  - The RRAM Controller (`RRC`) at `0x4000_0000` aliases every 4 KiB across **`0x4000_0000–0x4000_FFFF`**.
  - A **read** of `RRC_CR` (`0x4000_0000`) has empirically **bricked a Dabao board** in `dabao-sdk` bring-up by tripping an irreversible tamper/security state that causes `boot1` to refuse to boot.
  - Writing the self-destruct sequence at offset `0xF0` (`rram.self_destruct()`) **permanently erases the entire 4 MiB RRAM including `boot0` and `boot1`**, irrevocably bricking the chip.
- **Mandatory Mitigation**:
  1. **Never read `RRC_CR`** (no read-modify-write!). Always write full constants: `0xFC00` (normal + security bits) or `0xFC02` (write-command + security bits).
  2. Never map `0x4000_0000–0x4000_FFFF` into unprivileged S/U-mode (or Xous `httpd-tls`). Run an automated static address scanner (modeled on `dabao-sdk/tools/audit_addresses.py`) in CI/pre-flash on all firmware sources and ELF symbols.

### P0-2. RRAM `boot0`/`boot1`/OWC/ACL Bricking Traps, I-Cache Write Atomicity & `flip-link` Hazard
- **Provenance**: `baochip-1x/docs/src/rram.md:5-125`, `dabao-sdk/src/bao1x/hardware_rram/rram.c:8-20, 120-165`, `xous-core/libs/bao1x-hal/src/rram.rs:31-95, 193-229`, `baochip-bm-rs/bao1x-bm-hal/README.md:45-46`.
- **Root Cause & Failure Modes**:
  1. **Forbidden RRAM address ranges**:
     - `0x6000_0000–0x6005_FFFF` (`boot0` 128 KiB + `boot1` 256 KiB): overwriting `boot1` bricks USB/UF2 recovery (`boot0` is HW RO after CP sealing, except on ES chips).
     - `0x603D_A000–0x603D_FFFF` (256 One-Way Counters + 16 KiB ACL bank): **single-write / monotonic-only**. Errant writes lock revocations, enable `PARANOID_MODE`/`REQUIRE_PQ`, corrupt `BoardTypeCoding`/`AltBootCoding`/`BootWaitCoding`, or permanently lock data slots.
     - `0x6040_0000–0x6040_03FF` (IFR): factory trim/security fuses.
  2. **Last-address-touched RRAM commit bug**: The RRC commits its 32 B write buffer to **whichever RRAM address was touched most recently**! If an interrupt or an I-cache miss fetches code from RRAM (e.g., `boot0`/`boot1` or code space) between staging the 4×64-bit words and writing `0x5200` (LOAD) / `0x9528` (WRITE), **the write lands at the instruction-fetch address and corrupts firmware or bricks the chip**.
  3. **Endurance limit (`<= 10,000` writes/32 B word)**: Per-request HTTP logging or naive A/B 60 s counters destroy RRAM in minutes to 14 days (use the 64 KiB circular 1,024-slot ring in `TRANSPORT_AND_SECURITY.md` §4.3).
  4. **`flip-link` linker hazard (`baochip-bm-rs/README.md:45-46`)**: Never use `flip-link` on Baochip-1x; it can place stack/sections into security-sensitive RRAM regions and brick the chip.
- **Mandatory Mitigation**:
  - Hard-guard all RRAM writes to `0x6006_0000 <= addr < 0x603D_A000`.
  - Disable interrupts (`mstatus.MIE = 0`), pre-warm/execute the commit command sequence (`RRCCR=0xFC02`, `0x5200`, `0x9528`, `RRCCR=0xFC00`) **entirely from I-cache or SRAM** (zero RRAM fetches), flush both caches (`fence.i` + `.word 0x500F` + 4× `nop`), then readback-verify (retry up to 2×).

### P0-3. A0 vs A1 Silicon Stepping (`BLEP-004`, `baochip-1x#21`) & Deprecated Key Slots (`0x603F_0000`)
- **Provenance**: `baochip/baochip-1x` [PR #21](https://github.com/baochip/baochip-1x/pull/21) & `PR #36` (`blep/blep-004-2026.md`), `baochip-1x/docs/src/rram.md:44-49, 479, 514`.
- **Verified Silicon Facts**:
  1. **Deprecated Crypto Key Slots (`0x603F_0000–0x603F_FFFF`)**: **Broken in hardware on BOTH A0 and A1 (`ECO16a.2`)** — **DO NOT USE**. Use Crypto **Data Slots (`0x603E_0000–0x603E_FFFF`)** (2,048 × 32 B) or MMU-isolated user RRAM (`0x603D_9000–0x603D_9FFF`).
  2. **A0 (`-WA` suffix) RRAM Access Control Bypass (`ECO16a.1`)**: On A0 silicon, bits `[14:10]` of `RRCCR` allow software with RRC MMIO access to **completely disable all hardware RRAM access controls**; A1 (`-WB`/`-WD`) removes these override bits and makes bit 12 one-way.
  3. **A0 ACRAM Read-Then-Write Bug**: Reading then writing different ACRAM entries on A0 can produce improper access-control state.
- **Action**: Run `audit` in `boot1` on `ravenna.andres.systems` to log whether our Dabao is **`Stepping: A0`** (`-WA`) or **`Stepping: A1`** (`-WB`/`-WD`). Never expose `RRC` MMIO (`0x4000_0000`) to `httpd-tls` regardless of stepping.

### P0-4. UDMA SPIM `SPI_CMD_EOT(evt != 0)` Trips Irreversible RRC Tamper / OWC
- **Provenance**: `dabao-sdk/src/bao1x/hardware_spi/spi.c:14-19`, `dabao-sdk/src/bao1x/hardware_spi/include/hardware/spi.h:54-56`, `baochip-1x/docs/src/evc.md:11, 49-53, 179-189`, `TRANSPORT_AND_SECURITY.md` §3.1.
- **Root Cause**: The Event Controller (`EVC`, `0x4004_4000`) can route UDMA SPIM events (`RRC_EVSEL*` / `RRC_EVEN`) directly into RRC tamper / one-way counter actions. Setting `evt = 1` in `SPI_CMD_EOT(evt, cs_keep)` (`(9 << 28) | (cs_keep << 1) | evt`) can inadvertently trip irreversible security counters!
- **Mandatory Mitigation**: Always hardcode **`evt = 0`** in every UDMA SPIM `EOT` command (`SPI_CMD_EOT(0, cs_keep)`), and never enable `RRC_EVEN` or touch `0x4004_4000`.

### P0-5. SCE PKE Silicon Errata (`BLEP-005`, `BLEP-006`, Clock, `k=1`, Multiplier Cache, SCERAM Wipe)
- **Provenance**: `baochip/baochip-1x` `PR #36` (`blep/blep-005-2026.md`, `blep/blep-006-2026.md`), `dabao-sdk/src/bao1x/hardware_pke/{pke.c:103-271, pke_ecc.c:261-266}`, `dabao-sdk/src/bao1x/hardware_sign/ecdsa.c:6`, `xous-core/libs/bao1x-hal/src/clocks.rs:190`.
- **Six Compounding Bugs**:
  1. **`BLEP-006` — Non-Constant-Time ECC & Modular Ops (SECURITY-CRITICAL)**: Modular add/sub run conditional correction passes and modular inverse runs a data-dependent step count, leaking private scalar bits via timing. **Official Baochip guidance**: *"Do not use the PKE block. It is recommended to use formally verified, constant-time Rust crypto libraries for PKE operations. Do not use the Daric-SDK C reference implementation drivers, or derivatives thereof."*
  2. **`BLEP-005` — Montgomery Multiplier (`mimm_sub`) Silent Wrong Result**: With `MIMMCR[8] = 1` (4-MAC advance mode `0x103`, `0x100`, `0x101`), any Montgomery product $t > n$ where highest differing 64-bit word is word 2 and word 0 matches $n$ silently outputs $t - (n \bmod 2^{128})$ with no error flag. Chosen-input attackers can trigger this on demand, yielding **full RSA-CRT prime factorization** (`gcd(s^e - m, n)`). (Legacy `MIMMCR = 0x000` is unaffected.)
  3. **PKE Fails at `boot1` Default PLL1 Clock**: `boot1`/`clocks.rs:190` "cheeseballs" PLL1 to 1/4 of PLL0. Using PKE requires taking CPU off PLL, powering down PLL, setting `CGU_PLLQ` upper byte `0x2300`, re-locking PLL, clearing `CGU_SEC[12]` (PKE clock-skipping), and setting `CGU_FDPKE = 0xFF`.
  4. **SCERAM Full Wipe (`pke_sce_prepare()`)**: Issuing `SCE_RESETRAM = 0x5A`/`0xA5` **wipes all SCERAM**, silently zeroing any active SCE AES keys and destroying SCE SHA-256 `H`/`K` constants in `SEG_LKEY`!
  5. **Scalar `k = 1` Garbage (`pke_ecc.c:261-266`)**: Hardware returns garbage for `k = 1`; requires software guard.
  6. **Multiplier Cache Bug (`pke.c:261-271`) & `SCE_SUBCLKEN` Bit Order (`pke.c:195-196`)**: Requires dummy 6144-bit `RSAMM` before fast multiply; RTL `SCE_SUBCLKEN` bit order (`0=SDMA, 1=AES, 2=PKE, 3=HASH, 4=ALU`) disagrees with Daric docs.
- **Architectural Consequence for `bao-httpd`**: **Drop SCE PKE completely from `bao-httpd`'s production TLS 1.3 private-key path!** Use our 0-jitter constant-time Open-RTL BIO kernels (`X25519` / `Ed25519` / `P-256`) or formally verified constant-time Rust (`p256`/`ed25519-dalek`) inside `key-vault`. This simultaneously eliminates `BLEP-005`, `BLEP-006`, PLL1 clock surgery, and SCERAM-wipe races!

### P0-6. SCE Hardware AES Engine Masking Is Inadequate (`BLEP-007`)
- **Provenance**: `baochip/baochip-1x` `PR #36` (`blep/blep-007-2026.md`), `baochip-1x/docs/src/cryptographic-processor.md:1410-1431`, `xous-core/services/aes/src/lib.rs:57-66`.
- **Root Cause**: SCE AES (`0x4002_D000`) lacks AES-GCM/GHASH entirely AND its first-order hardware masking is cryptanalytically broken against physical side channels (Zach's write-up).
- **Mandatory Mitigation**: **Do not use SCE AES.** For TLS 1.3 records, prefer **`TLS_CHACHA20_POLY1305_SHA256`** (0-cycle jitter on BIO or constant-time VexRiscv RV32IM) and, if `TLS_AES_128_GCM_SHA256` is enabled, use VexRiscv **`Zknd/Zkne`** instructions (`xous-core/services/aes/src/zkn*.rs`) + constant-time software/BIO GHASH.

### P0-7. SCE TRNG Raw Bias, Disabled HW Health-Test & `bao1x-hal` Guardband Bug
- **Provenance**: `xous-core/libs/bao1x-hal/src/sce/trng.rs:43-44, 75-78, 158-174`, `xous-core/services/bao1x-hal-service/src/trng/baosec.rs:2-8`, `dabao-sdk/src/bao1x/hardware_trng/trng.c:48`.
- **Verified Bugs**:
  1. **Raw RO bias**: Raw TRNG output exhibits subtle process/lot biases (~>0.5 bit/bit entropy, previously as low as 1/64 bit/bit under suboptimal RO chain config); **never** use raw TRNG words directly as TLS nonces, ephemeral private keys, or session tickets.
  2. **HW health-test disabled in practice**: `dabao-sdk/trng.c:48` sets `TRNG_POSTPROC = 0xF821` (*"health test off"*) and `xous-core/bao1x-hal/trng.rs:130` sets only `PARITY_FILTER_EN` (leaving `HEALTHEST_EN = 0`) because biased raw RO samples trip/stall the hardware health test; `_Lfsr` and `_Aes` modes in `bao1x-hal` are unimplemented `todo!()`, and `POSTPROC_OPT_RESEED_ALWAYS` / `RESEED_AUTO` share an identical duplicate mask (`0b10`).
  3. **Newly spotted driver bug in `bao1x-hal/src/sce/trng.rs:170-173`**: The `RAW_GUARDBAND` loop reads **`utra::trng::SFR_SR`** instead of **`utra::trng::SFR_BUF`**, so it never actually pops/discards the 2 guardband words from the TRNG output buffer!
- **Mandatory Mitigation**: Always collect ≥512 bits (16+ words) of raw TRNG entropy, run lightweight software startup repetition/adaptive-proportion sanity checks (NIST SP 800-90B RCT/APT), and feed into a **ChaCha20-DRBG / HKDF-SHA256 CSPRNG** reseeded periodically. Fix the `SFR_SR` → `SFR_BUF` guardband read if reusing `bao1x-hal::sce::trng`.

### P0-8. BIO-BDMA Silicon Errata (`BLEP-001`, `BLEP-002`, `BLEP-003`, `baochip-1x#28`, `C-BUG2`, `priority_demux`)
- **Provenance**: `baochip/baochip-1x` `blep/blep-001-2026.md`, `blep/blep-002-2026.md`, `blep/blep-003-2026.md`, [Issue #28](https://github.com/baochip/baochip-1x/issues/28), `baochip/bio-sim` [PR #9/#14/#15](https://github.com/baochip/bio-sim/pull/15), `aimanmalib/bio-phantoms` (`ERRATA-MAP.md` — **confirmed on live Dabao silicon 2026-12-15**, 18/18 RTL matches!), `bio_bdma.sv`, `picorv32.v`, ``BIO_TLS_SCHEDULER.md`` §1.2 & §4, ``bio_erratum_repro/README.md``.
- **Complete Verified List**:
  1. **BUG 1 Extended (`LUI`/`AUIPC`/`JAL` `bits[19:15] ∈ {16..20, 30}`)**: Unconditional `decoded_rs1` extraction (`picorv32.v:938`) triggers:
     - `16..19`: spurious FIFO0–3 pop (data corruption / block).
     - **`20` (CRITICAL)**: spurious `quanta_rd`/`quanta_halt` — even with `qdiv = 0`, holds `mem_ready` high across fetch boundary (`bio_bdma.sv:1807`) and **silently skips `PC + 8` without trapping**; with `qdiv >= 0x20000`, **deadlocks permanently** at `PC + 4`!
     - **`30`**: spurious `stalling_for_event` whenever `event_mask (x27) != 0`.
  2. **BUG 2 + `C-BUG2` Compressed Shift-20**: Non-R/S/B 32-bit instructions with `bits[24:20] == 20` (or `30` when `x27 != 0`) AND **16-bit compressed shifts `c.slli`, `c.srli`, `c.srai` with `shamt == 20`** (`picorv32.v:1011,1047`) drive `raddr2 == 20` → spurious `quanta_halt`! Upstream `erratum_check.py` / `clang2rustasm.py` miss `C-BUG2` and extended `20/30`.
  3. **BUG 3 (Multi-Cycle FIFO Drain), FIFO Immediate Alias & `fence` Hazard**:
     - Multi-cycle ops reading a FIFO (`mul x5, x16, x6`, `lw x5, 20(x16)`) **silently drain extra FIFO entries** every cycle!
     - `addi x5, x16, 16` reads FIFO0 **without advancing** it (immediate `16` aliases `rs2`).
     - **`fence` instructions** have zero utility on BIO and trigger phantom FIFO/event/halt bugs — **strictly forbid `fence` in BIO code**.
  4. **`priority_demux` Silent Drop & `scc_ff` Event-Bit Hold (`bio_bdma.sv:1985-2032`)**: Multiple cores concurrently pushing/popping the same FIFO silently lose data on arbitration collision; simultaneous `set[i] && clr[i]` on an event bit holds ambiguously. Enforce strict SPSC FIFO ownership and 1-bit-per-directed-edge events.
  5. **`BLEP-002` — BIO DMA Filter Disable Bit**: `SFR_CONFIG` (`0x5012_4008`) bit 6 (`DISABLE_FILTER_PERI`) is disconnected; bit 7 (`DISABLE_FILTER_MEM`) disables **BOTH** memory and peripheral range filters! **Because BIO cores bypass the CPU Sv32 MMU (`dabao-sdk/bio.c:214`), NEVER set bit 7** — keep filters active and whitelist only designated IFRAM buffers!
  6. **`BLEP-003` — Write-Only BIO SFRs**: `SFR_MEM_GUTTER`, `SFR_PERI_GUTTER`, `SFR_DBG_PADOUT`, `SFR_DBG_PADOE`, `SFR_FILTER_BASE[0:3]`, `SFR_FILTER_BOUNDNS[0:3]` have no readback wiring and return UB/garbage on read.
- **Mandatory Mitigation**: Enforce ``bio_harness.py`` (`0 std`, `0 ext`, `0 C-BUG2`, `0 BUG3/fence`, `0 OOB`, `<= 4,096 B`) on every linked BIO image.

### P0-9. `boot1` Seals `COREUSER` Before Bare-Metal Entry; VexRiscv Has No PMP; Historical Xous Security Fixes
- **Provenance**: `xous-core/bao1x-boot/boot1/src/secboot.rs:8-25, 134-142`, `dabao-sdk/src/runtime/crt0.S:12`, `xous-core` [#980](https://github.com/betrusted-io/xous-core/pull/980), [#860](https://github.com/betrusted-io/xous-core/issues/860), [#951](https://github.com/betrusted-io/xous-core/pull/951), [#962](https://github.com/betrusted-io/xous-core/issues/962).
- **Verified Facts (Resolves Open Question #1 from `BSP_MATRIX.md`!)**:
  1. **`COREUSER` is ALREADY locked by `boot1` before jumping to `0x6006_0000`!** `boot1/src/secboot.rs:142` calls `seal_boot1_keys()` (`cu.set(); cu.protect(); cu.protect();`), locking `COREUSER` and inverting `mm_sense` **before** jumping to `BAREMETAL_START` (`0x6006_0000`). Consequently, bare-metal M-mode code **cannot reconfigure `COREUSER`** and **cannot read hardware-sealed RRAM Data Slots directly in M-mode** (access requires Sv32 virtual memory with the designated trusted ASID = 3!). Bare-metal key storage should therefore use Sv32-protected user RRAM (`0x603D_9000–0x603D_9FFF` per `dabao-sdk/bao_keyvault.c`) or run `key-vault` under ASID = 3.
  2. **No RISC-V PMP on VexRiscv**: Physical Memory Protection CSRs (`pmpcfg*`/`pmpaddr*`) do not exist. In bare-metal M-mode, `dabao-sdk` enables Sv32 page tables with `mstatus.MPRV = 1` so even M-mode loads/stores are trapped against touching bricking MMIO/RRAM addresses.
  3. **Xous Security Patches (verify commit level if running Xous)**: Ensure any Xous build includes `#980` (PTE takeover / page-aliasing fix), `#860` (loader R|W|X text pages), and `#951` (`boot1` `fix-ifr` patching missing `0x3A` write-protect byte at IFR `0x280`/`0x340`). Note also `#962`: booting any `dev`-key or third-party signed image permanently sets `DEVELOPER_MODE` OWC and erases factory sealed secrets (`sigcheck::erase_secrets`).

### P0-10. AORAM / BURAM Soft-Reset Corruption Erratum (`0x5030_0000` & `0x5030_2000`)
- **Provenance**: `baochip-1x/docs/src/system-control.md:35-39`, `xous-core/libs/bao1x-hal/src/buram.rs:13-21, 65-75`.
- **Root Cause**: The first 32 bytes of each AORAM bank (`0x5030_0000–0x5030_001F` and `0x5030_2000–0x5030_201F`) have a hardware chance of being zeroed/corrupted during soft resets or `VDD85D`/`VDD33` power cycles.
- **Mitigation**: Never store persistent reboot flags, panic breadcrumbs, or key material in `0x5030_0000..0x5030_0020` or `0x5030_2000..0x5030_2020`. Note also `system-control.md:16`: `AOBUREG` (`0x4006_5000`) is **cleared on system reset** and preserved only on interrupt wake-up.

---

## 2. P1 — Hardware Hang, USB, DMA, Cache & Clock Bugs

### P1-1. Corigine USB 2.0 High-Speed UDC (`0x5020_2000`) Errata & Silent Wedges
- **Provenance**: `dabao-sdk/third_party/tinyusb/src/portable/corigine/udc/{dcd_corigine_udc.c, dcd_corigine_udc.h}`, `xous-core/libs/bao1x-hal/src/usb/driver.rs`, `xous-core/bao1x-boot/boot1/src/main.rs:227-265, 407-411`, `xous-core` [#718](https://github.com/betrusted-io/xous-core/issues/718), [#919](https://github.com/betrusted-io/xous-core/issues/919), [#1017](https://github.com/betrusted-io/xous-core/issues/1017), [#1021](https://github.com/betrusted-io/xous-core/pull/1021), [#1030](https://github.com/betrusted-io/xous-core/issues/1030), [#1034](https://github.com/betrusted-io/xous-core/pull/1034), `baochip/dabao#3`.
- **Complete Verified Errata & Mandatory Driver Invariants**:
  1. **`EMS4000RSW` Hardware SE0 (`PC13`) Required for Disconnect/Re-Enumeration**: Clearing `USBCMD.RUN_STOP` does **not** drop `D+` on the wire! Firmware **must** drive `PC13` LOW (output) for 100–250 ms (min 2.5 ms in `repl.rs:153`, 200 ms in `dcd_corigine_udc.c:405`), then drive HIGH and return `PC13` to Input (internal pull-up exists, `baochip/dabao#3`). Skipping `glue::shutdown()` + SE0 before jumping to the next stage causes USB init to hang (`boot1/src/main.rs:408`).
  2. **Undocumented 18-Write PHY Magic Table + Double `SOFT_RESET` + 72-Word Dummy Read**: Before `SOFT_RESET` phase 1, you **must** write the 18 undocumented PHY registers (`0x5020_20FC..0x5020_2110`, `bao1x-hal/usb/driver.rs:1267`, `dcd_corigine_udc.c:320-356`), run Phase-1 `SOFT_RESET`, dummy-read 72 words (`288 B`), then run Phase-2 `SOFT_RESET` and issue initial `CMD_SET_ADDR(0)` + `STATUS_STAGE(IN, set_addr=1)`. Without the PHY table, `PORTSC` shows connected but **zero `SETUP` packets ever arrive**; with only one `SOFT_RESET`, the PHY stays indeterminate!
  3. **IFRAM-Only DMA Aperture**: Corigine DMA **cannot access Main SRAM (`0x6100_0000`)**. Every ERST, Event Ring, EPCX, Transfer Ring, and data buffer MUST live in `IFRAM0`/`IFRAM1` (`0x5000_0000–0x5003_FFFF`, identity-mapped under Xous).
  4. **Reversed Direction & `EPCX[pei - 2]` Indexing**: `DIR_IN = 0`, `DIR_OUT = 1`, `PEI = ep_num*2 + dir`, and `EPCX` array starts at `PEI = 2` (`epcx[pei - 2]`). `ConfigEp`/`StopEp`/`SetHalt`/`ClearHalt` take **one-hot `1 << pei`**, not raw `pei`.
  5. **Per-EP Scheduler Hang Triggers (`dcd_corigine_udc.c:1270-1435`)**:
     - **`MAX_BURST = 15`** (`dw1[15:8]`): Leaving `max_burst = 0` lets `EPRUNNING` read 1 while the scheduler silently emits **zero IN packets** and stops ACKing Bulk OUT after a few cycles!
     - **`TD_SIZE = 1`** (`dw2[21:18]`): Omitting `TD_SIZE = 1` stalls Bulk OUT doorbells without raising an error!
     - **`ISP = 0` & `DIR = 0` on Bulk `XFER_NORMAL` TRBs** (contrast: **`ISP = 1` REQUIRED on EP0 Data Stage TRBs** or short descriptor reads stall EP0!). Setting `ISP = 1` on Bulk OUT causes end-of-cycle scheduler stalls.
     - **Poll `EPENABLE & (1 << pei)`** (bounded 50 ms) after `CMD_CONFIG_EP`; on close, check `EPRUNNING` before `STOP_EP`, wait `EPRUNNING == 0`, **zero the entire EPCX entry**, then W1-to-disable `EPENABLE` (do NOT issue `RESET_EP`!).
     - **Re-arm `EVENTCONFIG |= SETUP`** after every `PORT_STATUS` event.
  6. **IRQ-Propagation Wedge (`USBSTS.EINT == 1 && IMAN.IP == 0`)**: Hardware occasionally stops pulsing the IRQ line to `IRQARRAY1` while continuing to post events to the Event Ring (`EV_PENDING == 0`). **Mandatory workaround**: poll `USBSTS & EINT` from the main event loop (`dcd_corigine_poll_pending_events()`) and invoke the ISR directly if set!
  7. **Silent Host-Probe / `ModemManager` Wedge (`dcd_corigine_udc.c:593-610`)**: Rapid open/close during post-disconnect re-enumeration (specifically Linux **`ModemManager`** auto-probing `/dev/ttyACM*`!) permanently wedges the Corigine PHY/controller with **zero firmware-visible status bits**. Recoverable only via full `dcd_corigine_reinit()` or chip reset — **MUST blacklist `ModemManager` on the host!**
  8. **>512 B TRB Clamping & `xous-core` CDC TX Bugs**:
     - Both `bao1x-hal` (`CRG_UDC_APP_BUF_LEN = 512`, `MAX_TRB_XFER_LEN = 1024`) and `dabao-sdk` (`dcd_corigine_udc.c:1393`) clamp per-TRB buffers to 512 B (1 in-flight packet/EP). Hardware TRBs support up to 262,143 B (`dw2[17:0]`, event residual 131,071 B) when given larger IFRAM1 buffers.
     - In `xous-core`, `#1017` caused **26–35% duplicated 512 B CDC TX packets**; fixed in `#1021`, **BUT open issue `#1030` reports intermittent character loss & console stalls introduced after `#1021`**, and open issue **`#919`** reports `usb_bao1x::serial_send()` stalling permanently under unthrottled TX (also affects CCID keepalive `#937`). Additionally `#1034` fixed endpoint writes clobbering the caller's USB IRQ mask.
  9. **Dabao 2-Layer HS Signal Integrity**: On marginal cables/hubs (`#718`), HS 480 Mbps can fail enumeration (`error -71`); `boot1` provides non-volatile `usb_speed full` (12 Mbps fallback, consumes OWC slot).

### P1-2. `boot1` UF2 Flashing, `alt-boot1`, & Bootchain Pitfalls
- **Provenance**: `xous-core/bao1x-boot/boot1/src/{main.rs:188-199, 359-368, 407-442, repl.rs:160-315, 456-491, secboot.rs:168-171}`, `xous-core` [#941](https://github.com/betrusted-io/xous-core/issues/941), [#938](https://github.com/betrusted-io/xous-core/issues/938), [#1011](https://github.com/betrusted-io/xous-core/issues/1011), `baochip/dabao#2`, `dabao-sdk/tools/serial_flash.py:269`.
- **Critical Pitfalls**:
  1. **`alt-boot1` Bricking Trap (`xous-core#941`)**: Never flash `bao1x-alt-boot1.uf2` or update `boot1` remotely! Copying application UF2s while `alt-boot1` is active overwrites `0x6002_0000–0x6005_FFFF` (`boot1`) and bricks the board (`device descriptor read/64, error -71`). Also per `baochip/dabao#2`, flashing a newer `boot1` onto a board with a very old `boot0` can permanently brick the board.
  2. **Serial `uf2` Command Protocol Divergence (`has-crc`!)**: `boot1` compiled with `--features uf2-spim` expects **`uf2 <base64> <crc32_hex>`** (2 args, `repl.rs:253-264`, detectable by sending `has-crc` → `"true"`), whereas builds without `uf2-spim` expect **`uf2 <base64>`** (1 arg, `repl.rs:163`). `dabao-sdk/tools/serial_flash.py:269` hardcodes 1-arg `uf2 {b64}`, which will fail with `"uf2 query malformed CRC"` on `uf2-spim` `boot1`!
  3. **USB Disconnect in `boot1` Exits Loop & Calls `boot()` → Potential `die_no_std()` Hang!**: In `boot1/src/main.rs:362-367`, if USB disconnects *after* entering `Configured` state, `boot1` breaks out of the REPL loop and calls `boot()` → `try_boot(or_die = true)`. If no validly signed image is at `0x6006_0000`, `try_boot(true)` calls **`die_no_std()` (infinite hang)**! Never leave `0x6006_0000` partially written or unsigned while disconnecting USB.
  4. **USB MSC Write Buffering & Signature Requirement**: When flashing via the `BAOCHIP` FAT32 virtual drive, OS page-cache reordering/buffering means you **must** run `sync` and wait until disk activity completes before issuing `boot`. Every image at `0x6006_0000` **must carry a valid Ed25519 signature block** (`+0x300` header, dev-key signed via `sign_and_uf2.py` or `cargo xtask`) or `boot1` rejects it!
  5. **Anti-Rollback (`ARB`) & `bootwait` OWC Wear**: `BootWaitCoding` is backed by a finite One-Way Counter (slot 80, 256-bit unary/incremental RRAM counter). Avoid needlessly toggling `bootwait` on every flash!
  6. **Dabao USB IFRAM Over-Reservation (`xous-core#1011`)**: Dabao reserves `CRG_IFRAM_PAGES = 23` (92 KiB) in `xous-core` instead of 5 pages (20 KiB) due to unmirrored `baosec` config changes (non-fatal, wastes 72 KiB of IFRAM1 under Xous).

### P1-3. VexRiscv D-Cache / I-Cache & Sv32 TLB Coherency
- **Provenance**: `baochip-1x/VexRiscv/GenCramSoC.scala:87-195`, `xous-core/libs/bao1x-hal/src/lib.rs:75-88`, `dabao-sdk/src/bao1x/hardware_rram/rram.c:41-52`.
- **Verified Hardware Behavior**:
  - **Cached regions**: RRAM (`0x6000_0000`) and Main SRAM (`0x6100_0000`) are cached by VexRiscv's 16 KiB 4-way I$ and 16 KiB 4-way D$.
  - **Uncached regions**: `0x4000_0000–0x5FFF_FFFF` (IFRAM0/1, SCE, UDMA, USB, BIO, SYSCTRL) and `0xA000_0000–0xFFFF_FFFF`.
  - **Custom VexRiscv D-Cache Flush Opcode**: Standard RV32 `fence.i` flushes I-cache only; VexRiscv requires the custom opcode **`.word 0x500F`** (`fence.i; .word 0x500F; nop; nop; nop; nop`) to flush/invalidate the D-cache!
  - **Failure Modes**:
    - Reading newly written RRAM without `.word 0x500F` returns stale cached data.
    - BIO `ext_addr` DMA into Main SRAM (`0x6100_0000`) is **not cache-coherent** with VexRiscv D-cache — put BIO DMA buffers in **IFRAM (`0x5000_0000–0x5003_FFFF`)** to eliminate all cache-coherency bugs and flush stalls!
    - Changing Sv32 page tables requires `sfence.vma` (VexRiscv `TlbSingleHitDiscipline`).

### P1-4. UDMA SPIM Hardware Quirks (`SADDR != 0`, Opcode `0xC`, 25 MHz Ceiling)
- **Provenance**: `baochip-bm-rs/bao1x-bm-hal/src/spim.rs:235-251`, `dabao-sdk/src/bao1x/hardware_spi/include/hardware/spi.h:52`, `baochip-1x/docs/src/ch01-00-electrical-specifications.md:258`, `baochip-1x/docs/src/spim.md:101-103`.
- **Verified Quirks**:
  1. **Completion Polling (`SADDR != 0`, NOT `CFG_EN`)**: Polling `REG_*_CFG.EN` for UDMA channel completion is unreliable in silicon; **always poll `REG_{RX,TX,CMD}_SADDR != 0`** (`bao1x-bm-hal/src/spim.rs:235-251`, `dabao-sdk/spi.c:74-76`).
  2. **Full-Duplex Opcode**: `SPI_CMD_FULL_DUPLEX` is **`0xC`** (NOT `0x8`, which is `RPT`).
  3. **IFRAM-Only & `< 64 KiB` Limit**: All CMD/TX/RX UDMA buffers must reside in `IFRAM0`/`IFRAM1` with memory `fence` before arming and after completion; max transfer size `< 65,536 B`.
  4. **Electrical Clock Ceiling (`25 MHz` max)**: `Tclk >= 40 ns` caps SPI SCLK at **25.0 MHz** (`clkdiv = 2` at `perclk = 100 MHz` or `24.75 MHz` at `perclk = 99 MHz`). Only **`SPIM1` (`PC7..PC12`, avoid `PC13`!)** and **`SPIM2` (`PC0..PC3` / `PB8..PB12`)** are bonded on WLCSP-71 Dabao.

### P1-5. Clocks, PLL, WFI, Watchdog (`WDT`) & Power Quirks
- **Provenance**: `baochip-1x/docs/src/clock-generation.md:117`, `xous-core/libs/bao1x-hal/src/{clocks.rs:185-205, wdt.rs:1-100}`, `xous-core/services/bao1x-hal-service/src/servers/susres.rs:208-226`, `xous-core/bao1x-boot/boot1/src/platform/bao1x/bao1x.rs:517-532`, `dabao-sdk/src/bao1x/hardware_wdt/wdt.c:15-65`, `xous-core` [#843](https://github.com/betrusted-io/xous-core/issues/843), [#1009](https://github.com/betrusted-io/xous-core/issues/1009).
- **Verified Quirks**:
  1. **Clock Cipher (`CGU_SEC` `clktop` skipping) Instability**: `clock-generation.md:117` explicitly warns *"It's not recommended to turn it on for `clktop` as instability has been observed in some settings."* Keep `clktop` clock skipping OFF in `bao-httpd`.
  2. **WFI `fclk_fd` Stuck-at-`/2` Quirk (`susres.rs:208-226`, `#843`)**: During WFI clock transitions, `set_clk_fd(0xFF..0x3F)` sticks at `/2` for BIO frequency scaling. For an always-on HTTPS server, **do not enter WFI frequency scaling or deep sleep** (see also open issue `#1009`: Dabao fails to reach expected deep-sleep power).
  3. **Watchdog (`WDT`, `0x4004_1000`, ARM CMSDK APB Watchdog)**:
     - **Clock**: Runs from **`PCLK = ACLK / 8 = 43.75 MHz`** (note `boot1` estimates 50 MHz). Max 32-bit reload ≈ **98 s**.
     - **Two-Timeout Reset**: First timeout sets `RAWINTSTAT[0]` (`WDOGINT`); **hardware reset (`WDOGRES`) fires ONLY on the SECOND expiration** (so `timeout_ms` load ⇒ hardware reset at **`2 × timeout_ms`**, max **~196 s**!).
     - **Magic Feed Value**: Write **`0x5A`** to `INTCLR` (`0x4004_100C`) after unlocking `LOCK` (`0x4004_1C00 = 0x1ACCE551`). **Any value other than `0x5A` is silently ignored by hardware!**
     - **CRITICAL FOR DABAO**: `boot1` only enables WDT under `#[cfg(feature = "oem-baosec-lite")]` when unplugged from USB (`bao1x.rs:517-532`). **On Dabao, WDT is DISABLED by default when `boot1` jumps to your firmware!** Your firmware MUST enable WDT itself immediately at entry!
  4. **RTC `CR_EN` Re-Write Reset (`system-control.md:123`)**: Writing `1` to `RTC_CR[0]` after the RTC is already enabled **resets the RTC counter to zero**! Check `RTC_CR[0] != 1` before enabling.
  5. **ADC Dummy Read Required (`boot1/src/repl.rs:1212`)**: Switching UDMA ADC input channels requires a throwaway dummy conversion before reading the valid sample.

### P1-6. Recently Discovered `bao1x-hal` Driver Bugs (Check Revision Before Reusing!)
- **`xous-core#1039` / `#1040`** *(fixed)*: `bio_hw.rs` masked Core 3 `SFR_EXTCLOCK_USE_EXTCLK` with hex **`0xb0111`** instead of binary **`0b0111`**, clobbering Core 1 & Core 2 extclk enables!
- **`xous-core#1018` / `#1025`** *(fixed)*: `bio::port_and_pin_to_bio_bit()` inverted Port B mapping (`15 - pin` backwards).
- **`xous-core#1019` / `#1029`** *(fixed)*: `bio_hw::load_code()` shifted ragged last-word bytes by bits instead of `8 * j`, corrupting BIO images whose length wasn't a multiple of 4 bytes.
- **`xous-core#927`** *(fixed)*: `bao1x-api` `DmaWindow` base/bounds are **page numbers, not byte addresses**.
- **`xous-core#1041`** *(open)*: Soundness bug — `bao1x_hal::iox::Iox::new` is a safe fn accepting arbitrary raw pointers.

---

## 3. P2 — Open Upstream Issues & Operational Risks (As of 2026-12-26)

| Repo & Issue/PR | State | Title / Summary | Impact on `bao-httpd` |
| :--- | :---: | :--- | :--- |
| **`baochip/baochip-1x#36`** | **OPEN** (PR) | `MOAR BLEPs!` (`BLEP-002`..`BLEP-007`) | **HIGH** — Formally discloses PKE non-CT (`BLEP-006`), PKE MIMM bug (`BLEP-005`), AES broken masking (`BLEP-007`), A0 RRAM ACL bypass (`BLEP-004`), BIO filter bit (`BLEP-002`), BIO write-only SFRs (`BLEP-003`). |
| **`baochip/baochip-1x#28`** | **OPEN** (ISS) | BIO phantom-register erratum on `rs1 = 20, 30` (`lui`/`auipc`) & `c.slli 20` | **HIGH** — Confirmed 18/18 on live Dabao silicon (`bio-phantoms`). Must use our extended scanner (`bio_harness.py`), not stock `erratum_check.py`. |
| **`betrusted-io/xous-core#1030`** | **OPEN** (ISS) | Bao1x USB CDC: intermittent console char loss & stalls after `#1021` | **HIGH (if using Xous `usb-bao1x`)** — Directly affects USB CDC reliability on Dabao! Strong reason to build our Day-1 framed transport on bare-metal direct Corigine TRBs with explicit `EINT` polling + CRC-16/COBS retry (`bao-frame`). |
| **`betrusted-io/xous-core#919`** | **OPEN** (ISS) | `usb_bao1x::serial_send()` stalls permanently under unthrottled TX | **HIGH (if using Xous)** — Unthrottled TX deadlocks USB service; use `SerialSendDataBlocking` / backpressure or bare-metal Corigine driver. |
| **`betrusted-io/xous-core#1011`** | **OPEN** (ISS) | Check reserved USB pages on Dabao | **LOW** — Wastes 72 KiB of IFRAM1 on Dabao under Xous; does not affect bare-metal custom IFRAM layout. |
| **`betrusted-io/xous-core#1009`** | **OPEN** (ISS) | Dabao might not be entering deep sleep | **NONE** — `bao-httpd` is always-on wall/USB-powered. |
| **`betrusted-io/xous-core#1041`** | **OPEN** (ISS) | Soundness: `bao1x_hal::iox::Iox::new` safe fn accepts any raw pointer | **LOW** — Wrap raw peripheral constructors in `unsafe` in our crate. |
| **`betrusted-io/xous-core#937`** | **OPEN** (PR) | `usb-bao1x` CCID OpenPGP (notes unresolved Bulk OUT/IN keepalive timeout on Corigine!) | **MEDIUM** — Watch for back-to-back Bulk OUT + Bulk IN stalls during Phase-1/2 `CDC-ECM`/`CDC-NCM` bring-up; verify `dcd_corigine_poll_pending_events()` eliminates it. |
| **`baochip/bio-loader#1`** | **OPEN** (PR) | Fix CLI packaging, console reads & upload ACKs | **LOW** — Only relevant if using Xous `bio-loader` over console. |
| **`baochip/dabao#4/#5/#6`** | **OPEN** (ISS) | KiCad footprints / HW Design Manual / DRC version | **NONE** — PCB EDA docs only. |
| **`tana_ash/baochip-bm-rs`** | 0 open | Bare-metal Rust HAL (GPIO/UART/I2C/SPIM/Timer only; no USB, no SCE, no MMU) | **MEDIUM** — Good SPIM reference (`SADDR != 0`), but lacks Corigine USB, SCE, RRAM, and Sv32 MMU. |
| **`betrusted-io/xous-core#941`** | *Closed* | `ALTBOOT` mistake → permanent brick | **CRITICAL LESSON** — Never touch `alt-boot1` or `boot1` updates remotely! |
| **`betrusted-io/xous-core#938`** | *Closed* | Factory Dabao ships with `bootwait = Enable` | **CRITICAL ENABLER** — Foundation of our zero-touch remote recovery architecture! |
| **`betrusted-io/xous-core#946`** | *Closed* | USB console input path can deadlock all Xous user servers | **MEDIUM** — Verify Xous build includes fix if ever using Xous console. |

---

## 4. Remote Recovery Architecture & Pre-Flight Flashing Checklist for Live Dabao (`ravenna.andres.systems`)

> [!CAUTION]
> **THE REMOTE-BOARD REALITY**: Our live Dabao sits on **`ravenna.andres.systems`** with **NO human finger to hold the physical `PROG` or `RESET` buttons**! A single firmware hang *with `bootwait` disabled* — or a single bad RRAM/RRC access — permanently disconnects or bricks the board until physical intervention (or forever).

### 4.1 Verified Remote Recovery Mechanisms (Grounded in `boot0` & `boot1` Source)

We audited `boot0/src/main.rs`, `boot1/src/main.rs`, `boot1/src/repl.rs`, `boot1/src/secboot.rs`, `bao1x-hal/src/wdt.rs`, `bao1x-hal/src/buram.rs`, and `apps-dabao/dabao-console/src/cmds/`. Here is the exact hardware truth:

1. **Mechanism 1 — `BootWaitCoding == Enable` (THE GOLDEN SAFETY NET!)**:
   - Verified in `boot1/src/main.rs:188-199` and `xous-core#938`:
     ```rust
     if bu.get_flags().warm_boot() || (boot_wait == BootWaitCoding::Disable && current_key.is_none()) {
         try_boot(false, &mut csprng);
     }
     ```
   - Dabao ships from the factory with **`BootWaitCoding == Enable`**!
   - When `bootwait == Enable` and `warm_boot == 0`, **EVERY reset (WDT timeout, `SFR_RCURST0 = 0x55AA`, USB port power cycle) AUTOMATICALLY STOPS IN `boot1` UF2 + USB CDC REPL MODE — NO `PROG` BUTTON NEEDED!**
   - From `boot1` USB CDC REPL (`/dev/ttyACM*`), you flash UF2s (via `BAOCHIP` USB MSC OR `uf2` REPL command) and launch firmware remotely simply by sending **`boot\r\n`**!
   - **CATASTROPHIC RULE**: **NEVER run `bootwait disable`, `bootwait toggle`, or `serial_flash.py --persistent` on `ravenna.andres.systems`!** If `bootwait` becomes `Disable` and your firmware hangs, even a WDT reset or USB power cycle will boot straight back into the hung firmware in an infinite loop with no finger to hold `PROG`!

2. **Mechanism 2 — Mandatory Entry-Point Hardware Watchdog (`WDT`) Fail-Safe**:
   - Because `boot1` does **NOT** arm WDT on Dabao (`bao1x.rs:517`), **the VERY FIRST instructions of our bare-metal `rust_entry()` — BEFORE initializing clocks, PLLs, MMU, USB, BIO, or `smoltcp` — MUST arm the hardware WDT (`0x4004_1000`)** with a conservative timeout (e.g., `load = 43_750_000 * 15` → **30 s hard hardware reset** via 2× expiration, unlocked via `0x4004_1C00 = 0x1ACCE551`, `CONTROL = 0b11`, fed by writing `0x5A` to `0x4004_100C` ONLY from the healthy main event loop, NEVER from an ISR!).
   - **Result**: Even if our firmware panics, infinite-loops, faults in Sv32 setup, or deadlocks inside Corigine USB init, **within 30 seconds the WDT asserts `WDOGRES` → hardware reset → `boot0` → `boot1` (`bootwait == Enable`) → Dabao re-appears in `boot1` recovery mode on `ravenna.andres.systems` automatically!**
   - Also install a panic/trap handler (`mtvec`) that immediately clears `warm_boot`, runs `SE0` LOW (200 ms), and triggers `SFR_RCURST0 = 0x55AA` (`0x4004_0080`) for instant (<1 s) recovery on panic/exception!

3. **Mechanism 3 — Explicit Software Reboot-to-`boot1` Control Command**:
   - **WARNING — Stock Xous `dabao-console` Trap**: We verified `xous-core/apps-dabao/dabao-console/src/cmds/` has **NO `reboot` command**! If you flash/boot stock `dabao-console` remotely without host-side USB port power switching (`uhubctl`), you will have **no software way to return to `boot1`**!
   - Every firmware image we ever flash to `ravenna.andres.systems` (both bare-metal `bao-httpd` AND any custom Xous build) **MUST** expose a verified remote reboot-to-`boot1` command (e.g., over USB CDC control/escape sequence or dedicated HTTP/admin endpoint when in dev mode) that:
     1. Halts Corigine UDC & drives `PC13` (`SE0`) LOW for 200 ms (`dcd_corigine_teardown()`),
     2. Ensures BURAM `warm_boot` flag is `0`,
     3. Writes **`0x55AA` to `SFR_RCURST0` (`0x4004_0080`)**.

4. **Mechanism 4 — RAM-Only Boot Reality & Optional Stage-1.5 SRAM Loader**:
   - **Verified Fact**: Stock `boot1` does **NOT** support booting from RAM. Both MSC UF2 (`handlers.rs:249-263`) and serial `uf2` (`repl.rs:170-185`) reject all addresses `< 0x6006_0000` (cannot write to `SRAM0` `0x6100_0000`), and `boot` runs `validate_image(BOOT1_TO_LOADER_OR_BAREMETAL)` directly on RRAM `0x6006_0000`.
   - **High-Leverage Remote Pattern (Recommended for Rapid Bring-Up!)**: Flash a tiny (~16 KiB), rock-solid, **WDT-armed Stage-1.5 SRAM Bootloader** once to `0x6006_0000` (signed with dev key). It enumerates USB CDC-ACM, accepts a raw `.bin` + CRC-32 into `SRAM0` (`0x6100_0000`), flushes caches (`fence.i; .word 0x500F`), arms WDT (15–30 s), and jumps to `0x6100_0000`.
     - **Benefits**: **0 RRAM wear** per dev cycle, **10× faster** iteration (~0.5 s upload), and any crash/hang auto-recovers via WDT straight back to `boot1`!

5. **Mechanism 5 — Host-Side USB Power Cycling & Hardware UART (`[OPEN CHECK]` on `ravenna.andres.systems`)**:
   - Before flashing anything, check on `ravenna.andres.systems`:
     - Does `uhubctl` show a power-switchable USB hub port feeding the Dabao? (If YES, `uhubctl -a cycle` gives hard physical power-cycle recovery back to `boot1` even if firmware forgot WDT!)
     - Is a USB-UART adapter attached to Dabao `PB13`/`PB14` (1,000,000-8-N-1, `boot0`/`boot1` console) or DTR-to-RESET (`serial_flash.py --icsp`)?

---

### 4.2 Actionable Pre-Flight Checklist — DO / DO NOT Before Flashing a Single UF2 Byte

#### Phase 0: Host Environment Hardening on `ravenna.andres.systems` (BEFORE Touching Dabao)
- [ ] **DO** install a `udev` rule to **block `ModemManager`** from probing Dabao CDC ports (prevents Corigine silent PHY wedge `dcd_corigine_udc.c:596`!):
  ```udev
  # /etc/udev/rules.d/99-baochip-no-mm.rules
  ATTRS{idVendor}=="1d50", ATTRS{idProduct}=="6196", ENV{ID_MM_DEVICE_IGNORE}="1"
  ATTRS{idVendor}=="1209", ATTRS{idProduct}=="01b0", ENV{ID_MM_DEVICE_IGNORE}="1"
  ATTRS{idVendor}=="1209", ATTRS{idProduct}=="01b1", ENV{ID_MM_DEVICE_IGNORE}="1"
  ```
  Reload with `sudo udevadm control --reload-rules && sudo udevadm trigger`.
- [ ] **DO** probe `lsusb -t` and `uhubctl` (read-only) to determine whether the Dabao's USB port supports host power-cycling (`[OPEN CHECK]`).
- [ ] **DO** verify what is currently enumerated (`lsusb` for `1d50:6196`, `/dev/ttyACM*`, `/dev/disk/by-label/BAOCHIP`).

#### Phase 1: Non-Destructive `boot1` Reconnaissance (Read-Only Commands)
- [ ] **DO** open the `boot1` USB CDC REPL (`/dev/ttyACM*`) and run **ONLY read-only diagnostic commands first**:
  1. `bootwait check` — **ABORT if NOT `Enable`!** (If currently `Disable`, run `bootwait enable` ONCE and verify before proceeding!)
  2. `audit` — **Save the complete output** to disk! Record:
     - `Stepping` (`A0` vs `A1` — determines `BLEP-004` exposure)
     - `Semver` (`boot1` version)
     - `boot0 partition` & `boot1 partition` SHA-512 hashes (baseline integrity proof!)
     - `Revocations` & `Paranoid mode` & `Developer mode` status
  3. `altboot` (no args) — verify `PrimaryPartition`.
  4. `boardtype` (no args) — verify `Dabao`.
  5. `usb_speed` (no args) — record `High` vs `Full`.
  6. `has-crc` — record whether this `boot1` expects 2-arg `uf2 <b64> <crc32>` (`true`) or 1-arg `uf2 <b64>` (unrecognized command).

#### Phase 2: Binary & UF2 Static Safety Gates (Mandatory on EVERY Build Before Upload)
- [ ] **DO** run an automated forbidden-address audit (like `dabao-sdk/tools/audit_addresses.py`) verifying zero unintended references to:
  - `0x4000_0000–0x4000_FFFF` (RRC — **zero reads of `RRC_CR`**, zero writes to `0xF0`!)
  - `0x6000_0000–0x6005_FFFF` (`boot0`/`boot1`)
  - `0x603D_A000–0x6040_03FF` (OWC / ACL / Data Slots / deprecated Key Slots / IFR)
  - `0x4004_4000` (EVC)
- [ ] **DO** verify the UF2 file before flashing:
  - Every UF2 block has family ID `0xA7D76373`, non-overlapping addresses, strictly within **`0x6006_0000 <= addr < 0x603D_A000`** (and for Day-1 bring-up, keep strictly `< 0x6016_0000`).
  - Valid Ed25519 dev-key signature header at `0x6006_0000` (remember: first dev-signed boot sets `DEVELOPER_MODE` OWC and erases factory secrets).
  - Linker script does **NOT** use `flip-link`!
- [ ] **DO** verify EVERY firmware image includes:
  1. **Immediate entry-point WDT enable** (`0x4004_1000`, 15–30 s load → 30–60 s hard reset, fed ONLY in main loop with `0x5A`).
  2. **Trap/panic handler** that tears down USB (`PC13` SE0 LOW 200 ms), clears `warm_boot`, and writes `SFR_RCURST0 = 0x55AA`.
  3. **Explicit software reboot-to-`boot1` command** reachable from the host.
  4. **BIO errata gate** (`bio_harness.py`: 0 std, 0 ext `rs1 ∈ {16..20,30}`, 0 `C-BUG2` compressed shift-20, 0 BUG 3/`fence`, 0 OOB, `<= 4,096 B`, `SFR_CONFIG[7] == 0` filters enabled).
  5. **Zero SCE PKE (`BLEP-005`/`006`) and zero SCE AES (`BLEP-007`)** in TLS private-key/record paths.

#### Phase 3: Flashing & Boot Execution Protocol
- [ ] **DO** flash via **`boot1` serial `uf2` command** (preferable to USB MSC because every 512 B block is ACKed with address/length/CRC and verified before advancing) OR via USB MSC followed by **`sync` + wait ≥2 s** before booting.
- [ ] **DO** re-run `audit` **AFTER writing blocks and BEFORE sending `boot`** — verify `boot0 partition` and `boot1 partition` SHA-512 hashes are **byte-for-byte identical** to Phase 1! (If either changed, **STOP IMMEDIATELY** — do NOT reset or power-cycle while `boot1` is still alive!)
- [ ] **DO** test a **Stage-0 "WDT Canary" UF2 first** (~8 KiB): initializes `PC13` SE0 + Corigine USB CDC, prints `"CANARY ALIVE"`, arms 15 s WDT, waits for `"reboot"` command (or lets WDT expire on `"hang"` test command!), and proves **end-to-end automated remote return to `boot1` recovery mode** before flashing `bao-httpd`!

#### Absolute "DO NOT" List (Zero Exceptions on Remote Dabao)
- ❌ **DO NOT** run `bootwait disable`, `bootwait toggle`, or `serial_flash.py --persistent`.
- ❌ **DO NOT** flash `bao1x-alt-boot1.uf2`, `boot-updater`, or any UF2 touching `< 0x6006_0000` or `>= 0x603D_A000`.
- ❌ **DO NOT** run `lockdown`, `paranoid enable`, `require-pq confirm`, `altboot toggle`, `self_destruct`, or `boardtype` changes.
- ❌ **DO NOT** read `RRC_CR` (`0x4000_0000`) or write `0x4000_00F0`.
- ❌ **DO NOT** set `evt = 1` in `SPI_CMD_EOT`.
- ❌ **DO NOT** set `SFR_CONFIG[7] = 1` (`DISABLE_FILTER_MEM`) on BIO-BDMA.
- ❌ **DO NOT** boot stock Xous `dabao-console` without first confirming `uhubctl` power-cycling works (stock `dabao-console` has NO `reboot` command!).
- ❌ **DO NOT** disconnect/unbind USB while in `boot1` after flashing an unsigned/partial image (`boot1` breaks out of REPL on USB disconnect and halts in `die_no_std()`).
