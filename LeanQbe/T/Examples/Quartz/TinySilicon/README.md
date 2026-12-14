# TinySilicon — Formally Verified Open-Silicon RISC-V MCUs (`Quartz` + `Kraken`)

Co-located Tier-0 (`<= std3`) Quartz RTL, formal ISA/safety/trace-refinement proofs, PDK cell
libraries (`ihp-sg13g2`, `ihp-sg13cmos5l`, `gf180mcuD`), Verilog-2001/ICG emitters, and
portable dual-PDK synthesis, verification, silicon-risk, and Stage-C physical signoff tooling for
open-silicon Tiny Tapeout microcontrollers (`SafeGuard`, `TV0Bio` v2/v3, and **`TV0Bio-Harvard`**).

## Directory Layout

- `Emit/` — Verified Verilog-2001 (`Verilog2001.lean`) and PDK-parameterized ICG
  (`Verilog2001Icg.lean`) emitters.
- `Pdk/` — Formal standard-cell libraries (`StdCellsIhpSg13g2.lean`, `StdCellsGf180.lean`;
  excluding unmodeled tristate and async-reset latch cells explicitly).
- `Ip/SafeGuard.lean` — Standalone dead-time PWM & window watchdog IP.
- `Tv0Bio/` — v2 `RV32EC + BIO-Light` SoC, Kraken refinement, peripherals, WFE ICG, and ablations.
- `Tv0BioV3/` — v3 `RV32EMC + Zbb + Quad-SPI + WFE + Ascon-128a` SoC and trace bridge.
- `Tv0BioHarvard/` — Flagship **`TV0Bio-Harvard`** (`tt_um_tv0bio_harvard`) `4×2` Tiny Tapeout
  dual-PDK (`ihp-sg13g2` / `ihp-sg13cmos5l`) MCU (`RV32EMC + Zcb + Zba/Zbb/Zbs/Zbkb/Zbkc + Zicond +
  Zifencei + BIO-Light + BIO-9..11/EXTI`, 2-stage overlapped IF/EX + `18`-FF fetch buffer + BTFNT +
  `8`-cycle Core-shared `M8Slim` + `1 KB` single-port foundry SRAM split into `512 B` `4×128 B`
  I-Cache/I-TCM w/ Prefetch-on-Miss + `512 B` D-TCM, Quad-SPI Flash XIP + `.rodata` + PSRAM posted
  stores + glitch-free registered `cs0/1/2ActQ` & `sckOutQ` + Raw SPI Modes 0–3 w/ `rawCsHold` &
  8/16/32b width + `rxLate` on CPHA=0, `10b ΣΔ-DAC`/PWM + Mode-1 `1b ΣΔ` `AdcAssist`, UART w/
  `rxPrev` edge start, vectored M-mode IRQ, 3-FF async reset sync + `bootReady` settle guard +
  `bootPort=00` idle-CS# `uio[7:6]` BIO unlock, WFE/PAT sleep gating w/ `edgeSrcUio` & `qwait`
  `WAIT_UIO_HIGH` behind `sg13g2_lgcp_1`/`sg13cmos5l_lgcp_1`, sticky WDT/SafeGuard warm reset
  preserving `ioLock`/`wdtLock`/`bootPort`/`CSR 0x7C0`).
  - `SramModel.lean` — Foundry `RM_IHPSG13_1P_256x32_c2_bm_bist` behavioral model & coupled run.
  - `SpecHarvard.lean`, `RvcZcbDecomp.lean`, `FastMulDiv.lean`, `FastMulDivSlim.lean`,
    `FastMulDivProofs.lean`, `FastMulDivBridge.lean` — ISA spec, `Zcb` decompressor, constant-time
    `32`-cyc (`qFastMulDiv32Slim`) and `8`-cyc (`qFastMulDiv8Slim`) multiplier/divider/CLMUL units.
  - `CoreHarvard.lean`, `CoreHarvardAluProofs.lean`, `CoreHarvardMirror.lean`,
    `CoreHarvardRefinement.lean`, `KrakenHarvardSpecBridge.lean`, `KrakenHarvardRefinement.lean`
    — End-to-end refinement from shipped Quartz RTL (`qRvcZcbDecomp` + `qTv0CoreHarvardShared` +
    `qFastMulDiv8SlimPre`/`Post`) directly to `Kraken.RISCV.byteStep1 .rv32imcbkc` + all 11 `Zcb`
    opcodes + `CSR*`/`ECALL`/`MRET`/`EBREAK`/`WFI`.
  - `ICacheHarvard.lean`, `QspiHarvard.lean`, `PeriphsHarvard.lean`, `MixedSigHarvard.lean`,
    `WfePatAon.lean`, `SocHarvard.lean`, `SocHarvardTraceBridge.lean` — Pass-5D hardened
    **`1,264`-FF** (`171` AON + `1,093` gated, `bankLayout? := some (0, 1093)`) SoC landed in
    Wave M1b (`e78a987bb` / `43f7c4e91`, Lean 4.38.0), safety theorems (T1–T4: `rst_n`/`ena` hi-Z
    release, Flash RO in straps `00`/`11`, 3-way CS# mutex + `PRE_CS`/`DESEL`/`t_CSH` glitch-free
    framing, SRAM `A_DLY=1'b1` pin invariants, WDT warm reset), and silicon trace bridge.
- `Verify/ZeroGapBuilder.lean` — Bijective `RMap` builder for Zero-Gap post-P&R equivalence.
- [tools/README.md](tools/README.md) — Portable dual-PDK synthesis, verification, Stage-C physical
  signoff, and silicon-risk tooling (Wave M1c):
  - `tools/synth/` — Dual-PDK `sop_amap_N8` synthesizer ([synth_p5d_dual_pdk.py](tools/synth/synth_p5d_dual_pdk.py)),
    CEC-preserving netlist optimizer ([p0_netlist_opt_wave2.py](tools/synth/p0_netlist_opt_wave2.py)),
    and SRAM blackbox header ([tv0bio_harvard_sram_bb.v](tools/synth/tv0bio_harvard_sram_bb.v)).
  - `tools/signoff/` — Portable Stage-C signoff runners for `TTIHP27a` `ihp-sg13cmos5l` 4-Metal
    ([signoff_ttihp27a_cmos5l.py](tools/signoff/signoff_ttihp27a_cmos5l.py), `--hold-uncert 0.20`,
    `--slow-ns 20.0`) and `ihp-sg13g2` 5-Metal ([stagec_signoff_sg13g2.py](tools/signoff/stagec_signoff_sg13g2.py),
    `--hold-uncert 0.25`, `--slow-ns 20.0`, `timeout=7200` GLS, `TopMetal2 == 0`), 4-regime PDN
    IR/EM audit ([run_pdn_ir_audit_w5.py](tools/signoff/run_pdn_ir_audit_w5.py)), clamped DRT TCLs,
    PDN config, and split-OCV 20 ns SDCs.
  - `tools/verify/` — Wave-3 passing Pass-5D 6-scenario verification suite
    ([gen_pass5d_fw.py](tools/verify/gen_pass5d_fw.py), [tb_pass5d_verify.sv](tools/verify/tb_pass5d_verify.sv),
    [run_pass5d_all.sh](tools/verify/run_pass5d_all.sh)), Pass-5BC hardened BIO-PIO/EXTI suite
    ([gen_biopio_hard_fw.py](tools/verify/gen_biopio_hard_fw.py), [tb_biopio_exti_hard.sv](tools/verify/tb_biopio_exti_hard.sv)),
    and unified 3-corner MTM `$sdf_annotate` GLS orchestrator ([unified_gls_driver.py](tools/verify/unified_gls_driver.py),
    [patch_sram_tacc.py](tools/verify/patch_sram_tacc.py), [sanitize_sdf_for_iverilog_v2.py](tools/verify/sanitize_sdf_for_iverilog_v2.py)).
  - `tools/reports/` — Compact Silicon-Risk `S1–S5` engineering digest
    ([silicon_risk_s1_s5_summary.md](tools/reports/silicon_risk_s1_s5_summary.md)) and Pass-5D /
    Dual-PDK Stage-C signoff summary ([pass5d_dual_pdk_signoff_summary.md](tools/reports/pass5d_dual_pdk_signoff_summary.md)).
  - Top-level legacy v2/v3/Harvard firmware generators (`gen_firmware*.py`), testbenches
    (`tb_tv0bio*.sv`), 3-corner MTM `$sdf_annotate` GLS runner (`run_3corner_sdf_gls.sh`),
    boundary-fed PDN/IR/EM audit (`run_pdn_ir_audit.py`), and signoff/DRC scripts.
- `tier1/TinySilicon/` — Live Tier-1 Zero-Gap post-P&R certificates backed by verified x86-64
  `Tier1.Host.CecX64` (`cecProc`: structural FRAIGing + Kissat; zero external SAT solvers).

## Historical Pass-0 Official Tiny Tapeout `4×2` IHP SG13G2 Baseline (`tt_um_tv0bio_harvard`, `1,177` FFs)

> **Baseline Note:** The physical/formal signoff metrics below document the historical **Pass-0**
> (`1,177`-FF `ihp-sg13g2`) baseline prior to Pass-1..5D architectural upgrades. The current
> Pass-5D hardened tapeout RTL landed in Wave M1b (`e78a987bb` / `43f7c4e91`, Lean 4.38.0) is
> **`1,264` Pure-FFs (`171` AON + `1,093` gated, `0` latches)** targeting dual-PDK **`TTIHP27a`
> (`ihp-sg13cmos5l`, 4-metal)** and **`ihp-sg13g2` (5-metal)**; see
> [pass5d_dual_pdk_signoff_summary.md](tools/reports/pass5d_dual_pdk_signoff_summary.md) for the
> Pass-5D specification and Stage-C gate matrix (final dual-PDK `1,264`-FF Stage-C & Tier-1
> `ZeroGapCert` hashes will replace the historical Pass-0 table once Stage-C closes).

- **Floorplan & Official TT Precheck (`tt_block_4x2_pgvdd.def`):** `854.40 × 313.74 µm` die,
  `81` rows (`207,565.55 µm²` usable core around `u_sram @ [433.92, 189.00]`, `W=1.44 µm` halo),
  `0/43` signal pin mismatches, `13 × VPWR` + `13 × VGND` full-height `2.2 µm` `TopMetal1`
  stripes (`y = 0..313.74 µm`), `6 × Metal5` SRAM stripes, `BOUNDARY/LAYER/CELL NAME PASS`,
  `0` `TopMetal2` shapes (GDS & DEF), `prBoundary` present.
- **Physical Closure (`signoff_incgpl`):** `PDN = 0`, `DRT = 0`, `KLayout non-SRAM DRC = 0`
  (`2,148` total inside foundry SRAM macro), `Magic GDS DRC outside u_sram = 0`,
  `KLayout XOR = 0`, `Netgen LVS = 0`, `Antenna = 0`, `703.7 mm` routed wirelength, `121,596`
  vias, `91.04%` stdcell util (`317 × decap_8` + `260 × decap_4` = `5,913 µm²` / `~22.4 pF`).
- **Post-PnR SPEF STA (Split-OCV `±10%` clk, `-10%/+5%` data, `0.35 ns` hold / `0.25 ns` setup):**
  - `Typ (1.20 V, 25 °C)`: `76.1 MHz` R2R (`13.14 ns`), hold `+0.111 ns`, `0` MPW violations.
  - `Slow (1.08 V, 125 °C)`: `47.9 MHz` R2R (`20.88 ns`), hold `+0.370 ns`, `0` MPW violations.
  - `Fast (1.32 V, -40 °C)`: `115.4 MHz` R2R (`8.66 ns`), `1` hold path at `-32.3 ps` under
    `0.35 ns` uncertainty + `±10%` OCV (`> +450 ps` physical hold margin).
- **Boundary-Fed PDN / IR / EM Audit (`y = 0.5 / 313.24 µm` sources only):**
  - Typ (`9.14 mW`): `VPWR 1.43 mV (0.12%)`, `VGND 2.24 mV (0.19%)`, max EM `0.471 mA`.
  - Slow peak burst (`1.08 V, 10.5 mW`): `VPWR 2.57 mV (0.24%)`, `VGND 3.98 mV (0.37%)`
    (`0.61%` combined drop), max EM `0.634 mA`.
- **3-Corner MTM `$sdf_annotate` Post-P&R GLS (uninitialized `'x` foundry SRAM):**
  - `Slow (21.5 ns, SRAM 5.44 ns)`, `Typ (16.0 ns, SRAM 3.25 ns)`, `Fast (12.0 ns, SRAM 1.84 ns)`:
    **ALL PASS (`0` errors)** across 32-phase `RST360` (`128/128`), full Stages 1–11 + WDT
    warm-reset recovery (`71,641` cycles), and all 4 `bootPort` straps (`00/01/10/11`).
- **Live Tier-1 `Tier1.Host.CecX64` Zero-Gap Proof (`final/nl` SHA-256
  `46071b8d1c0e73957f32f3d6b38bb09cf578eb0aa0f0e74927a109c7293b9d81`):**
  - `Tv0BioHarvardIhpCert AXIOM AUDIT OK: imgs=6, flat=0, ffs=1177, shards=21, total_obs=48,
    kernel_bijective_rmap=std3, kernel_mutant_nonequiv=std3, strictly_std3_plus_obs=true`.

## Silicon Bring-Up & Operating Envelope (`TV0Bio-Harvard`, Tracks `S1–S5`)

Full machine-audited numbers across all 5 silicon-risk tracks (including the 18-point `ngspice`
switched-RC table and frozen Track `S3` `results.json` SHA-256 `44f03e92edb6641d32af69ebf047794ddc237d3b012ae19373e40cfbb9dab60d`)
are archived in [tools/reports/silicon_risk_s1_s5_summary.md](tools/reports/silicon_risk_s1_s5_summary.md).

### PDN × SRAM Operating Envelope (`Track S1 × Track S5`)

| Parameter | Verified Limit / Bring-Up Setting | Source & Margin Basis |
|---|---|---|
| **SRAM `6σ` Safe Floor** | **`V_DD,min = 0.95 V`** (`0.90 V` hard `6σ` global `WTV_min` ceiling) | Track `S5` (`7,000` 6T bitcell MC points: `29.52 mV` `6σ` global `WTV_min` at `0.95 V`; collapses to `0.30 mV` at `0.90 V`) |
| **Default Bring-Up Supply** | **`V_DD = 1.20 V` nominal** (**`1.25 V`** `+50 mV` trim on high-`R_pg` tiles) | Track `S1 × S5`: `1.20 V` clears `0.95 V` safe floor (`0.967–0.986 V` `gls_real_peak`, `α = 1.4`, `R_pg <= 4 Ω`); `+50 mV` adds switched-RC (`Q = C·V_eff`) headroom. Do **not** validate SRAM write stability at `1.08 V` under simultaneous wake + wide I/O bursts |
| **Switched-RC `gls_real_peak`** | `85 MHz R4/L5`, `u_sram` `VDD!` / `VDDARRAY!` (`18`-pt `ngspice`) | **`Slow 1.08 V`:** `0.851–0.858 V` (`< 0.90 V` hard ceiling); **`Typ 1.20 V`:** `0.917–0.926 V` / `0.934–0.939 V` (`+17–26 mV` above `0.90 V`); **`Trim 1.25 V`:** `0.948–0.957 V` / `0.966–0.971 V` (`+48–57 mV` above `0.90 V`, meeting `0.95 V` safe floor) |
| **On-Tile MOSCAP Decap** | **`>= 50 pF`** (`TTIHP27a` `diet14_v2`, `65 pF` target) / **`>= 45 pF`** (`ihp-sg13g2`) | Track `S1` PDN transient droop signoff gate |
| **WFE Wake Stagger** | **Mandatory `>= 1` idle/NOP cycle after `Wfe` wake** | Decouples wake current surge from `u_sram` write-trip window (`-25 mV` droop reduction) before any SRAM write or wide GPIO burst |
| **Clock & `LC` Notches** | Start bring-up at **`25 MHz`**; avoid **`50 / 62.5 / 75 MHz`** | Avoids package `LC` PDN resonance notches (`R4/L5`, `R6/L10`) and matches cold-boot mux ceiling |

### Firmware & Board Bring-Up Rules

1. **`ena` Deselect & Brown-Out Reset Hygiene (`Track S4`, `S4-VULN-1`):**
   - **Never toggle `ena` `1 -> 0 -> 1` without pulsing `rst_n = 0` for `>= 4` clock cycles.**
     Dropping `ena = 0` while the hardware Next-Line I-Cache Prefetcher holds `FLASH_CS0# = 0`
     releases external Flash `CS#` while freezing the internal `qspi` FSM; reasserting `ena = 1`
     without reset clocks stray Flash opcodes (including `0x00` and `0x60` Winbond `CHIP ERASE`)
     and wedges QSPI until reset.
   - **Boot-Strap Stability:** Hold `ui_in[7:6]` strictly static across reset deassertion (`3`-FF
     `rstSync` + first `gclk` edge) because raw combinational `ui_in[7:6]` paths to `uo_out[2:0]`
     are active while `rst_n == 0 || !bootSampled`.
   - **Brown-Out Recovery:** Pulse `rst_n = 0` for **`>= 4` clock cycles** after any brown-out to
     flush partial-reset `X`s cleanly across both AON and gated domains.
2. **QSPI / Raw SPI Safe Operating Area (`Track S3a`), Pass-5D `A1`/`F` ABI, & I-Cache Latency:**
   - **Cold `0x03` Boot Ceiling:** Keep `f_clk <= 25 MHz` for unknown/extreme `28/28 ns` TT mux
     (`<= 33 MHz` on `ihp-sg13cmos5l` `<= 15 ns` mux; `<= 50 MHz` on `ihp-sg13g2` `<= 10 ns` mux).
   - **Post-Boot `rxLate = 1` (`QSPI_CACHE_CFG[11]`, Pass-5D Feature `F`):** Setting `rxLate = 1`
     doubles the `slowDiv = 0` round-trip capture budget (`2 * T_clk`) for **Flash/PSRAM `DATA`
     reads** (supporting up to `50 MHz` even at `28/28 ns` TT mux) **and for `RAW_SPI` `CPHA = 0`
     Modes 0 & 2** (`+1 T_clk` at `slowDiv = 0`, `+2 T_clk` at `slowDiv = 1`, verified at `19 ns`
     RT @ `50 MHz /2`). For **`RAW_SPI` `CPHA = 1` Modes 1 & 3** (unaffected by `rxLate`), still
     set `slowDiv = 1 (/4)` at `f_clk > 25 MHz`.
   - **Pass-5D `A1` (`CPOL = 1` `rawCsHold = 1`) ABI (`[R84-H1]`):** Releasing `CS1#`/`CS2#` via
     `QSPI_CACHE_CFG` (`rawCsHold = 0`) in `IDLE` guarantees hardware **`t_CSH >= 1 T_clk`** (`20 ns`
     at `50 MHz`, proven by `qspiHarvard_rawCsHold_cpol1_tCsh_safe`). Keep `CPOL = 1` `rawCsHold = 1`
     burst loops I-cache resident (inside a single `128 B`-aligned line or locked via `icMode = 1`)
     and release via `IDLE` (`rawCsHold = 0`) before switching `CPOL = 1 -> 0` or triggering an
     uncached Flash/PSRAM miss.
   - **I-Cache Refill & `RAW_SPI` Discipline:** A `128 B` Quad `0xEB` refill takes `556` cycles
     (`4,224` cycles on boot-default 1-bit `0x03` with `slowDiv = 1`). Set WFE timer deltas across
     uncached lines `> 556` cycles, size WDT timeouts for cold `0x03` fetch, keep
     `sw RAW_SPI .. lw RAW_SPI` inside a single `128 B`-aligned cache line (or `icMode = 1` I-TCM)
     so no refill overwrites `qspi.dataReg`, place hot LUTs in D-TCM (`.data.hot` vs. `57`-cycle
     uncached Flash `.rodata`), and co-locate latency-critical ISRs in `.text.vec` (`22–24` cycle
     vectored IRQ response vs. `607` cycles on a cold line).
3. **10-Bit `ΣΔ-DAC` / Prescaled HW PWM (`+0x30`, `uo_out[7]`, `Track S2`):**
   - **Recommended Precision DAC BOM:** Use **`HW PWM Mode 01 (/1)`** with a **2-pole RC filter
     (`2× 10 kΩ 0.1% + 2× 47 nF C0G/NP0`, `f_c = 339 Hz`)** → **`9.84 ENOB`, `0.06–0.53 LSB` INL,
     `0.17 mVpp` ripple**, true `0%` at `level = 0` and true `100%` at `level = 0x3FF` (zero low
     notch). `DAC_PWM_CFG.level` updates are **non-shadowed** (effective next cycle), and
     `uo_out[7]` is cleanly gated to `0` during WFE sleep.
   - **Warning on `1b ΣΔ-DAC Mode 00`:** Real foundry `IOPadOut` `t_r/t_f` asymmetry and TT mux
     ISI cause `32–176 LSB` triangular V-bowing INL (`HD2 = -24 to -35 dBc`), dropping Mode `00` to
     **`3.40–5.51 ENOB`** at `55–85 MHz`. Only use Mode `00` at **`f_clk <= 12 MHz`** (recovers to
     **`7.60 ENOB`**) or with a firmware mid-scale bow LUT.
4. **Mode-1 `1b ΣΔ` Voltage `AdcAssist` (`+0x34`, `uo_out[6]` feedback, default `ui_in[2]`, `Track S2`):**
   - **`TTIHP27a` (`ihp-sg13cmos5l`) BOM:** **`R1 = 47 kΩ, R2 = 47 kΩ, C = 2.2 nF`**
     (`τ = 51.7 µs`), **`divSel = 1 (/16)`**, **`winSel = 1 (4096)`** → **`8.0–8.7 ENOB`**
     passive-only with 2-point (`GND` + `VDD`/ref) software calibration (or add external
     **`TLV3501`** comparator for **`6.6–12 mV`** zero-cal raw accuracy).
   - **`ihp-sg13g2` BOM:** Strongly recommend external **`TLV3501`** (`47 kΩ / 47 kΩ / 2.2 nF`,
     `divSel = 1 (/16)`, `winSel = 1 (4096)` → **`7.97 ENOB`, `8.7 mV` raw accuracy**, eliminating
     `sg13g2_IOPadIn`'s `0.589 V` `V_th` offset and `13.75%` weak-inversion dwell). Emergency
     passive-only fallback: 3-resistor **`100 kΩ / 100 kΩ / R_pd = 27.4 kΩ / 2.2 nF`** (`tt/ff`
     corners only; `ss` degrades to `5.87 ENOB`).
   - **WDT / WFE Discipline:** Poll `ADC_CFG_RES[16] == 0` (`busy == 0`) before issuing
     `WFE_CFG(sleep = 1)` or `WFI` when the WDT is armed, because `sleepBounce` / `WFI` waits for
     the active conversion window (`<= 24,576`–`196,608` cycles) to complete before sleeping.
5. **BIO-PIO / `BIO-Bus8` / `EXTI_PEND`, Generalized `qwait` (`x20`), & Pass-5D `D1` ABI (`Track S3b`):**
   - Before entering any `qwait` pin-wait mode (`WAIT_UI_EDGE` `0011`, `WAIT_UIO_LOW` `0111`,
     `WAIT_UI_RISE` `1011`, or Pass-5D `D0` `WAIT_UIO_HIGH` `1111`), write `WFE_CFG[3] = 1`
     (`clearCause`) so a stale `wakeCause[0]` timer flag does not prematurely release `qwait`.
   - **Pass-5D `D1` (`IO_CFG[26] = edgeSrcUio`) ABI (`[R83-L1]`):** Keep `WFE_CFG.wakePinMask = 0`
     when toggling `IO_CFG[26]` (`edgeSrcUio`) — or issue `WFE_CFG.clearCause = 1` `>= 1` cycle
     later — to avoid a 1-cycle `uiPrev` mode-switch transition pulse on `wakeCause[1]`.
   - When switching a bidirectional `uio` pin from output to open-drain input (`bioDir` `1 -> 0`),
     wait **`>= 6–8` clock cycles (`~150–200 ns`)** before asserting `BCLK` or unmasking that bit
     in `bioMask` (`x25`), covering `40 ns` open-drain RC pull-up + `15 ns` TT mux + `2`-FF AON
     `uioLowSync1/2` propagation and preventing self-triggered EXTI capture.
6. **SRAM Static PUF vs. Cold-Reboot TRNG Security Boundary (`Track S5`):**
   - **Static Per-Die PUF:** Uninitialized `1 KB` SRAM power-up state provides **`>= 4,821` bits**
     of min-entropy (`H_min`), clearing `128b`/`256b` `CLMUL` Toeplitz key extraction by **`> 9×`**.
   - **Fresh Cold-Reboot TRNG:** A single `1 KB` cold-reboot readout yields only **`66.8` bits**
     empirical (`77.5–103.6` bits at `0.48 mV`, `267.6–607.6` bits at physical `1.66–2.83 mV`
     `kT/C`) and therefore requires **`>= 4 KB` / multi-reboot accumulation** or cycle-counter /
     ring-oscillator seeding to meet `256b` SP 800-90B entropy targets.
