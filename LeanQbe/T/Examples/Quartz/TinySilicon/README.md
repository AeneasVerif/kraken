# TinySilicon — Formally Verified Open-Silicon RISC-V MCUs (`Quartz` + `Kraken`)

Co-located Tier-0 (`<= std3`) Quartz RTL, formal ISA/safety/trace-refinement proofs, PDK cell
libraries (`ihp-sg13g2`, `gf180mcuD`), Verilog-2001/ICG emitters, and simulation/signoff scripts
for open-silicon Tiny Tapeout microcontrollers (`SafeGuard`, `TV0Bio` v2/v3, and
**`TV0Bio-Harvard`**).

## Directory Layout

- `Emit/` — Verified Verilog-2001 (`Verilog2001.lean`) and PDK-parameterized ICG
  (`Verilog2001Icg.lean`) emitters.
- `Pdk/` — Formal standard-cell libraries (`StdCellsIhpSg13g2.lean`, `StdCellsGf180.lean`;
  excluding unmodeled tristate and async-reset latch cells explicitly).
- `Ip/SafeGuard.lean` — Standalone dead-time PWM & window watchdog IP.
- `Tv0Bio/` — v2 `RV32EC + BIO-Light` SoC, Kraken refinement, peripherals, WFE ICG, and ablations.
- `Tv0BioV3/` — v3 `RV32EMC + Zbb + Quad-SPI + WFE + Ascon-128a` SoC and trace bridge.
- `Tv0BioHarvard/` — Flagship **`TV0Bio-Harvard`** (`tt_um_tv0bio_harvard`) `4×2` Tiny Tapeout
  IHP SG13G2 MCU (`RV32EMC + Zcb + Zba/Zbb/Zbs/Zbkb/Zbkc + Zicond + Zifencei + BIO-Light`,
  `1 KB` single-port foundry SRAM split into `512 B` `4×128 B` I-Cache/I-TCM + `512 B` D-TCM,
  Quad-SPI Flash XIP + `.rodata` + PSRAM posted stores + Raw SPI Modes 0–3, UART, vectored M-mode
  IRQ, 3-FF async-assert/sync-deassert reset, WFE/PAT sleep gating behind `sg13g2_lgcp_1`,
  sticky WDT/SafeGuard warm reset preserving `ioLock`/`wdtLock`/`bootPort`/`CSR 0x7C0`).
  - `SramModel.lean` — Foundry `RM_IHPSG13_1P_256x32_c2_bm_bist` behavioral model & coupled run.
  - `SpecHarvard.lean`, `RvcZcbDecomp.lean`, `FastMulDiv.lean`, `FastMulDivSlim.lean`,
    `FastMulDivProofs.lean`, `FastMulDivBridge.lean` — ISA spec, `Zcb` decompressor, constant-time
    `32`-cyc (`qFastMulDiv32Slim`) and `8`-cyc (`qFastMulDiv8Slim`) multiplier/divider/CLMUL units.
  - `CoreHarvard.lean`, `CoreHarvardAluProofs.lean`, `CoreHarvardMirror.lean`,
    `CoreHarvardRefinement.lean`, `KrakenHarvardSpecBridge.lean`, `KrakenHarvardRefinement.lean`
    — End-to-end refinement from shipped Quartz RTL (`qRvcZcbDecomp` + `qTv0CoreHarvard` +
    `qFastMulDiv*Slim`) directly to `Kraken.RISCV.byteStep1 .rv32imcbkc`.
  - `ICacheHarvard.lean`, `QspiHarvard.lean`, `PeriphsHarvard.lean`, `WfePatAon.lean`,
    `SocHarvard.lean`, `SocHarvardTraceBridge.lean` — `1,177`-FF (`154` AON + `1,023` gated)
    SoC, safety theorems (T1–T4: `rst_n`/`ena` hi-Z release, Flash RO in straps `00`/`11`,
    3-way CS# mutex + DESEL gap, SRAM pin invariants, WDT warm reset), and silicon trace bridge.
- `Verify/ZeroGapBuilder.lean` — Bijective `RMap` builder for Zero-Gap post-P&R equivalence.
- `tools/` — Self-checking firmware generators (`gen_firmware*.py`), SystemVerilog testbenches
  (`tb_tv0bio*.sv`), 3-corner MTM `$sdf_annotate` GLS runner (`run_3corner_sdf_gls.sh`),
  boundary-fed PDN/IR/EM audit (`run_pdn_ir_audit.py`), and signoff/DRC scripts.
- `tier1/TinySilicon/` — Live Tier-1 Zero-Gap post-P&R certificates backed by verified x86-64
  `Tier1.Host.CecX64` (`cecProc`: structural FRAIGing + Kissat; zero external SAT solvers).

## Certified Pass-0 Official Tiny Tapeout `4×2` IHP SG13G2 Signoff (`tt_um_tv0bio_harvard`)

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

## Firmware Bring-Up Notes (`TV0Bio-Harvard`)

1. **Quad/1-Bit I-Cache Refill Latency:** A `128 B` Quad `0xEB` refill takes `556` cycles (`4,224`
   cycles on boot-default 1-bit `0x03` with `slowDiv = 1`). Set WFE timer deltas across uncached
   lines `> 556` cycles and WDT warm-reset entry timeouts large enough to cover cold `0x03` fetch.
2. **`RAW_SPI` Cache-Line Discipline:** Because the QSPI shift engine is shared between I-Cache
   refills and `RAW_SPI`, keep `sw RAW_SPI .. lw RAW_SPI` inside a single `128 B`-aligned cache
   line (or locked in `icMode = 1` I-TCM) so no refill overwrites `qspi.dataReg`.
3. **Hot LUTs & ISRs:** Place small hot lookup tables in D-TCM (`.data.hot`) to avoid `57`-cycle
   uncached Flash `.rodata` fetches, and co-locate latency-critical ISRs in `.text.vec` (`22–24`
   cycle vectored IRQ response vs. `607` cycles on a cold line).
