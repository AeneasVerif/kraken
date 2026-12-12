# Tiny Silicon (`TV0Bio`) Verification & Signoff Tools

Reproducible firmware assembly, RTL/gate-level simulation, LibreLane 3.0.17 physical signoff,
standalone KLayout DRC, PPA/GE analysis, and live Tier-1 Zero-Gap post-P&R certification for
`SafeGuard` and `TV0Bio` (`tt_um_leanqbe_tv0bio` v2 & v3) on open PDKs (`ihp-sg13g2`, `gf180mcuD`).

## Directory Layout

- `LeanQbe/T/Examples/Quartz/TinySilicon/` — Tier-0 (`<= std3`) Quartz RTL, specs, and proofs:
  - `Emit/` — Verilog-2001 (`Verilog2001.lean`) and PDK-parameterized ICG (`Verilog2001Icg.lean`) emitters.
  - `Pdk/` — Formal standard-cell libraries (`StdCellsIhpSg13g2.lean`, `StdCellsGf180.lean`).
  - `Ip/SafeGuard.lean` — Standalone dead-time PWM + window watchdog IP.
  - `Tv0Bio/` — v2 RV32EC + BIO-Light SoC (`Spec`, `RvcDecomp`, `Core`, `CoreRefinement`, `Periphs`, `Wfe`, `Soc`, `SocTraceBridge`, `KrakenRefinement`, `Ablations`).
  - `Tv0BioV3/` — v3 RV32EMC + Zbb + Quad-SPI + WFE + Ascon-128a (`MulUnit`, `SpecV3`, `CoreV3`, `CoreV3Refinement`, `QspiV3`, `SocV3`, `SocV3TraceBridge`, `KrakenV3Refinement`, `Ascon128a`).
  - `Verify/ZeroGapBuilder.lean` — Port-slice and state-register bijective `RMap` builder.
- `tier1/TinySilicon/` — Live Tier-1 JIT-attested Zero-Gap post-P&R certificates (`ZeroGapCert.lean`, `SafeGuardCert.lean`, `Tv0BioIhpCert.lean`, `Tv0BioGf180Cert.lean`, `Tv0BioV3IhpCert.lean`, `Tv0BioV3Gf180Cert.lean`).
- `LeanQbe/T/Examples/Quartz/TinySilicon/tools/` — Firmware generators (`gen_firmware.py`, `gen_firmware_v3.py`), testbenches (`tb_tv0bio.sv`, `tb_tv0bio_v3.sv`), EDA runners (`run_signoff.sh`, `run_klayout_drc.sh`, `run_gls.sh`), and metrics analyzer (`analyze_metrics.py`).

## EDA Environment

EDA scripts default to the LibreLane 3.0.17 devshell AppImage and local PDK root (override via env):

```bash
export LIBRELANE_APPIMAGE="${LIBRELANE_APPIMAGE:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"
export PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
```

## 1. Firmware ROM Generation (v2 & v3)

Assemble the self-checking SPI/Quad-SPI Flash XIP verification images (byte-per-line hex):

```bash
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/gen_firmware.py /tmp/tv0bio_rom_v2.hex     # v2 (6 stages, default: tv0bio_rom_v2.hex)
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/gen_firmware_v3.py /tmp/tv0bio_v3_rom.hex  # v3 (8 stages, default: tv0bio_v3_rom.hex)
```

## 2. RTL Simulation (`tb_tv0bio.sv` / `tb_tv0bio_v3.sv`)

Emit `tt_um_leanqbe_tv0bio.v` from `Tv0Bio.Soc.tv0BioVerilog` (v2) or `Tv0BioV3.SocV3.tv0BioV3Verilog`
(v3, with ICG cell for the target PDK), then simulate with Icarus Verilog (`iverilog`/`vvp` on `PATH`
or via `"$LIBRELANE_APPIMAGE"`):

```bash
# v2 RTL simulation
"$LIBRELANE_APPIMAGE" iverilog -g2012 -o /tmp/sim_v2.vvp \
  <tt_um_leanqbe_tv0bio_v2.v> LeanQbe/T/Examples/Quartz/TinySilicon/tools/tb_tv0bio.sv
"$LIBRELANE_APPIMAGE" vvp /tmp/sim_v2.vvp +ROM=/tmp/tv0bio_rom_v2.hex

# v3 RTL simulation (link behavioral PDK stdcell Verilog for the ICG cell, e.g. sg13g2_lgcp_1)
"$LIBRELANE_APPIMAGE" iverilog -g2012 -DFUNCTIONAL -o /tmp/sim_v3.vvp \
  "$PDK_ROOT/ihp-sg13g2/libs.ref/sg13g2_stdcell/verilog/sg13g2_stdcell.v" \
  <tt_um_leanqbe_tv0bio_v3.v> LeanQbe/T/Examples/Quartz/TinySilicon/tools/tb_tv0bio_v3.sv
"$LIBRELANE_APPIMAGE" vvp /tmp/sim_v3.vvp +ROM=/tmp/tv0bio_v3_rom.hex
```

## 3. LibreLane 3.0.17 Physical Signoff (`run_signoff.sh`)

Runs synthesis, placement, CTS, routing, OpenSTA multi-corner timing, antenna repair, DRC, and LVS on
exact Tiny Tapeout tile grids (`TILE_SIZE=2x2`, `3x2`, or `4x2`; default `4x2`):

```bash
# Usage: run_signoff.sh <pdk> <rtl_v> <work_dir> <tag> [clock_ns] [synth_strategy] [density_pct] [heuristic_diodes]
TILE_SIZE=3x2 ./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_signoff.sh \
  ihp-sg13g2 <rtl.v> /tmp/ll_ihp ihp_v3 10.5 "AREA 3" 75

TILE_SIZE=4x2 ./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_signoff.sh \
  gf180mcuD  <rtl.v> /tmp/ll_gf  gf180_v3 44.0 "AREA 3" 68
```

Set `SIGNOFF_DRY_RUN=1` to emit `config_<tag>.json` without running P&R. Optional overrides:
`SYNTH_ABC_BUFFERING`, `DESIGN_REPAIR_TIE_FANOUT`, `DRT_THREADS`, `EDA_MEMORY_MAX`, `EDA_CPU_QUOTA`.

## 4. Official 651-Rule KLayout DRC (`run_klayout_drc.sh`)

Runs the official foundry KLayout DRC deck in `deep` mode (`ihp-sg13g2.drc`, or `gf180mcu.drc` with
`metal_top=11K`, `mim_option=B`, `metal_level=5LM`, FEOL/BEOL/offgrid/connectivity enabled — 651
rules on `gf180mcuD`) and writes `<top>_<pdk>.drc.lyrdb` + `<top>_<pdk>.drc.json`:

```bash
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_klayout_drc.sh ihp-sg13g2 \
  /tmp/ll_ihp/runs/ihp_v3/final/gds/tt_um_leanqbe_tv0bio.gds tt_um_leanqbe_tv0bio /tmp/drc_ihp

./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_klayout_drc.sh gf180mcuD \
  /tmp/ll_gf/runs/gf180_v3/final/gds/tt_um_leanqbe_tv0bio.gds tt_um_leanqbe_tv0bio /tmp/drc_gf180
```

## 5. Post-P&R Gate-Level Simulation (`run_gls.sh`)

Compiles the post-P&R netlist (`final/nl/tt_um_leanqbe_tv0bio.nl.v`) against PDK behavioral stdcell
Verilog (with `#1` unit-delay DFF patching on `gf180mcuD` to avoid zero-delay CTS delta shoot-through)
and executes the full firmware testbench:

```bash
# v2 post-P&R GLS (defaults to LeanQbe/T/Examples/Quartz/TinySilicon/tools/tb_tv0bio.sv)
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_gls.sh ihp-sg13g2 \
  /tmp/ll_ihp/runs/ihp_v2/final/nl/tt_um_leanqbe_tv0bio.nl.v /tmp/tv0bio_rom_v2.hex /tmp/gls_ihp_v2

# v3 post-P&R GLS (pass tb_tv0bio_v3.sv as the 5th argument)
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_gls.sh gf180mcuD \
  /tmp/ll_gf/runs/gf180_v3/final/nl/tt_um_leanqbe_tv0bio.nl.v /tmp/tv0bio_v3_rom.hex \
  /tmp/gls_gf180_v3 LeanQbe/T/Examples/Quartz/TinySilicon/tools/tb_tv0bio_v3.sv
```

## 6. Signoff Metrics & Gate-Equivalent Analysis (`analyze_metrics.py`)

Computes exact `NAND2_1`-equivalent GE, cell breakdown, slow/typ corner Fmax, hold/slew/cap/fanout
checks, power, and DRC/LVS summary across one or more LibreLane runs:

```bash
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/analyze_metrics.py \
  IHP-v3=/tmp/ll_ihp/runs/ihp_v3 \
  GF180-v3=/tmp/ll_gf/runs/gf180_v3 \
  --klayout-drc GF180-v3=/tmp/drc_gf180/tt_um_leanqbe_tv0bio_gf180mcuD.drc.json \
  --json-out /tmp/signoff_summary.json
```

## 7. Live Tier-1 Zero-Gap Post-P&R Certificates

Verify all 5 live post-P&R gate-level netlists end-to-end against the Quartz specifications via the
JIT-attested Lean 4 Tier-1 targets (run from `tier1/`):

```bash
cd tier1
TINYSILICON_ARTIFACT_DIR=<dir> lake build \
  TinySiliconSafeGuard \
  TinySiliconTv0BioIhp \
  TinySiliconTv0BioGf180 \
  TinySiliconTv0BioV3Ihp \
  TinySiliconTv0BioV3Gf180
```

Individual netlist paths can also be overridden via `TINYSILICON_SAFEGUARD_NL`,
`TINYSILICON_TV0BIO_IHP_NL`, `TINYSILICON_TV0BIO_GF180_NL`, `TINYSILICON_TV0BIO_V3_IHP_NL`, and
`TINYSILICON_TV0BIO_V3_GF180_NL`.
