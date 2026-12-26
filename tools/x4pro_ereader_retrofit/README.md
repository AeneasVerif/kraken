# XTEink X4 Pro Verified Dual-Platform E-Reader Retrofit (`Rev K`, Round-8d)

Reproducible text-only hardware, firmware, RTL/GLS co-simulation, publication PDF generators,
contract/ATE parity checkers, and Lean 4 formal verification package for two drop-in 6-layer HDI
retrofit mainboards for the **XTEink X4 Pro** 4.3" (`800 x 480`) e-reader chassis:

| Platform | Mainboard | Primary SoC | Wi-Fi/BLE Companion | PCB Outline / Stackup | Components / Nets |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Board 1** | **BaoInk-X4P Rev K** | `Baochip-1x` (`VexRiscvAxi4` + 4x `BIO` RV32I cores, RRAM) | `ESP32-C5HF4` (dual-band Wi-Fi 6 / BLE 5) | `62.2 x 42.0 mm`, 6L HDI (`1-N-1`, ENIG) | 253 comps, 145 nets |
| **Board 2** | **TTInk-X4P Rev K** | `TTIHP27a` (`TV0Bio-Harvard` Opt 9 + B2 + P1-2, 657-latch, 2 MiB QSPI PSRAM) | `ESP32-C5HF4` (cold-boot tile mux + Wi-Fi 6 / BLE 5) | `62.2 x 42.0 mm`, 6L HDI (`1-N-1`, ENIG) | 283 comps, 165 nets |

> **Repository layout:** Every non-`.lean` file in `tools/x4pro_ereader_retrofit/` is text-only and
> strictly `<= 100 KiB` (generated binaries, KiCad PCBs/schematics, Gerbers, PDFs, ELFs, and `.vvp`
> sims are excluded by `.gitignore` and regenerated deterministically from the scripts below).
> Machine-checked Rev K Lean 4 proof suites are hubbed and `lake build --wfail`-verified under
> `LeanQbe/T/Examples/Quartz/X4ProRetrofit/` (re-exported via `LeanQbe.T.Examples.Quartz.Hub`).

## Round-8d Unanimous 5/5 Independent Adversarial Signoff (`Rev K`)

All five independent reviewer models completed Round-8d (`8d_revk`) with **0 CRITICAL, 0 HIGH,
and 0 MEDIUM** findings (`reviews/round8d_revk_*.{json,md}`):

| Reviewer | Model | Board 1 | Board 2 | Drivers & Proofs | Overall Verdict | C / H / M / L |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **R1** | `opus-5.5-max` | `CONDITIONAL_PASS` | `CONDITIONAL_PASS` | `CONDITIONAL_PASS` | `CONDITIONAL_PASS` (fab/bench gates only) | `0 / 0 / 0 / 12` |
| **R2** | `fable-5.2-max` | `PASS` | `PASS` | `PASS` | `PASS` | `0 / 0 / 0 / 5` |
| **R3** | `gemini-4-neon-high` | `PASS` | `PASS` | `PASS` | `PASS` | `0 / 0 / 0 / 1` |
| **R4** | `hydrogen-l-tf-high` | `CONDITIONAL_PASS` | `CONDITIONAL_PASS` | `PASS` | `CONDITIONAL_PASS` (fab/bench gates only) | `0 / 0 / 0 / 0` |
| **R5** | `gemini-4-carbon-cyber-permissive` | `PASS` | `PASS` | `PASS` | `PASS` | `0 / 0 / 0 / 1` |

## Directory Map

- `pcb_common/` — Shared 6-layer HDI geometry, 2D Laplace CPWG / USB HS diff solver, 63-footprint
  datasheet oracle, multi-layer A* router, Shapely zone filler, Gerber/Excellon/IPC-D-356A/KiCad 8
  CAM exporter, `2x1` outward-tab SMT panelizer, triple-fab BOM generator, physical/Gerber-netlist
  DRC + ERC + Azonenberg checklist engine, and 31-case adversarial negative mutation suite.
- `pcb_bao1x_c5/` — **Board 1 (`BaoInk-X4P Rev K`)** schematic/layout generator, C++ PathFinder A*
  kernel (`pf_astar_kernel.cpp`, auto-compiled on first import), BOMs, DRC/checklist/thermal reports.
- `pcb_tt27a_c5/` — **Board 2 (`TTInk-X4P Rev K`)** schematic/layout generator, C++ PathFinder A*
  kernel, BOMs, DRC/checklist/thermal reports.
- `fw/baochip1x/` — `Baochip-1x` RV32IMAC Boot0 ROM + main e-reader firmware (two-hop Ed25519ph
  secure boot, EPD 3-controller driver, GT911/CW2017/BM8563 I2C, SD SPI BIO DMA, Corigine USB MSC,
  FAT32, dual-channel frontlight, ESP32-C5 companion bridge) + ASan/UBSan host driver test suite.
- `fw/esp32c5_boot/` — `ESP32-C5HF4` 2nd-stage bootloader + Rev K companion firmware (cold-boot
  TTIHP27a tile mux, `SN74LVC74` POR safety, CRC-16/X-25 framed UART0/SPI burst streaming, LEDC
  gamma frontlight, ESP-Hosted RPC) + 21/21 ASan/UBSan host verification suite.
- `fw/ttihp27a/` — `TTIHP27a` RV32EMC+Zba/Zbb/Zbs/Zbkb/Zbkc/Zicond/Zifencei+BIO-Light standalone
  production e-reader firmware (`ttink_x4p_reve_prod_fw.c`) & co-sim firmware (`ttink_x4p_reve_fw.c`).
- `sim/ttihp27a/` — SystemVerilog RTL/GLS co-simulation testbenches (`tb_ttink_x4p_reve.sv`,
  `tb_x4pro_ttihp27a.sv`), scripts, and signed-off 4/4 Dec-24 4x2 co-sim results JSONs.
- `docs/` — Architecture & proof specs, ground-truth mechanical/electrical contract
  (`rev_e_pin_contracts.json`, `verified_ic_pinout_oracle.json`, `verified_bom_sourcing*.json`),
  3-part bring-up & production `TESTING_PLAN*.md`, contract parity checker, production ATE runner,
  and publication-grade Boardview / Schematics PDF generators (`docs/publication/`).
- `proofs/` — Cryptographic verification manifests (`master_verification_manifest.json`: 266
  verified `<= std3` theorems across 16 suites + M6 TopSpec), C-to-Lean parity checker, netlist &
  ELF extractors, and standalone runner scripts.
- `reviews/` — Round-8d unanimous 5/5 signoff JSONs, Markdown reports, and panel roster.

## Reproducibility Commands

Run from `tools/x4pro_ereader_retrofit/` (or repo root for Lean `lake build`):

### 1. CAD Pipeline Self-Test & Regenerate Both 6-Layer PCBs
```bash
# Shared CAD/DRC/Gerber-Netlist/IPC-D-356A/SMT-Panel + 31 adversarial mutation tests
python3 pcb_common/test_pcb_common.py

# Regenerate Board 1 (BaoInk-X4P Rev K) KiCad PCB/SCH, Gerbers, 2x1 Panel, BOMs, DRC & Checklist
python3 pcb_bao1x_c5/gen_bao1x_c5_reve.py

# Regenerate Board 2 (TTInk-X4P Rev K) KiCad PCB/SCH, Gerbers, 2x1 Panel, BOMs, DRC & Checklist
python3 pcb_tt27a_c5/gen_tt27a_c5_reve.py
```

### 2. Rebuild & Verify All 3 Firmwares
```bash
# ESP32-C5HF4 companion firmware + 21/21 ASan/UBSan host tests
make -C fw/esp32c5_boot test
python3 fw/esp32c5_boot/build_and_verify_c5.py

# Baochip-1x Boot0 ROM + main firmware + host driver verification (CI dev-sim keys mode)
python3 fw/baochip1x/build_and_verify.py --dev-sim-keys

# TTIHP27a production & co-sim RV32EMC firmware builds
python3 fw/ttihp27a/build_ttihp27a_fw.py
```

### 3. Run RTL/GLS Co-Simulation
```bash
bash sim/ttihp27a/run_ttink_reve_cosim.sh
```

### 4. Run Contract Parity, ATE Runner & Publication PDF Generators
```bash
# Cross-artifact pin/netlist/firmware/doc parity audit (after regenerating PCBs & firmwares)
python3 docs/check_rev_e_contract_parity.py

# Production ATE dry-run / mock gate runner (G0..G10)
python3 docs/ate_runner.py --board both --mock

# Regenerate all 4 publication PDFs (BaoInk & TTInk Boardview + Multi-Sheet Schematics)
python3 docs/publication/generate_pub_boardview_pdf.py
python3 docs/publication/generate_pub_schematics_pdf.py
```

### 5. Machine-Check Hubbed Rev K Lean 4 Proofs (`--wfail`, `<= std3`)
From the `leanqbe` repository root (inside bounded `leanqbe-builds.slice`):
```bash
scripts/build_bounded.sh -m 6G -j 1 LeanQbe.T.Examples.Quartz.X4ProRetrofit
python3 -B scripts/sync_hubs.py --check --strict
```
