# Independent Adversarial Hardware, Firmware, Co-Sim & Formal Verification Audit — Round 8d (`8d_revk`)
## Reviewer: `R3` (`gemini-4-neon-high`)
- **Date:** 2026-12-26
- **Target Package:** `/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb` (strictly read-only during audit; Lean 4 kernel checks executed inside `bwrap --ro-bind / /`)
- **Scope:** Focused Round-8d surgical delta confirmation verifying the `PCAL6416A P1_3` sleep pull-down + `INT_MASK1` fix (`R1R8c-H1` == `R2K8c-M1` == `R3-8C-M1` == `R5-8C-M01`), physical NC switch testbench model, `4/4` Dec-24 `4×2` co-simulation logs, read-only parity/contract/ATE suites, and re-sealed `M3b` + `M6` Lean 4 proofs.

---

## Executive Verdicts

| Pillar | Verdict | Critical | High | Medium | Low |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Board 1 (`BAOINK-X4P REV K`)** | **PASS** | 0 | 0 | 0 | 0 |
| **Board 2 (`TTINK-X4P REV K`)** | **PASS** | 0 | 0 | 0 | 0 |
| **Drivers, Co-Sim & Formal Proofs** | **PASS** | 0 | 0 | 0 | 1 |
| **Overall Round-8d Verdict** | **PASS** | **0** | **0** | **0** | **1** |

**Final Signoff Summary:** **ZERO blockers (`0 CRITICAL`, `0 HIGH`, `0 MEDIUM`).** The sole Round-8c blocker (`R3-8C-M1` == `R1R8c-H1` == `R2K8c-M1` == `R5-8C-M01`) is **100% closed** in both Board-2 firmwares (`ttink_x4p_reve_prod_fw.c` and `ttink_x4p_reve_fw.c`), physically guarded by a floating-node `1'bx` / `p13_float_err` monitor in `tb_ttink_x4p_reve.sv` across all `4/4` Dec-24 `4×2` co-simulations (`Run A == Run B` `DIFF_EMPTY`, `18,595,155`-cycle silent-C5 Run D), and formally re-sealed across `44/44` manifest artifact SHAs and `266/266` Lean 4 `<= std3` theorems (`M3b` `6/6` and `M6` `11/11` independently kernel-checked in read-only `bwrap`). All PCB, Baochip-1x, ESP32-C5, and publication PDF artifacts are verified byte-for-byte identical to Round 8c. Only one non-blocking LOW hygiene note (`R3-8C-L1`, carried forward because `fw/baochip1x/` remained frozen) remains alongside standard pre-fab/pre-silicon checkpoints (`LAY-22`, `HDI-CAM`, `PROD-KEY`, `U_TT-SDF`).

---

## 1. Byte-for-Byte Unchanged Baseline Verification (`10/10` Exact Match)

Independently verified via `sha256sum` against Round-8c baselines:
- `pcb_bao1x_c5/netlist.json`: `6ea0170a4056283d...` (unchanged)
- `pcb_bao1x_c5/cam/bao1x_c5-IPC-D-356.ipc`: `c6ba784be0b09a1d...` (unchanged)
- `pcb_tt27a_c5/netlist.json`: `e7d0861a232e95cf...` (unchanged)
- `pcb_tt27a_c5/cam/ttink_x4p_reve-IPC-D-356.ipc`: `bac6424fa49ff569...` (unchanged)
- `fw/baochip1x/bao_boot0_rom.bin`: `795a9ffef91bbcdb...` (unchanged)
- `fw/baochip1x/bao_x4p_firmware.bin`: `d904d2812f32d181...` (unchanged)
- `fw/esp32c5_boot/build/c5_2nd_stage_bootloader.bin`: `e1136bcdbf230313...` (unchanged)
- `fw/esp32c5_boot/build/c5_companion_firmware.bin` == `c5_companion_b2_ttink.bin`: `e4b0eb7d5fcc4642...` (unchanged)
- `fw/esp32c5_boot/build/c5_companion_b1_baoink.bin`: `73fc8dd43dc169d7...` (unchanged)

---

## 2. Independent Verification of Round-8d Closure (`R3-8C-M1` == `R1R8c-H1` == `R2K8c-M1` == `R5-8C-M01`)

### 2.1 Board-2 Firmware (`fw/ttihp27a/ttink_x4p_reve_prod_fw.c` & `ttink_x4p_reve_fw.c`) — **CLOSED**
- **Zero `PULL_EN1 = 0x07` writes:** Verified via `grep` across both `.c` files (`ZERO_PULL_EN1_0x07_OK`); `PCAL_REG_PULL_EN1 (0x47)` remains permanently `0x0Fu`.
- **Clean sleep-entry ordering (`ttink_x4p_reve_prod_fw.c:2707-2726`, `ttink_x4p_reve_fw.c:1270-1279`):**
  1. `pcal_set_out0(sleep_out)` executes first (preventing `pcal_set_out0`'s `INT_MASK1` write from clobbering bit 3).
  2. `PCAL_REG_INT_MASK1 (0x4B)` is explicitly set to `PCAL_P1_C5_WAKE_N | PCAL_P1_SD_CD_N` (`0x88u`) when `wifi_off_sleep` (or `0x08u` when Wi-Fi stays ON).
  3. `PCAL_REG_PULL_SEL1 (0x49) = 0x07u` switches `P1_3 (SD_CD_N)` to internal `100 kΩ` pull-DOWN while keeping `P1_0..P1_2` pull-UP -> solidly `0.00 V` with **`0.00 µA` DC current in both empty-slot and card-inserted states** and **zero floating CMOS input**.
  4. `PCAL_REG_INT_STATUS1` + `PCAL_REG_IN1` reads flush any stale transition before arming `WFE_CFG`.
- **Clean wake restoration (`ttink_x4p_reve_prod_fw.c:2769-2775`, `ttink_x4p_reve_fw.c:1335-1347`):**
  1. Captures real wake source via `INT_STATUS1` + `IN1` (`INT#` released).
  2. Restores `PCAL_REG_PULL_SEL1 (0x49) = 0x0Fu` (internal `100 kΩ` pull-UP on `P1_3`), waits `768` cycles (`16.0 µs` @ `48 MHz`, `> 10τ` of `100 kΩ × 10 pF`), flushes `PCAL_REG_IN1 (0x01)` to clear any pull-up recharge edge, and restores `PCAL_REG_INT_MASK1 (0x4B) = 0x00u`.
- **Rebuilt Production Binary & ELF32 Sections:**
  - `fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.bin`: `20,244 B`, `sha256=3af49a41efab2e02...`
  - `fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.elf`: `37,256 B`, `sha256=691455004616ff5c...`
  - `.text.hot` (`0x00000180`, `310 B`): **bit-identical** `sha256=02af3923510b778a...`; `.data = 0 B`, `.bss = 176 B` (`<= 512 B` D-TCM).

### 2.2 Physical NC Switch Testbench Model & `4/4` Dec-24 `4×2` Co-Simulation — **PASS**
- Inspected `sim/ttihp27a/tb_ttink_x4p_reve.sv:308-311, 2189-2206`: models `pcal_p13_floating = sd_card_inserted && (pcal_pull_en1[3] !== 1'b1)`, drives `pcal_sd_cd_n = 1'bx` and increments `p13_float_err` whenever `P1_3` floats after PCAL init, and enforces `pcal_pull_en1 === 8'h0F`, `pcal_pull_sel1 === 8'h07`, `(pcal_int_mask1 & 8'h08) === 8'h08`, `p13_float_err == 0`, and `rx8130_fout_en === 1'b0` throughout sleep.
- Verified all `4/4` logs in `sim/ttihp27a/`:
  - **Run A (`reve_rtl_cosim.log`) & Run B (`reve_gls_cosim.log`):** `1,836,377` cycles, **`diff -u` is `DIFF_EMPTY`**, `slp_pd_p13=1 wake_pu_p13=1 p13_float_err=0 silent_c5_sleep_ok=1 axc_leak_err=0 xz_err=0`, `PASS`.
  - **Run C (`reve_gls_stress_cosim.log`):** `1,836,377` cycles (`19 ns` RT / `6 ns` CS skew / `2 ns` tV), `slp_pd_p13=1 wake_pu_p13=1 p13_float_err=0`, `PASS`.
  - **Run D (`reve_prod_rtl_cosim.log`):** `18,595,155` cycles on unmodified `20,244 B` production FW with silent C5, `slp_pd_p13=1 wake_pu_p13=1 p13_float_err=0 silent_c5_sleep_ok=1 prod_lifecycle_ok=1 dtcm_b=176`, `PASS`.

### 2.3 Parity, Contracts, ATE & Independent Lean 4 Kernel Verification — **PASS**
- `proofs/verify_c_to_lean_parity.py --strict`: **`33/33 PASS`** (`0` drift, `0` fail, pure read-only).
- `docs/check_rev_e_contract_parity.py`: **`8/8 PASS`** (`0` mismatches, pure read-only).
- `docs/ate_runner.py --self-test`: **`24/24 PASS`** (pure read-only).
- `proofs/master_verification_manifest.json`: `all_suites_std3_clean = True`, `grand_total_theorems = 266`, **`44/44` pinned artifact SHAs verified on-disk**.
- Independent read-only Lean 4 kernel execution inside `bwrap --ro-bind / /`:
  - `M3b` (`proofs/ttihp27a/Ttihp27aProdElfHotProof.lean`): `exit=0`, `0` warnings, `6/6` theorems strictly `<= std3`.
  - `M6` (`proofs/BaoInkX4ProTopSpec.lean`): `exit=0`, `0` warnings, `11/11` theorems strictly `<= std3` (`c_to_lean_parity_strict_zero_drift` depends on `0` axioms).

---

## 3. Residual Non-Blocking Finding

### `[R3-8C-L1]` **LOW** (Carried Forward; Non-Blocking) — Board 1 Redundant Internal `PIN_SD_CD_N` Pull-Up
- **Target:** `fw/baochip1x/bao_sd_spi_bio_dma.c:34, 771-796`
- **Detail:** Board 1 (`pcb_bao1x_c5/netlist.json`) already populates external `47 kΩ R_SD_CD_PU` to `VDD_3V3` (so `PC10` never floats). Leaving `bao_gpio_set_pullup(PIN_SD_CD_N, true)` enabled in `sd_pins_to_spim1()` puts Baochip-1x's internal pull-up in parallel with `R_SD_CD_PU`, adding unnecessary empty-slot sleep current; clearing it to `false` in a future firmware maintenance pass is recommended. Does not affect card-inserted operation or Board 1 hardware fabrication.

---

## 4. Remaining Standard Pre-Fab / Pre-Silicon Checkpoints
- `LAY-22`: Standard pre-fab vendor CAM/DFM check on final Gerbers and `2×1` SMT panels.
- `HDI-CAM`: Board 1 `6L 2+2+2 1080_HDI` `88`-drill laser/buried via fab EQ signoff.
- `PROD-KEY`: Replace Stage-A dev Slot-3 key with production OEM HSM signing key before mass production.
- `U_TT-SDF`: Post-route back-annotated SDF timing signoff on final `TTIHP27a` GDS.
