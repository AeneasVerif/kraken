# Independent Adversarial Hardware, Firmware, Co-Sim & Formal Verification Final Signoff Audit — Round 8d (`8d_revk`, Rev K Surgical Delta)

- **Reviewer:** `R5` (`gemini-4-carbon-cyber-permissive`)
- **Round:** `8d_revk` (Final Zero-Blocker Surgical Delta Confirmation)
- **Audit Target:** `/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb` (**100% FROZEN** — `962` pre-audit files / `818` non-review files snapshotted; `0` bytes and `0` `st_mtime_ns` modified across the entire package)
- **Audit Timestamp:** `2026-12-26`
- **Methodology:** Direct SHA-256 delta verification against our Round-8c frozen package manifest (`pkg_r8c_before.manifest`), primary datasheet electrical analysis (`PCAL6416A.pdf`, `hirose_dm3nw_sf_pej.pdf`), isolated `/tmp` rebuilds and execution of all `4/4` Dec-24 `4x2` `TTIHP27a` RTL & `657`-latch Post-PnR GLS co-simulation suites (`1,836,377`-cycle Runs A/B/C with `Run A == Run B` `DIFF_EMPTY` and `18,595,155`-cycle silent-C5 Run D with physical `1'bx` `P1_3` float detection), fresh Lean 4 (`4.38.0-nightly-2026-12-07`) kernel verification of re-sealed M3b (`Ttihp27aProdElfHotProof.lean` `6/6 <= std3`) and M6 (`BaoInkX4ProTopSpec.lean` `11/11 <= std3` -> `266/266 <= std3`), and read-only parity/ATE suites (`33/33`, `8/8`, `24/24`) (`0` subagents invoked).

---

## 1. Executive Signoff Verdict Summary

| Pillar | Target | Round-8d Verdict | CRIT | HIGH | MED | LOW |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **Pillar 1** | **Board 1 (`pcb_bao1x_c5/`, `BAOINK-X4P REV K`)** — `100%` byte-for-byte unchanged (`netlist.json` `6ea0170a4056...`, `56/56` files single-run reproducible) | **`PASS`** | 0 | 0 | 0 | 0 |
| **Pillar 2** | **Board 2 (`pcb_tt27a_c5/`, `TTINK-X4P REV K`)** — `100%` byte-for-byte unchanged (`netlist.json` `e7d0861a232e...`, `50/50` files single-run reproducible) | **`PASS`** | 0 | 0 | 0 | 0 |
| **Pillar 3 & 4** | **Firmware (`fw/`), Dec-24 `4x2` 4-Run Co-Sim (`sim/ttihp27a/`), `266/266 <= std3` Lean 4 Proofs (`proofs/`), Parity Suites & Publication PDFs (`docs/`)** | **`PASS`** | 0 | 0 | 0 | 1 |
| **OVERALL** | **XTEink X4 Pro (`62.80 x 45.50 x 0.80 mm`) Rev K Final Production Package** | **`PASS`** | **0** | **0** | **0** | **1** |

Our sole Round-8c `MEDIUM` finding (**`R5-8C-M01`**, equivalent to `R1R8c-H1` / `R2K8c-M1` / `R3-8C-M1`) is **100% CLOSED and independently verified across firmware disassembly, electrical RC timing, 4-state RTL/GLS co-simulation, and re-sealed `266/266 <= std3` Lean 4 proofs**. The entire Rev K package (`BAOINK-X4P REV K`, `TTINK-X4P REV K`, all 3 MCU/ASIC firmware stacks, Dec-24 `4x2` co-simulation, and `266/266` formal Lean 4 theorems) achieves **unconditional `PASS` across all four pillars** (`0` CRITICAL, `0` HIGH, `0` MEDIUM, `1` unchanged cosmetic doc-only LOW `R5-8D-L01`).

---

## 2. Independent Verification of Round-8d Surgical Delta (`R5-8C-M01` Closure)

### 2.1 Exact SHA-256 Delta Confirmation (`pkg_r8c_before.manifest` vs `pkg_r8d_before.manifest`)

- Diffed all `818` non-review package files by SHA-256: exactly `66` files changed (`fw/ttihp27a/`, `sim/ttihp27a/`, `proofs/{Ttihp27aProdElfHotData,TopSpecProvenanceData,verify_c_to_lean_parity}`, and `docs/{TESTING_PLAN.md,ate_runner.py,check_rev_e_contract_parity.py,rev_e_pin_contracts.json,rev_e_contract_parity_report.json}`), `0` files added, `0` files removed.
- Confirmed **`0` bytes changed** across `100%` of `pcb_bao1x_c5/`, `pcb_tt27a_c5/`, `pcb_common/`, `pcb/`, `fw/baochip1x/` (`23/23` ASan+UBSan, `bao_boot0_rom.bin` `795a9ffef91bbcdb...`, `bao_x4p_firmware.bin` `d904d2812f32d181...`), `fw/esp32c5_boot/` (`21/21` ASan+UBSan, `c5_companion_b2_ttink.bin` `e4b0eb7d5fcc4642...`, `c5_companion_b1_baoink.bin` `73fc8dd43dc169d7...`), `docs/publication/*.pdf`, and `15/17` Lean 4 proof suites.

### 2.2 Electrical & Firmware Verification of `PCAL6416A P1_3` Internal `100 kOhm` Sleep Pull-Down (`ttink_x4p_reve_prod_fw.c:2707-2776`, `ttink_x4p_reve_fw.c:1269-1347`)

- **Permanent Pull Enable (`PCAL_REG_PULL_EN1 = 0x0Fu`):**
  - Scanned every line of `fw/ttihp27a/ttink_x4p_reve_prod_fw.c` and `fw/ttihp27a/ttink_x4p_reve_fw.c`: `PCAL_REG_PULL_EN1 (0x47)` is programmed **once at boot** to `0x0Fu` and is **never** cleared (`0` writes of `0x07` anywhere in the codebase), ensuring all four inputs `P1_0..P1_3` always have an active `100 kOhm` internal pull resistor connected.
- **Pre-Sleep Mask & `100 kOhm` Pull-Down Switch (`PCAL_REG_PULL_SEL1 = 0x07u`):**
  - Before changing `PULL_SEL1`, firmware writes `PCAL_REG_INT_MASK1 (0x4B)` to `PCAL_P1_C5_WAKE_N | PCAL_P1_SD_CD_N = 0x88u` (when `wifi_off_sleep`) or `PCAL_P1_SD_CD_N = 0x08u` (when Wi-Fi stays ON), masking `P1_3` so switching `P1_3` from pull-up to pull-down with an inserted card cannot assert `INT#`.
  - Firmware then writes **`PCAL_REG_PULL_SEL1 (0x49) = 0x07u`**, keeping `100 kOhm` pull-UPs on `P1_0..P1_2` (`BTN_UP_N`, `BTN_DN_N`, `BTN_PWR_N`) while selecting `PCAL6416A`'s internal `100 kOhm` pull-DOWN to `VSS` on `P1_3` (`SD_CD_N`) per `docs/datasheets/PCAL6416A.pdf` §7.4.8 p. 15 Table 24, followed by flushing `INT_STATUS1` and `IN1`:
    1. **Empty microSD Slot (`J_SD.9` closed to `GND` via `<= 0.2 Ohm`):** Both terminals of `P1_3`'s `100 kOhm` pull-down sit at `0.00 V` -> **`0.00 uA` DC current, `P1_3` solidly clamped at `0.00 V`**.
    2. **Inserted microSD Card (`J_SD.9` mechanically open `>= 1,000 MOhm`):** `P1_3`'s `100 kOhm` internal pull-down discharges `C_node ~ 10-15 pF` (`tau ~ 1.0-1.5 us`) cleanly to **`0.00 V` (`VSS`)** -> **`0.00 uA` DC current, `0` floating CMOS input (satisfying `PCAL6416A.pdf` §9.1 p. 24 Note 1), `0` `Delta I_DD` shoot-through, and `0` spurious wakes**!
    3. **Board 2 Sleep Budget Impact:** Exactly **`0.00 uA`** added in both empty-slot and card-inserted states, preserving the itemized **`210.30 uA <= 250.0 uA`** Gate G10 deep-sleep current.
- **Wake Restoration & RC Recharge Margin (`delay_cycles(768u)` = `16.0 us`):**
  - Immediately upon wake, firmware reads `INT_STATUS1` and `IN1` (capturing the latched wake cause and releasing `INT#`), restores **`PCAL_REG_PULL_SEL1 = 0x0Fu`** (`100 kOhm` pull-UP on `P1_3` while `P1_3` is still masked in `INT_MASK1`), waits `768` cycles at `48.000 MHz` = **`16.0 us`** (even under worst-case `PCAL6416A.pdf` Table 34 p. 32 `R_pu(int)_max = 150 kOhm` and `C_node = 15 pF`, `tau_max = 2.25 us` -> `16.0 us = 7.11 * tau_max` -> `99.92%` recharge to `3.32 V`, crossing `V_IH = 0.7 * VDD = 2.32 V` in `< 2.8 us`), flushes `PCAL_REG_IN1` (latching `P1_3 = 1` and `P1_7 = 0` as the steady-state baseline), and restores `PCAL_REG_INT_MASK1 = 0x00u` cleanly without re-triggering `INT#`.

### 2.3 4-State SystemVerilog Open-Switch Model & 4/4 Dec-24 `4x2` Co-Simulation (`/tmp/r5_r8d_sim`, `44m54s`, `EXIT 0`)

- **4-State Physical NC Switch + `PCAL6416A` Pull Model (`sim/ttihp27a/tb_ttink_x4p_reve.sv#L308-L329`):**
  - Verified `pcal_p13_floating = sd_card_inserted && (pcal_pull_en1[3] !== 1'b1)` and `pcal_sd_cd_n = !sd_card_inserted ? 1'b0 : (pcal_pull_en1[3] === 1'b1) ? pcal_pull_sel1[3] : 1'bx;` with strict 4-state `(pcal_live_irq1 === 8'h00)` interrupt evaluation and per-cycle `p13_float_err` counting (`lines 2189-2190, 2226-2240, 2419, 2473`). Any regression that disables `PULL_EN1[3]` while a card is inserted immediately drives `1'bx` onto `pcal_p1_pins[3]` and fails the testbench.
- **Sandboxed From-Scratch Build & 4-Run Execution (`/tmp/r5_r8d_sim`):**
  - Rebuilt all `TTIHP27a` ELFs (`0` warnings, `Opt 9 C1` `2 MiB` XIP linker guard) and executed all `4/4` Dec-24 `4x2` (`Opt 9 + B2 + P1-2`) RTL & `657`-latch Post-PnR GLS suites:
    1. **Run A (Dec-24 RTL `0 ns`) & Run B (Dec-24 `657`-Latch Post-PnR GLS `0 ns`):** **`PASS`** (`1,836,377` cycles, **`DIFF_EMPTY`** byte-for-byte & cycle-for-cycle identical log SHA-256 `ff31a60a0e4b24f1...`, `slp_pd_p13=1`, `wake_pu_p13=1`, `p13_float_err=0`, `silent_c5_sleep_ok=1`, `sw_rst_rec=1`).
    2. **Run C (Dec-24 `657`-Latch Post-PnR GLS `19ns/6ns/2ns` Stress):** **`PASS`** (`1,836,377` cycles, `p13_float_err=0`, log SHA-256 `f2f6791c71014dc5...`).
    3. **Run D (Unmodified Shipped `20,244 B` `ttink_x4p_reve_prod_fw.bin`, Silent `ESP32-C5` Before Sleep):** **`PASS`** across **`18,595,155` cycles** (`slp_pd_p13=1`, `wake_pu_p13=1`, `p13_float_err=0`, `silent_c5_sleep_ok=1`, `wifi_off=1`, `axc_0v=1`, `slp_fout_off=1`, `axc_leak_err=0`, `prod_lifecycle_ok=1`, `D-TCM = 176 B`, log SHA-256 `f9bae742893645c6...`).
  - All `8/8` rebuilt ELFs (`ttink_x4p_reve_prod_fw.elf` `37,256 B` SHA-256 `691455004616ff5c...`), `.bin` payloads (`ttink_x4p_reve_prod_fw.bin` `20,244 B` SHA-256 `3af49a41efab2e02...`), and simulation logs matched the frozen package **bit-for-bit**.

### 2.4 Re-Sealed `266/266 <= std3` Lean 4 Proofs & Read-Only Parity Suites (`/tmp/r5_r8d_proofs`, `1m10s`, `EXIT 0`)

- Static hygiene passed across all `21` `.lean` files (`0` forbidden tokens).
- Fresh Lean 4 kernel builds in `/tmp/r5_r8d_proofs` verified `Ttihp27aProdElfHotProof.lean` (`6/6 <= std3`, `0` warnings, pinning `elf_sha=691455004616ff5c...` and bit-identical `310 B` `.text.hot` `02af3923510b778a...`) and `BaoInkX4ProTopSpec.lean` (`11/11 <= std3` + `255` across `16` suites = **`266/266 <= std3` theorems**, `0` warnings, `0` drift).
- Pure read-only verification suites: `verify_c_to_lean_parity.py --strict` (**`33/33` PASS**, including `R2K8c-L4` wording cleanup), `check_rev_e_contract_parity.py` (**`8/8` PASS**), and `ate_runner.py --self-test` (**`24/24` PASS**).

---

## 3. Round-8d Findings (`0` Critical, `0` High, `0` Medium, `1` Low Cosmetic Doc-Only)

### `R5-8D-L01` (`LOW` — Cosmetic Documentation / PDF Subtitle Only; Unchanged Carry-Over from `R5-8C-L01`)
- **Target:** `docs/publication/BaoInk_X4P_RevK_Schematics.pdf` (pp. 1, 5), `docs/publication/TTInk_X4P_RevK_Schematics.pdf` (pp. 1, 5), `fw/baochip1x/bao_x4p_board.h:6`
- **Title:** Cosmetic Sheet-1 cover block-diagram `I_CHG=500mA` label (`R_ISET=1.0k` sets `300 mA` on `BQ25185DLHR`), minor Sheet-5 passive value-label overlap, and `bao_x4p_board.h:6` `150 Ohm QOD` banner comment
- **Detail:** Unchanged non-blocking cosmetic note carried forward from `R5-8C-L01` (`docs/publication/*.pdf` and `fw/baochip1x/` were intentionally untouched in the surgical Round-8d delta): Sheet 1 Cover Block Diagram (`U_CHG: BQ25185DLHR`) of both schematic PDFs prints `I_CHG=500mA (R_ISET 1.0k)` / `I_CHG=500mA (1.0k)` whereas `R_ISET = 1.0 kOhm` sets `I_CHG = 300 mA` per TI `bq25185.pdf` p. 7 (`K_ISET = 300 A*Ohm`); Sheet 5 (`p. 5`) `C_FL_COMP_C/W` and `R_FL_SET_C/W` value strings slightly overlap `GND`/`EPAD` pin labels; and `fw/baochip1x/bao_x4p_board.h:6` comment cites `150 Ohm QOD` (`TPS22919DCKR` is `24 Ohm typ`). Zero impact on CAD, Gerbers, BOMs, firmware behavior, co-simulation, or formal proofs.

---

## 4. Remaining External Pre-Fab / Pre-Tapeout / Production Checkpoints

1. **`LAY-22` (Both Boards — Fab Controlled-Impedance Coupon & TDR):** Request PCB fab controlled-impedance coupon & TDR report confirming `50 Ohm +/- 10%` RF CPWG (`51.17 Ohm` B1 / `51.08 Ohm` B2 calc) and `90 Ohm +/- 10%` USB 2.0 differential impedance (`86.68 Ohm` B1 / `88.34 Ohm` B2 calc).
2. **`HDI-CAM` (Board 1 `pcb_bao1x_c5`):** Confirm 6-layer `2+2+2` `1080_HDI` VIPPO and 3-step microvia/buried drill mapping (`40` `L1-L2`, `35` `L2-L3`, `13` `L3-L4`) with JLCPCB/NextPCB CAM prior to Board 1 fabrication.
3. **`U_TT-SDF` (Board 2 `TTIHP27a` Silicon):** Execute back-annotated 3-corner (`nom`/`slow`/`fast`) post-detail-route SPEF/SDF gate-level timing signoff on `FINAL_TAPEOUT_CANDIDATE_V1` prior to `TTIHP27a` shuttle close.
4. **`PROD-KEY` (Board 1 Production Security):** Replace `--dev-sim-keys` bring-up keys with air-gapped HSM signing for `x4p1`, obtain Baochip OEM countersigning for `Stage-A` (`0x6006_0000`), and execute one-way ACRAM revocation of public upstream `boot1` Slot 3 (`'dev '`) prior to mass production.
5. **`DVT-COLD-32K` (Board 1 DVT Cold-Start Check):** Verify `ESP32-C5` `LP_CLKRST` `32.768 kHz` cold-start settling (`<= 500 ms`) on `Y_C5_32K` (`X1A0000610006` + `2x 10 pF`, `CL = 7.0 pF`) at `-10..0 C` during DVT bring-up, or populate AVL second source `Micro Crystal CM7V-T1A-32.768kHz-7pF-20PPM-TA-QC`.
