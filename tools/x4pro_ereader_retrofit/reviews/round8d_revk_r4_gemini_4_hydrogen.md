# Independent Adversarial Round-8d (`8d_revk`) Final Surgical Delta Confirmation

- **Reviewer:** `R4` (`hydrogen-l-tf-high`)
- **Target Package (100% Frozen):** `/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb`
- **Verdict Summary:**
  - **Board 1 (`pcb_bao1x_c5`, `BAOINK-X4P REV K`):** `CONDITIONAL_PASS` (`0` CRIT, `0` HIGH, `0` MED, `0` LOW; 100% byte-identical to Round-8c; gated solely by physical pre-fab/pre-MP/DVT checkpoints `LAY-22`, `HDI-CAM`, `IPC-D-356A A01/A02`, `PROD-KEY`, `C5-ESPTOOL`/`D1-D7`/`RF-VNA-TUNE`)
  - **Board 2 (`pcb_tt27a_c5`, `TTINK-X4P REV K`):** `CONDITIONAL_PASS` (`0` CRIT, `0` HIGH, `0` MED, `0` LOW; 100% byte-identical to Round-8c; gated solely by physical pre-fab/pre-tapeout/DVT checkpoints `LAY-22`, `U_TT-SDF`, `IPC-D-356A A01/A02`, `C5-ESPTOOL`/`D1-D7`/`RF-VNA-TUNE`)
  - **Drivers, Co-Sim & Lean 4 Proofs (`fw/`, `sim/`, `proofs/`, `docs/`):** `PASS` (`0` CRIT, `0` HIGH, `0` MED, `0` LOW)
  - **Overall Verdict:** `CONDITIONAL_PASS` (`critical_count = 0`, `high_count = 0`, `medium_count = 0`, `low_count = 0`, **0 defects / 0 blockers**)

---

## 1. Verification of Unchanged Round-8c Artifacts & Updated Round-8d Binaries

All checks ran read-only (`python3 -B`) on `/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb` or isolated inside `/tmp/r4_8d_tt_out` under `systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400%`:

| Artifact / Suite | Observed SHA-256 / Independent Result | Status |
| :--- | :--- | :---: |
| `pcb_bao1x_c5/` (`netlist.json`, `bao1x_c5-IPC-D-356.ipc`) | `6ea0170a4056283d...` & `c6ba784be0b09a1d...` — **100% unchanged vs Round-8c** | **VERIFIED** |
| `pcb_tt27a_c5/` (`netlist.json`, `ttink_x4p_reve-IPC-D-356.ipc`) | `e7d0861a232e95cf...` & `bac6424fa49ff569...` — **100% unchanged vs Round-8c** | **VERIFIED** |
| `fw/baochip1x/` (`bao_boot0_rom.bin`, `bao_x4p_firmware.bin`) | `795a9ffef91bbcdb...` & `d904d2812f32d181...` — **100% unchanged vs Round-8c** | **VERIFIED** |
| `fw/esp32c5_boot/build/` (`c5_companion_firmware.bin`, `b1_baoink.bin`) | `e4b0eb7d5fcc4642...` & `73fc8dd43dc169d7...` — **100% unchanged vs Round-8c** | **VERIFIED** |
| `fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.bin` | `20,244 B`, `sha256=3af49a41efab2e0237e02f4489dd9c0a3908ff30c8468c31f4bf58d71db0ec03` (`.elf` `37,256 B` `69145500...`, `.text.hot=310 B` `02af3923...`, `D-TCM=176 B`); sandbox rebuild exact SHA, `0` warnings | **PASS** |
| `fw/ttihp27a/build_reve/ttink_x4p_reve_fw.bin` | `9,384 B`, `sha256=572d0220d59246d42e3d694a57522216bce7eeb5b94d53003fadf7de91c7d36f`; sandbox rebuild exact SHA, `0` warnings | **PASS** |
| `sim/ttihp27a/` (`sim_reve_rtl_vl` live Run A + GLS diff + Run D) | Live Run A PASS (`1,836,377` cyc, `slp_pd_p13=1`, `wake_pu_p13=1`, `p13_float_err=0`, `silent_c5_sleep_ok=1`); `diff -u` Run A vs Run B GLS empty; Run D `18,595,155` cyc PASS | **PASS** |
| `proofs/verify_c_to_lean_parity.py --strict` | `PASS \| PASS=33 DRIFT=0 FAIL=0 SKIP=0 / 33` (read-only) | **PASS** |
| `docs/check_rev_e_contract_parity.py` & `docs/ate_runner.py --self-test` | `8/8` checks (`0` mismatches, `0` files written) & `24/24` cases PASSED | **PASS** |
| Lean 4 Read-Only Check (`Ttihp27aProdElfHotProof` + `BaoInkX4ProTopSpec`) & Manifest | `6/6` + `11/11` `<= std3`; **`16/16` suite SHAs & `44/44` pinned artifact SHAs match (`bad=[]`, `266/266` total)** | **PASS** |

---

## 2. Surgical Verification of Round-8d `PCAL6416A P1_3` Pull-Down Fix (`R1R8c-H1` == `R2K8c-M1` == `R3-8C-M1` == `R5-8C-M01`)

1. **Firmware Source (`fw/ttihp27a/ttink_x4p_reve_prod_fw.c:2697-2776` & `ttink_x4p_reve_fw.c:1273-1350`):**
   - Verified `PCAL_REG_PULL_EN1 (0x47)` is kept permanently at `0x0Fu` across sleep and wake (zero `PULL_EN1 = 0x07u` writes exist anywhere in firmware).
   - Verified sleep entry masks `P1_3` in `PCAL_REG_INT_MASK1 (0x4B)` (`0x88u` when Wi-Fi OFF / `0x08u` when Wi-Fi ON), writes **`PCAL_REG_PULL_SEL1 (0x49) = 0x07u`** (selecting internal `100 kOhm` pull-DOWN on `P1_3` while preserving `P1_0..P1_2` button pull-UPs -> `0.00 V` solidly driven with `0.00 uA` DC current in both empty-slot and card-inserted states, zero floating CMOS input), and flushes `INT_STATUS1` + `IN1` before `do_wfi()`.
   - Verified wake recovery restores **`PCAL_REG_PULL_SEL1 (0x49) = 0x0Fu`**, delays `768` cycles (`16.0 us >= 15 us`, `> 10` `tau` of `100 kOhm x 10 pF`), flushes `PCAL_REG_IN1 (0x01)` to clear any pull-up transition latch, and restores `PCAL_REG_INT_MASK1 (0x4B) = 0x00u`.
2. **Testbench Float-Detector & 4/4 Co-Simulation (`sim/ttihp27a/tb_ttink_x4p_reve.sv:308-311, 2189-2204`):**
   - Verified physical Hirose `DM3NW` NC switch model (`pcal_sd_cd_n = !sd_card_inserted ? 1'b0 : (pcal_pull_en1[3] === 1'b1) ? pcal_pull_sel1[3] : 1'bx`) increments `p13_float_err` whenever `sd_card_inserted && pcal_pull_en1[3] !== 1'b1`.
   - Verified live Run A (`1,836,377` cyc) and Run D (`18,595,155` cyc) both report `slp_pd_p13=1`, `wake_pu_p13=1`, `p13_float_err=0`, `silent_c5_sleep_ok=1`, `axc_leak_err=0`, and `prod_lifecycle_ok=1`, with empty `RTL == GLS` diff.
3. **Contracts, Parity & Proofs (`proofs/`, `docs/`):**
   - Verified `33/33` strict read-only C-to-Lean parity (incl. updated `R2K8c-L4` check labels), `8/8` contract parity, `24/24` ATE self-test, direct `lean` compilation of M3b (`6/6`) + M6 (`11/11`) `<= std3`, and `44/44` pinned SHA-256 digests (`266/266` total theorems).

---

## 3. Remaining Physical Pre-Fab, Pre-Tapeout, Pre-MP & DVT Checkpoints

- **`LAY-22` (Board 1 & Board 2, Pre-Fab / Pre-SMT):** Physical 1:1 print of `checksheet_1to1.svg`, donor flex/IC overlay sign-off, and mandatory post-depaneling flush sanding/routing of the 4 outward `<= 0.35 mm` mouse-bite tabs to `62.80 x 45.50 mm`.
- **`HDI-CAM` (Board 1, Pre-Fab):** Written fab CAM confirmation of `0.050 mm` microvia/buried annular rings across `88` stacked `2+2+2` HDI drills (`40` `L1-L2`, `35` `L2-L3`, `13` `L3-L4`) under `U1` plus `IPC-TM-650 2.6.26` / `IPC-6012` IST coupon qualification.
- **`IPC-D-356A A01/A02` (Both Boards, Pre-Fab E-Test):** Confirm `A01`=top / `A02`=bottom surface-access code convention with E-test vendor before fixture generation.
- **`U_TT-SDF` (Board 2 Silicon, Pre-Tapeout):** Generate post-DRT slow/typ/fast `.sdf` timing files for `V1_C5_NO6` `657`-latch netlist (`tt_um_tv0bio_harvard`) and run back-annotated timing GLS (`functional_unit_delay_gls_pending_post_grt_sdf: true`).
- **`PROD-KEY` (Board 1 Security, Pre-MP):** Replace engineering Slot 3 `developer::PUB` (`1c9beae3...58bb`) Stage-A signing via Baochip OEM countersigning/revocation (`BAO_STAGE_A_SIGN_KEY_FILE`), offline HSM signing for `x4p1` (`BAO_STAGE_B_SIGN_KEY_FILE`), and RRAM anti-rollback provisioning prior to MP.
- **`C5-ESPTOOL`, `D1-D7` Signoff & DVT Bench:** Verify 3-part `0xE9` (`chip_id=0x0017`) C5 bundles via native `esptool.py` on hardware (`esptool_cli_verified: false`), confirm `andreser` signoff on held `D1-D7` deferrals (`docs/TESTING_PLAN.md`), run physical bench ATE (`ate_runner.py`), and VNA-tune DNP RF pi-match shunts (`C_RF2G_SH1/2`, `C_RF5G_SH1/2`).
