# Round 8d (Rev K) — Independent Surgical Delta Confirmation (R1)

| Field | Value |
|---|---|
| Reviewer | **R1** |
| Model | `opus-5.5-max` |
| Round | `8d_revk` (single-fix delta: `PCAL6416A P1_3` sleep pull-down) |
| Date (UTC) | 2026-12-26 |
| Package | `/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb` (declared frozen) |
| Baseline | My Round-8c end manifest (`reviews/round8c_revk_r1_opus_5_5_max.{md,json}`: 0 C / 1 H / 0 M / 12 L) |

## 0. Verdict

**Verdict scale (same as Rounds 8–8c).** FAIL means an open CRITICAL, or an open HIGH that stops the item working as delivered. CONDITIONAL_PASS means no such blocker: MEDIUM/LOW findings and/or bring-up checkpoints remain. PASS means nothing above LOW and no outstanding checkpoint.

| Scope | Verdict | What drives it |
|---|---|---|
| **Board 1** (`BAOINK-X4P REV K`) | **CONDITIONAL_PASS** | Byte-identical to 8c. LOWs only, plus the HDI-fab (PRE-FAB) and PB15 checkpoints. |
| **Board 2** (`TTINK-X4P REV K`) | **CONDITIONAL_PASS** | Byte-identical to 8c. LOWs only, plus bench bring-up gates. |
| **Drivers, bootloaders, co-sim, proofs** | **CONDITIONAL_PASS** | **R1R8c-H1 is closed.** Both TT firmwares now keep `PULL_EN1 = 0x0F` permanently. In sleep they mask P1_3 first, then select the PCAL **pull-down** on P1_3. That gives 0 V and 0 µA in both slot states, with no floating input. On wake they restore the pull-up, wait 16 µs, flush and unmask. Rebuild, co-sim (with a new physical float model), Lean and checkers all reproduce. Only carried LOWs and silicon/bench checkpoints remain. |
| **Overall** | **CONDITIONAL_PASS** | **0 CRITICAL, 0 HIGH, 0 MEDIUM, 12 LOW** (all carried). The remaining gates are hardware bring-up: G10 sleep SMU with a card inserted **and** with an empty slot, C5 silicon, the B2 bootstrap bench test, HDI-CAM and SDF-GLS. |

---

## 1. Method and no-write proof

- **Snapshot.** At the start I hashed every package file with SHA-256 (957 files) and recorded all mtimes (`/tmp/r8d1/`).
- **Delta vs my Round-8c end manifest:** **66 files changed** (28 of them Verilator `obj_rtl_vl/` build products), **4 added** (other reviewers' 8c reports), **0 removed.**
- **"Unchanged" claims confirmed by hash:**
  - **0 changes** in `pcb_bao1x_c5/`, `pcb_tt27a_c5/`, `pcb_common/`, `pcb/`, `fw/baochip1x/`, `fw/esp32c5_boot/`, `docs/publication/` and `fw/ttihp27a/build/x4pro_companion_fw.*`.
  - The only `.lean` changes are `Ttihp27aProdElfHotData.lean` and `TopSpecProvenanceData.lean` (`BaoInkX4ProTopSpec.lean` unchanged).
- **Sandboxing.** Checkers and the full Lean suite ran in `systemd-run … bwrap --ro-bind / / --bind /tmp /tmp --overlay-src $PKG --tmp-overlay $PKG`. The co-sim ran on a separate full `/tmp/r8d1/pkgsim` copy. I used no subagents.

## 2. R1R8c-H1 closure (== R2K8c-M1 == R3-8C-M1 == R5-8C-M01)

Source review of `ttink_x4p_reve_prod_fw.c` and `ttink_x4p_reve_fw.c` (8c → 8d diff):

| Requirement | Evidence | Status |
|---|---|---|
| `PULL_EN1` bit 3 never cleared | 0 occurrences of `PCAL_REG_PULL_EN1, 0x07u` in either `.c`. The only `PULL_EN1` write left is the init `0x0F`. | ✓ |
| P1_3 masked **before** the pull change | Wi-Fi-off path: `pcal_set_out0()` (masks P1_7 before cutting the rail, as in 8b), `EXT=0xC0`, then `INT_MASK1 = 0x88`. Wi-Fi-on path: `INT_MASK1 = 0x08`. Then `PULL_SEL1 = 0x07`. | ✓ |
| Defined level, 0 µA, both slot states | PCAL6416A §7.4.8: a `PULL_SEL` bit of 0 selects the 100 kΩ **pull-down**. Empty slot: the NC switch closes P1_3 to GND, so pull-down and GND sit at 0 V and no current flows. Card inserted: the switch is open and the pull-down holds 0 V, again 0 µA. P1_4..P1_7 pull-enables stay 0, so their select bits have no effect. | ✓ |
| Latched transition flushed before WFE | Step 4 reads `INT_STATUS1` + `IN1` after the pull-down write. Each I²C transaction is ≫ τ = 100 kΩ × ~10 pF ≈ 1 µs. The masked 1→0 change on P1_3 (card inserted) is therefore cleared, and there is no INT#. | ✓ |
| Wake ordering | The wake source is captured first (`INT_STATUS1`, `IN1`). Then `PULL_SEL1 = 0x0F`, then `delay_cycles(768)` = 16.0 µs at 48 MHz. Worst-case τ is 150 kΩ × ~15 pF = 2.25 µs, so this is ≥ 7τ. Then an `IN1` flush (clears the 0→1 latch on P1_3), then `INT_MASK1 = 0x00`. | ✓ |
| Card events while asleep | P1_3 is masked and both slot states read 0, so insertion or removal neither wakes the device nor draws current. The card state is re-read with the pull-up restored on the next SD access (`sd_spi_power_on_and_init()` reads `IN1` afresh). | ✓ (by design) |
| Side effect checked | On wake `INT_MASK1 = 0x00` now also unmasks P1_7 while Wi-Fi is off. A4 is held statically at 0 V by the AXC 71 kΩ pull-down, so nothing changes after the flush and no INT#. The next sleep re-masks it (0x88). | benign |

**Build check.** `ttink_x4p_reve_prod_fw.bin` **20,244 B `3af49a41…`**, ELF **37,256 B `69145500…`**. `.text.hot` = 310 B, and its extracted SHA is **`02af3923…`** (bit-identical). `.bss`/D-TCM 176 B. `Ttihp27aProdElfHotData.lean` pins `69145500…` and `02af3923…`. The co-sim runner's rebuild of all three TT images is byte-identical (§3).

**Regression guards (verified in the scripts):**
- `verify_c_to_lean_parity.py` now requires `PCAL_REG_PULL_SEL1, 0x07u` and `0x0Fu` plus P1_3 in an `INT_MASK1` write, and **fails** if any `PCAL_REG_PULL_EN1, 0x07u` exists.
- `check_rev_e_contract_parity.py` rejects `PULL_EN1=0x07` in the P1_3 contract note.

## 3. Co-simulation (re-run on `/tmp/r8d1/pkgsim`)

**TB change.** The constant `pcal_sd_cd_n` is replaced by a physical model:
- `pcal_sd_cd_n = !sd_card_inserted ? 0 : (pull_en1[3] ? pull_sel1[3] : 1'bx)`.
- `p13_float_err` increments whenever `sys_rst_n && cfg0 == 0x00 && sd_card_inserted && !pull_en1[3]`.
- `wake_int_n_pin` now uses `===`.
- New checks: sleep requires `pull_en1 == 0x0F`, `pull_sel1 == 0x07`, `int_mask1 & 0x08` and `p13_float_err == 0`; wake requires `pull_sel1 == 0x0F` and `int_mask1 == 0x00`.
- By inspection of the TB logic, this model would flag the Round-8c firmware: `PULL_EN1 = 0x07` with the card inserted gives X and `p13_float_err > 0`. I did not re-run 8c against it.

| Run | Result | Cycles | Key fields |
|---|---|---|---|
| A — RTL | **PASS** | **1,836,377** | `slp_pd_p13=1 wake_pu_p13=1 p13_float_err=0 silent_c5_sleep_ok=1 wifi_off=1 axc_0v=1 slp_fout_off=1 … sw_rst_rec=1` |
| B — GLS 0 ns | **PASS** | **1,836,377** | Identical stage line to Run A (`slp_pd_p13=1 wake_pu_p13=1 p13_float_err=0 … sw_rst_rec=1`) |
| C — GLS stress | **PASS** | **1,836,377** | Same, including `p13_float_err=0`, `sw_rst_rec=1` |
| D — prod hex, silent C5 | **PASS** | **18,595,155** | `slp_pd_p13=1 wake_pu_p13=1 p13_float_err=0 silent_c5_sleep_ok=1 fat32_turn=1 wireless_turn=1 ceil_1p75m_nak=1 prod_lifecycle_ok=1` |

**Run A vs Run B: `DIFF_EMPTY`.** All 4 regenerated logs are **byte-identical to the delivered** `sim/ttihp27a/reve_*_cosim.log`. `ttink_reve_cosim_results.json` reports 4/4 runs, `overall_pass` true and **23/23** `rev_k_closures` true, including the new `r1r8c_h1_r2k8c_m1_pcal_p13_pulldown_0x07_sleep_zero_float_and_0x0f_wake_restore_across_all_4_runs`. The wall clock was 2,609 s. The runner rebuilt all three TT images (`x4pro_companion_fw`, `ttink_x4p_reve_fw`, `ttink_x4p_reve_prod_fw` `.elf/.bin/.hex`); all are byte-identical to the delivered ones.

## 4. Lean, parity, contract, ATE, `pcb_common`

- **Lean:** full re-run in overlay. All 15 suite runners and `run_all_proofs.sh` return rc=0 (the silicon-kernel suites take 1,374 s and 1,397 s).
  - Result: **"M6 TopSpec 11/11 ≤ std3 + 255 across 16 suites = 266"**, 0 warnings, 0 drift, static hygiene PASS.
  - The regenerated `TopSpecProvenanceData.lean` is byte-identical to the delivered one.
  - The sandboxed extractor regenerates `Ttihp27aProdElfHotData.lean` byte-identically.
  - All 14 suite theorem lists are identical; `ereader` differs only in timestamp/elapsed.
- **Checkers (in overlay):**
  - parity **PASS=33/33** (DRIFT 0, FAIL 0, SKIP 0);
  - contract **8/8**;
  - ATE `--self-test` **24/24**;
  - `test_pcb_common.py` **31/31** adversarial mutations caught (clean board 117/14/1/0);
  - **0 package files written by me**: the overlay-diff list contains only other reviewers' `round8d_*` reports.

## 5. Findings

**No CRITICAL, HIGH or MEDIUM findings.** All 12 LOWs are carried. Every artifact they concern is byte-identical to 8c, except R1R8b-L6, which narrowed this round.
- **R1R8c-L1:** Wi-Fi power-down robustness. There is no WAKE pulse before PREPARE_OFF; U0TXD is parked even when the send fails; `g_wifi_sync_active` latches on a stalled transfer; TT idle sleep cuts the C5 rail regardless of USB activity.
- **R1R8b-L1:** the 730.3 µA iTWT figure is unsupported and no longer reachable.
- **R1R8b-L2 (B1 part):** the 70.6 µA empty-slot current through `R_SD_CD_PU` is unbudgeted. The B2 part is now cleanly closed.
- **R1R8b-L3:** courtyards cross the routed outline (B1 4 footprints, B2 10; maximum 0.236 mm).
- **R1R8b-L4:** 32 kHz robustness.
- **R1R8b-L5 (partial):** double TT reset; no runtime Wi-Fi re-enable path.
- **R1R8b-L6 (narrowed):** the TB now models the float physically, but every run uses `sd_card_inserted = 1`, so the empty-slot branch is never simulated. The C5 is still behavioural.
- **R1R8b-L7:** the definitional Lean bootstrap theorem.
- **R1-L21, R1-L23r, R1-L27, R1-L28.**

## 6. Remaining checkpoints

1. **SLEEP-SMU G10 (bench):** B2 autonomous silent-C5 sleep ≤ 250 µA with a card **inserted** and with the slot **empty**, and no spurious INT#. B1 Power-Down with and without a card.
2. **SD-CD-POLARITY-HW:** on both boards, DMM and firmware readback: HIGH with a card, LOW when empty.
3. **B2-BOOTSTRAP-HW:** POR / SW_RST / SW_PROG / sleep `WIFI_SW_ON`; SW_RST recovery; blank-C5 provisioning.
4. **C5-SILICON:** UART0 + CTS, SYSTIMER, 5 s auto-off including the failure path, OSC_SLOW with real FOUT, B1 XTAL32K.
5. **B1-ITWT / BOOT-CHAIN:** PB15 retention.
6. **HDI-CAM (B1 PRE-FAB)**, U1 ballmap, LAY-22, RF-VNA, SDF-GLS (R1-L27), courtyard DFM (R1R8b-L3).

## 7. Final integrity (read-only proof)

Re-hash at ~01:20Z, before writing my two files:
- All 957 start-snapshot files are present: **0 content changes, 0 removals, 0 mtime changes.**
- The only new files are other reviewers' Round-8d reports: `reviews/round8d_revk_r3_gemini_4_neon.{md,json}` and `reviews/round8d_revk_r4_gemini_4_hydrogen.{md,json}`.
- None of my overlay, copy or rebuild runs wrote to the package.

I re-ran the same check after writing `reviews/round8d_revk_r1_opus_5_5_max.{md,json}` (script: `/tmp/r8d1/integrity.sh`).

## 8. Counts

**0 CRITICAL / 0 HIGH / 0 MEDIUM / 12 LOW.** Closed this round: **R1R8c-H1** (== R2K8c-M1 == R3-8C-M1 == R5-8C-M01).
