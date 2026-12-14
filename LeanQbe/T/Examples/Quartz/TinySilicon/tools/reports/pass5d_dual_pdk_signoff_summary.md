# `TV0Bio-Harvard` Pass-5D Specification & Dual-PDK Stage-C Signoff Summary

Self-contained reference for the **Pass-5D** (`A1 + A2 + B + C(bioHiEn) + F + D0 + D1`, `1,264` Pure-FFs)
architectural feature set, mandatory software/ABI rules, and the Dual-PDK Stage-C signoff gate matrix
targeting both **`TTIHP27a` (`ihp-sg13cmos5l`, 4-Metal)** and **`ihp-sg13g2` (5-Metal)**.

---

## 1. Pass-5D Feature Specification (`1,264` Pure-FFs, `0` Latches, `0` `nor4_1`)

Pass-5D adds **`+5` Pure-FFs** over Pass-5BC (`1,259 -> 1,264` Pure-FFs) while keeping **`0` latches**,
hardwired **`.A_DLY(1'b1)`**, **`0` `*_nor4_1` cells**, and **`100%` backward compatibility** on reset defaults:

| Feature ID | Register / Control Bit | Hardware Capability | FF Delta | Formal / Verification Property |
| :--- | :--- | :--- | :---: | :--- |
| **`A1`** | `QSPI_CACHE_CFG[12]` (`rawCsHold`) | Keeps `CS1#` or `CS2#` asserted across consecutive `RAW_SPI` transactions with `dataReg`/`xferSize` survival across `DONE -> IDLE`; enforces `>= 1` `PRE_CS` dead-time cycle on every `CS_a -> CS_b` switch and hardware `t_CSH >= 1 T_clk` on `CPOL=1` release in `IDLE`. | `+1` gated (`qspiCfg[7]`) | `T4` Flash RO & `R7` 3-way CS# mutex unconditional; `t_CSH >= 1 T_clk` proven by `qspiHarvard_rawCsHold_cpol1_tCsh_safe`; verified by `S1a..S1e` in [tb_pass5d_verify.sv](../verify/tb_pass5d_verify.sv). |
| **`A2`** | `sb`/`sh`/`sw` on `QSPI_RAW_SPI` | Gated on `rawCsHold`: `0` forces legacy 8-bit (`sw` sends low byte); `1` enables native 8-bit (`sb`), 16-bit LE (`sh`), and 32-bit LE (`sw`) MSB-first wire bursts with matching `lbu`/`lhu`/`lw` LE byte-swapped readback. | `+0` | Verified across `sb+lbu`, `sh+lhu`, `sw+lw` unbroken 7-byte (56-edge) `CS2#` and 3-byte (24-edge) `CS1#` `CPOL=1` frames (`S1a..S1c`). |
| **`B`** | `IO_CFG[16:9]` (`uioBioEn`) in `bootPort == 00` | Frees `uio[7:6]` (`CS2#`/`CS1#`) for BIO-Light drive/read when `CS1#/CS2#` are idle HIGH while unconditionally T4-locking `uio[5:0]` (`uio_oe[5:0] == 6'b001001` at idle). `bootPort == 11` (Safe-Boot) locks all `uio[7:0]` (`uio_oe == 8'hC9` at idle). | `+0` | Acyclic `effUioBioEn` from registered `cs0/1/2ActQ`; verified in `S3a/S3b` (`bootPort=00`) & `S3c` (`bootPort=11`). |
| **`C`** | `IO_CFG[27]` (`bioHiEn`, resets `0`) | Extends `bioOut` to 11 bits (`bioOut[10:0]`); when `bioHiEn = 1`, maps unmasked 1-cycle `bioOut[10:9]` (`x21`/`x22`/`x23`) onto `uo_out[7:6]` independent of `bioMask` and `uio[7:6]`. `dacPwmEn` (`uo_out[7]`) and `adcFbEn` (`uo_out[6]`) keep top priority over `bioHiEn`. | `+3` gated (`bioOut[10:9]` + `bioHiEn`) | `bioHiEn = 0` keeps 100% Pass-5BC `tb_biopio_exti_hard.sv` compat; verified in `S4a/S4b/S4c` with 1-cycle toggle burst & `x22`/`x23` readback. |
| **`F`** | `QSPI_CACHE_CFG[11]` (`rxLate`) on `RAW_SPI` | Extends `rxLate = 1` capture window to `RAW_SPI` `CPHA = 0` Modes 0 & 2 (`+1 T_clk` at `slowDiv = 0`, `+2 T_clk` at `slowDiv = 1`), leaving `CPHA = 1` Modes 1 & 3 unperturbed. | `+0` | Verified at `0 ns` and `19.0 ns` RT + `2 ns` `t_V` (`21 ns > 20 ns` half-cycle @ `50 MHz /2`) + `CPHA = 1` non-regression (`S2`). |
| **`D0`** | `qwait 0xF` (`WAIT_UIO_HIGH`) | Stalls until `((~uioLowSync2) & extiMask) != 0` or `timerWake == 1` (mirrors `qwait 0x7` `WAIT_UIO_LOW`). | `+0` | Verified non-vacuously with `uio_in = 0xF7` (`bioMask = 0x08`) + timer deadline escape (`S5`). |
| **`D1`** | `IO_CFG[26]` (`edgeSrcUio`, resets `0`) | Selects `uio_in` (2-FF AON-synchronized) instead of `ui_in` as edge source for `qwait 0x3` (`WAIT_UIO_EDGE`), `qwait 0xB` (`WAIT_UIO_RISE`), and deep `WFI` AON pin-edge wake (`+0` AON FFs). | `+1` gated (`edgeSrcUio`) | Verified across `edgeSrcUio = 0/1`, `qwait 0x3/0xB`, and non-vacuous (`>= 45`-cyc) deep `WFI` wake (`S6a..S6c`). |

### Pure-FF Bank Budget (`1,264` Total)

- **Always-On (`clk`) Bank:** **`171` FFs** (`103` `wfe` + `68` `timer`, unchanged from Pass-5BC; `+0` AON FFs).
- **Main-Gated (`gclk`) Bank:** **`1,093` FFs** (`1,088` Pass-5BC + `2` `core.bioOut[10:9]` + `2` `pinmux.{edgeSrcUio,bioHiEn}` + `1` `qspiCfg[7]=rawCsHold`).
- **Latch Count:** **`0`** (enforced by [synth_p5d_dual_pdk.py](../synth/synth_p5d_dual_pdk.py)).

---

## 2. Mandatory Pass-5D Software & ABI Bring-Up Rules

1. **`A1` (`CPOL = 1` with `rawCsHold = 1`, `[R84-H1]`):**
   Releasing `CS1#`/`CS2#` via `QSPI_CACHE_CFG` (`rawCsHold = 0`) in `IDLE` guarantees hardware
   **`t_CSH >= 1 T_clk`** (`20 ns` at `50 MHz`, formally proven by `qspiHarvard_rawCsHold_cpol1_tCsh_safe`
   and verified under `±3 ns` / `+6 ns` lane skew in [tb_pass5d_verify.sv](../verify/tb_pass5d_verify.sv)).
   Firmware **must keep `CPOL = 1` `rawCsHold = 1` burst loops I-cache resident** (aligned inside a single
   `128 B` line or locked via `icMode = 1`) and **release via `IDLE` (`rawCsHold = 0`) before switching
   `CPOL = 1 -> 0` or triggering an uncached Flash/PSRAM miss**.
2. **`B` (`uioBioEn[7:6]` on `bootPort == 00`, `[R87-M1]`):**
   Enable **`uioBioEn[6]` / `[7]` ONLY when the corresponding PSRAM (`CS1#` / `CS2#`) is unpopulated
   or jumper-disconnected**. Because `stockEn6`/`stockEn7` do not gate on `flashCsN` and immediately
   re-assert BIO-Light during `DESEL`, driving `uioBioEn[7:6] = 1` with a populated PSRAM risks
   holding `CS1#`/`CS2#` LOW concurrently with Flash `CS0#` and violating `t_SHSL` during `DESEL`.
3. **`D1` (`IO_CFG[26] = edgeSrcUio`, `[R83-L1]` / `[R87-M2]`):**
   Write **`WFE_CFG[3] = 1` (`clearCause`) *after* toggling `edgeSrcUio`** whenever
   `wakePinMask != 0` (or clear `wakePinMask` first before switching `edgeSrcUio`) so the 1-cycle
   `ui_in` / `uio_in` bank switch (`edgeCur ^^^ uiPrev`) does not latch sticky `wakeCause[1] = 1`
   and silently bounce the next `WFI`.
4. **Reset & `ena` Discipline (`Track S4`):**
   Keep `ui_in[7:6]` boot straps stable across `rst_n` release, and always assert `rst_n = 0` when
   toggling Tiny Tapeout tile-select `ena` `1 -> 0 -> 1`.

---

## 3. Dual-PDK Stage-C Signoff Gate Matrix

Both portable Stage-C runners under [tools/signoff/](../signoff/) enforce identical zero-waiver physical,
timing, PDN/IR, and GLS signoff gates tailored to each target's metal stack:

| Gate Category | `TTIHP27a` (`ihp-sg13cmos5l`, 4-Metal) — [signoff_ttihp27a_cmos5l.py](../signoff/signoff_ttihp27a_cmos5l.py) | `ihp-sg13g2` (5-Metal Wave-5) — [stagec_signoff_sg13g2.py](../signoff/stagec_signoff_sg13g2.py) |
| :--- | :--- | :--- |
| **Detailed Routing Step** | `OpenROAD.ClampedM4DRT` ([clamped_m4_drt.tcl](../signoff/clamped_m4_drt.tcl), `Metal1-Metal4`, `[R88-C1]` Part-A Pre-DRT `FIRM` decap reservation + `DPL-0036` catch fallback, `TopMetal1 == 0`, `Metal5 == 0`) | `OpenROAD.ClampedTopMetal1DRT` ([clamped_topmetal1_drt.tcl](../signoff/clamped_topmetal1_drt.tcl), `Metal2-TopMetal1`, `TopMetal2 == 0` GDS & DEF) |
| **M1-Safe Decap/Fill Stage (`[R88-C1]`/`[R90-C1]`/`[R90-M2]`)** | `OpenROAD.M1SafeFillInsertion` ([m1_safe_fill.py](../signoff/m1_safe_fill.py), DEF `RECT` parser, zero `dec.getRect()`, `halo_dbu = 250`, two-pass `dbBlockage`, fail-closed `audit_inst_overlaps == 0`), hard-gating `decap_m1_comb_overlap == 0` (`m1_fill_ok`) AND `left_decap_nom_pf >= 12.0 pF` (`left_decap_ok`, `[R90-M2]`) | `OpenROAD.M1SafeFillInsertion` ([m1_safe_fill.py](../signoff/m1_safe_fill.py) defense-in-depth, DEF `RECT` parser, `halo_dbu = 250`, two-pass `dbBlockage`), hard-gating `decap_m1_comb_overlap_0` in `gates` & `all_gates_pass` |
| **Antenna & PG Connect** | `repair_antennas sg13cmos5l_antennanp -ratio_margin 20` + unconditional `global_connect` (`u_sram VDD!/VDDARRAY!/VSS!`) | `repair_antennas sg13g2_antennanp -ratio_margin 20` + unconditional `global_connect` (`u_sram VDD!/VDDARRAY!/VSS!`) |
| **Post-Antenna Fanout Gate** | Pure-OpenDB `post_antenna_odb_fo_gt8 == 0` (stdcells + `BTerm` inputs; zero `sta::max_fanout_violation_count`) | Pure-OpenDB `odb_post_antenna_fo_gt8 == 0` (stdcells + `BTerm` inputs; zero `sta::max_fanout_violation_count`) |
| **RC-Scaled 3-Corner STA** | Split-OCV (`±10%` clk, `-10%/+5%` data), `1.38×` Slow / `1.00×` Typ / `0.704×` Fast + `fast_nom`, `set_max_fanout 8`, `--hold-uncert 0.20` (+ strict `0.25`/`0.35 ns` report) | Split-OCV (`±10%` clk, `-10%/+5%` data), `1.38×` Slow / `1.00×` Typ / `0.704×` Fast + `fast_nom`, `set_max_fanout 8`, `--hold-uncert 0.25` (+ strict `0.35 ns` report) |
| **Boundary-Fed 4-Regime PDN IR/EM** | `1.20 / 1.08 / 1.02 / 1.00 V` × `VPWR/VGND` (`< 1.0%`), DEF `PINS` only, `PSM-0038/39/43/69/78 == 0`, decap `>= 50.0 pF` nom / `>= 44.0 pF` PSP103 Slow | `1.20 / 1.08 / 1.02 / 1.00 V` × `VPWR/VGND` (`< 1.0%`) via [run_pdn_ir_audit_w5.py](../signoff/run_pdn_ir_audit_w5.py), `PSM-0038/39/69/78 == 0`, decap `>= 45.0 pF` nom / `>= 39.5 pF` PSP103 Slow |
| **DRC / XOR / LVS / Precheck** | `route__drc_errors == 0`, `non_sram_drt_0418 == 0`, `design__xor_difference__count == 0`, `klayout__drc_error__count == 0` (`RECOMMENDED=true`), `design__lvs_error__count == 0`, `antenna == 0` | `route__drc_errors == 0`, `e73_ihp_sg13g2_drc == 0`, `e73_antenna_drc == 0`, `e73_max_density == 0`, `magic_outside_sram == 0`, `design__xor_difference__count == 0`, `design__lvs_error__count == 0` |
| **Unified 3-Corner MTM SDF GLS** | [unified_gls_driver.py](../verify/unified_gls_driver.py) `--pdk sg13cmos5l --suite all --mode signoff --slow-ns 20.0` (`timeout=7200`, `SDF ERROR == 0`, `VVP Stop == 0`) | [unified_gls_driver.py](../verify/unified_gls_driver.py) `--pdk sg13g2 --suite all --mode signoff --slow-ns 20.0` (`timeout=7200`, `[R82-M1]` fixed, `SDF ERROR == 0`, `VVP Stop == 0`) |

---

## 4. Merged Wave M1b Baseline & Active Dual-PDK Stage-C Campaign Status

- **Merged Wave M1b Trunk Baseline (`e78a987bb` / `43f7c4e91`, Lean 4.38.0):**
  The Tier-0 (`<= std3`) **`1,264`-Pure-FF** (`171` AON + `1,093` gated, `0` latches) Pass-5D RTL
  and formal refinement/safety proofs (including `qspiHarvard_rawCsHold_cpol1_tCsh_safe`) are landed
  on `main`. Wave-3 `tb_pass5d_verify.sv` (`4/4` passes, `6/6` scenarios `S1..S6`, `0 ns` & `19 ns` RT
  + `6 ns` skew, `0` errors, `0-X`) passed on both `ihp-sg13cmos5l` and `ihp-sg13g2`.
- **Completed Pass-5D Pre-Tapeout Verification Milestones:**
  - **`26/26` Pass-5D RTL verification** + **`24/24` Pass-5D synth GLS** + **Dual-PDK `1,264`-FF
    Tier-1 Zero-Gap CEC synth verification** completed across `ihp-sg13cmos5l` and `ihp-sg13g2`.
- **Dual-PDK Wave M1c + M1e Stage-C Hardening Readiness (`[R91-H1]`):**
  - Portable dual-PDK synthesizer (`synth_p5d_dual_pdk.py`), M1-safe two-stage decap/fill hardening
    ([m1_safe_fill.py](../signoff/m1_safe_fill.py) with `[R90-C1]` DEF `RECT` parsing, `halo_dbu = 250`,
    two-pass `dbBlockage`, fail-closed `audit_inst_overlaps == 0`, `decap_m1_comb_overlap == 0`, and
    `LEFT`/`RIGHT` decap telemetry), Part-A Pre-DRT `FIRM` decap reservation + `DPL-0036` catch fallback
    ([clamped_m4_drt.tcl](../signoff/clamped_m4_drt.tcl)), both hardened Stage-C signoff runners
    ([signoff_ttihp27a_cmos5l.py](../signoff/signoff_ttihp27a_cmos5l.py) hard-gating `m1_fill_ok` &
    `[R90-M2]` `left_decap_ok >= 12.0 pF`; [stagec_signoff_sg13g2.py](../signoff/stagec_signoff_sg13g2.py)
    + [run_pdn_ir_audit_w5.py](../signoff/run_pdn_ir_audit_w5.py) with `M1SafeFillInsertion` defense-in-depth
    and `decap_m1_comb_overlap_0`), Pass-5BC/Pass-5D verification suites (`gen_pass5d_fw.py`,
    `tb_pass5d_verify.sv`, `run_pass5d_all.sh`, `gen_biopio_hard_fw.py`, `tb_biopio_exti_hard.sv`,
    `unified_gls_driver.py`), and Silicon-Risk `S1–S5` + Pass-5D ABI (`[R87-M1]`/`[R87-M2]`) reports are
    staged and `scripts/preflight.sh`-verified.
  - Final Stage-C metric tables and post-P&R netlist SHA-256 digests for the `1,259`-FF (`ihp-sg13g2` Wave-5) and
    `1,264`-FF (Pass-5D dual-PDK) runs will be appended in the closing Stage-C commit once DRT, OpenRCX STA,
    DRC/LVS/PDN-IR, 3-corner SDF GLS, and live Tier-1 Zero-Gap post-P&R certification complete on each target.
