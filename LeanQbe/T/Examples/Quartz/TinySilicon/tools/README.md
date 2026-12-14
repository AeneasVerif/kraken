# Tiny Silicon (`TV0Bio` & `TV0Bio-Harvard`) Verification, Synthesis & Dual-PDK Signoff Tools

Reproducible dual-PDK (`ihp-sg13cmos5l` `TTIHP27a` 4-Metal, `ihp-sg13g2` 5-Metal, `gf180mcuD`)
synthesis, CEC-preserving netlist optimization, Pass-5BC / Pass-5D firmware assembly, RTL &
3-corner MTM `$sdf_annotate` gate-level simulation, Stage-C physical signoff, 4-regime boundary-fed
PDN IR/EM auditing, standalone KLayout DRC, PPA/GE analysis, and live Tier-1 Zero-Gap post-P&R
certification for `SafeGuard`, `TV0Bio` v2/v3, and **`TV0Bio-Harvard`**.

## Directory Layout

- `tools/synth/` — Dual-PDK `sop_amap_N8` synthesis & netlist optimization:
  - [synth_p5d_dual_pdk.py](synth/synth_p5d_dual_pdk.py) — Portable dual-PDK synthesizer
    (`ihp-sg13cmos5l` + `ihp-sg13g2`; auto-adapts `*_lgcp_1`, enforces `.A_DLY(1'b1)`, exact
    `1,259`/`1,264` Pure-FFs, `0` latches, `0` `nor4_1`, and formal Lean cell-legality check).
  - [p0_netlist_opt_wave2.py](synth/p0_netlist_opt_wave2.py) — CEC-preserving netlist optimizer
    (`P0-A2` ICG flattening/bank splitting, `P0-B` balanced 3-level `rst_n` tree, `P0-C` `u_sram`
    `A_DOUT`/`A_BM` shielding, `--dfrbp-fuse`).
  - [tv0bio_harvard_sram_bb.v](synth/tv0bio_harvard_sram_bb.v) — `RM_IHPSG13_1P_*` blackbox header.
- `tools/signoff/` — Portable Stage-C physical signoff & PDN IR/EM runners:
  - [m1_safe_fill.py](signoff/m1_safe_fill.py) — `[R88-C1]`/`[R90-C1]`/`[R90-M2]` drop-in
    M1-wire-aware two-pass decap & fill insertion step (`OpenROAD.M1SafeFillInsertion`) for both
    `ihp-sg13cmos5l` and `ihp-sg13g2` (DEF `RECT` parser, zero `dec.getRect()`, `halo_dbu = 250`,
    two-pass `dbBlockage`, fail-closed `audit_inst_overlaps == 0` & `decap_m1_comb_overlap == 0`,
    `LEFT`/`RIGHT` decap telemetry).
  - [signoff_ttihp27a_cmos5l.py](signoff/signoff_ttihp27a_cmos5l.py) — `TTIHP27a`
    (`ihp-sg13cmos5l` 4-Metal `ClampedM4DRT` + `M1SafeFillInsertion`) Stage-C runner
    (`--hold-uncert 0.20`, `--slow-ns 20.0`, Pre-DRT `FIRM` decap reservation + `DPL-0036` catch
    fallback, hard-gated `decap_m1_comb_overlap == 0` & `[R90-M2]` `left_decap_nom_pf >= 12.0 pF`,
    `design__xor_difference__count == 0`, pure-OpenDB `post_antenna_odb_fo_gt8 == 0`, 4-regime
    boundary-fed Metal4 PDN IR/EM, configurable `--drt-threads`).
  - [stagec_signoff_sg13g2.py](signoff/stagec_signoff_sg13g2.py) — `ihp-sg13g2` 5-Metal
    (`ClampedTopMetal1DRT` + `M1SafeFillInsertion` defense-in-depth) Stage-C runner
    (`--hold-uncert 0.25`, `--slow-ns 20.0`, `timeout=7200` GLS, `decap_m1_comb_overlap_0`,
    `TopMetal2 == 0` GDS & DEF, pure-OpenDB `odb_post_antenna_fo_gt8 == 0`, 4-regime PDN IR/EM).
  - [run_pdn_ir_audit_w5.py](signoff/run_pdn_ir_audit_w5.py) — 4-regime (`1.20/1.08/1.02/1.00 V`)
    boundary-fed `ihp-sg13g2` PDN IR/EM & real MOSCAP decap inventory audit.
  - Clamped DRT TCLs ([clamped_m4_drt.tcl](signoff/clamped_m4_drt.tcl) with `[R88-C1]` Part-A
    Pre-DRT `FIRM` decap reservation + `DPL-0036` catch fallback,
    [clamped_topmetal1_drt.tcl](signoff/clamped_topmetal1_drt.tcl)), PDN config
    ([pdn_cfg_tt_4x2_sg13g2.tcl](signoff/pdn_cfg_tt_4x2_sg13g2.tcl)), and split-OCV 20 ns SDCs
    ([signoff_cmos5l_20ns.sdc](signoff/signoff_cmos5l_20ns.sdc),
    [signoff_sg13g2_20ns.sdc](signoff/signoff_sg13g2_20ns.sdc)).
- `tools/verify/` — Pass-5BC & Pass-5D verification and unified 3-corner MTM SDF GLS suite:
  - [gen_pass5d_fw.py](verify/gen_pass5d_fw.py), [tb_pass5d_verify.sv](verify/tb_pass5d_verify.sv),
    [run_pass5d_all.sh](verify/run_pass5d_all.sh) — 4-pass, 6-scenario (`S1..S6`) Pass-5D suite
    with `0 ns` & `19 ns` RT + `6 ns` skew `CPOL=1` `t_CSH` assertions and generalized `CS_a -> CS_b`
    dead-time checking.
  - [gen_biopio_hard_fw.py](verify/gen_biopio_hard_fw.py),
    [tb_biopio_exti_hard.sv](verify/tb_biopio_exti_hard.sv) — 7-scenario Pass-5BC hardened
    BIO-PIO / EXTI / `qwaitClr` / 2-cycle AON pulse / 1-cycle fault-WFI regression suite.
  - [unified_gls_driver.py](verify/unified_gls_driver.py), [patch_sram_tacc.py](verify/patch_sram_tacc.py),
    [sanitize_sdf_for_iverilog_v2.py](verify/sanitize_sdf_for_iverilog_v2.py) — Portable 3-corner MTM
    `$sdf_annotate` GLS orchestrator supporting both `sg13cmos5l` and `sg13g2` (`SDF ERROR == 0`).
- `tools/reports/` — Compact campaign summaries:
  - [silicon_risk_s1_s5_summary.md](reports/silicon_risk_s1_s5_summary.md) — `Tracks S1–S5` digest
    (18-point `ngspice` switched-RC envelope, analog BOMs, Track `S3a/S3b` SOA citing frozen
    `results.json` SHA-256 `44f03e92...`, CDC metastability, 6T SRAM MC + `CLMUL` Toeplitz).
  - [pass5d_dual_pdk_signoff_summary.md](reports/pass5d_dual_pdk_signoff_summary.md) — Pass-5D
    feature specification (`1,264` Pure-FFs), mandatory software/ABI & board rules
    (`[R84-H1]`, `[R87-M1]` Feature `B` `uioBioEn[7:6]`, `[R87-M2]` Feature `D1` `edgeSrcUio`),
    `m1_safe_fill.py` Stage-C hardening (`[R88-C1]`/`[R90-C1]`/`[R90-M2]`), completed `26/26` RTL +
    `24/24` synth GLS + Dual-PDK `1,264`-FF Tier-1 Zero-Gap CEC synth verification, and dual-PDK
    Stage-C gate matrix.
- Top-level `tools/` legacy & shared scripts: `gen_firmware*.py`, `tb_tv0bio*.sv`,
  `run_harvard_sim.sh`, `run_3corner_sdf_gls.sh`, `run_pdn_ir_audit.py`, `run_signoff.sh`,
  `run_klayout_drc.sh`, `run_gls.sh`, `sanitize_sdf_for_iverilog.py`, `analyze_metrics.py`.

## EDA Environment

All portable scripts honor standard environment variables (or equivalent CLI flags):

```bash
export LIBRELANE_APPIMAGE="${LIBRELANE_APPIMAGE:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"
export PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
export TT_SUPPORT_TOOLS="${TT_SUPPORT_TOOLS:-}"   # optional tt-support-tools checkout for TT precheck
export GDSTK_PYTHON="${GDSTK_PYTHON:-}"           # optional Python binary with gdstk installed
```

## 1. Dual-PDK `sop_amap_N8` Synthesis (`tools/synth/synth_p5d_dual_pdk.py`)

Synthesizes `TV0Bio-Harvard` for `ihp-sg13cmos5l` (`TTIHP27a`) and/or `ihp-sg13g2` with hard
FF-count, zero-latch, zero-`nor4_1`, `.A_DLY(1'b1)`, and formal Lean cell-legality checks:

```bash
python3 LeanQbe/T/Examples/Quartz/TinySilicon/tools/synth/synth_p5d_dual_pdk.py \
  --rtl /tmp/tt_um_tv0bio_harvard.v \
  --pdk both \
  --expected-ffs 1264 \
  --out-dir /tmp/out_synth_p5d
```

## 2. Pass-5D & Pass-5BC Verification (`tools/verify/`)

Run the full Pass-5D 6-scenario (`S1..S6`) and Pass-5BC 7-scenario BIO-PIO/EXTI suites:

```bash
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/verify/run_pass5d_all.sh \
  --pdk both \
  --c5-rtl /tmp/tt_um_tv0bio_harvard_p5d_cmos5l.v \
  --g2-rtl /tmp/tt_um_tv0bio_harvard_p5d_sg13g2.v \
  --out-dir /tmp/out_pass5d_verify
```

Or run unified 3-corner MTM `$sdf_annotate` GLS directly on a post-P&R LibreLane run:

```bash
python3 LeanQbe/T/Examples/Quartz/TinySilicon/tools/verify/unified_gls_driver.py \
  --pdk sg13g2 \
  --run-dir /tmp/signoff_run \
  --suite pass5d \
  --mode signoff \
  --slow-ns 20.0 \
  --jobs 6 \
  --out-dir /tmp/gls_sg13g2
```

## 3. Dual-PDK Stage-C Physical Signoff (`tools/signoff/`)

```bash
# TTIHP27a (ihp-sg13cmos5l, 4-Metal ClampedM4DRT + M1SafeFillInsertion)
python3 LeanQbe/T/Examples/Quartz/TinySilicon/tools/signoff/signoff_ttihp27a_cmos5l.py \
  --name p5d_cmos5l_signoff \
  --stage2-dir /tmp/stage2_cmos5l \
  --nl /tmp/out_synth_p5d/cmos5l_p5d_sop_amap_N8/tt_um_tv0bio_harvard.nl.v \
  --hold-uncert 0.20 --slow-ns 20.0 --drt-threads 8 --out-dir /tmp/out_signoff_cmos5l

# ihp-sg13g2 (5-Metal ClampedTopMetal1DRT + M1SafeFillInsertion defense-in-depth)
python3 LeanQbe/T/Examples/Quartz/TinySilicon/tools/signoff/stagec_signoff_sg13g2.py \
  --name p5d_sg13g2_signoff \
  --stageb-dir /tmp/stageb_sg13g2 \
  --fp-dir /tmp/fp_sg13g2 \
  --nl /tmp/out_synth_p5d/sg13g2_p5d_sop_amap_N8/tt_um_tv0bio_harvard.nl.v \
  --hold-uncert 0.25 --slow-ns 20.0 --drt-threads 8 --out-dir /tmp/out_signoff_sg13g2
```

> **Pass-5D ABI / Board Rules (see [pass5d_dual_pdk_signoff_summary.md](reports/pass5d_dual_pdk_signoff_summary.md)):**
> - **`[R87-M1]` Feature `B` (`uioBioEn[7:6]` on `bootPort == 00`):** Enable `uioBioEn[6]`/`[7]`
>   ONLY when the corresponding PSRAM (`CS1#`/`CS2#`) is unpopulated or jumper-disconnected (since
>   `stockEn6`/`stockEn7` do not gate on `flashCsN` and immediately re-assert during `DESEL`).
> - **`[R87-M2]` Feature `D1` (`IO_CFG[26] = edgeSrcUio`):** Write `WFE_CFG[3]=1` (`clearCause`)
>   *after* toggling `edgeSrcUio` if `wakePinMask != 0` (or clear `wakePinMask` first) so the 1-cycle
>   `ui_in`/`uio_in` bank switch does not latch sticky `wakeCause[1]=1`.

## 4. Legacy v2/v3 Firmware, Simulation, DRC, & Live Tier-1 Zero-Gap Certificates

```bash
# v2 / v3 firmware generation
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/gen_firmware.py /tmp/tv0bio_rom_v2.hex
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/gen_firmware_v3.py /tmp/tv0bio_v3_rom.hex

# v2 / v3 LibreLane signoff, KLayout DRC, GLS, and GE/PPA metrics
TILE_SIZE=3x2 ./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_signoff.sh \
  ihp-sg13g2 <rtl.v> /tmp/ll_ihp ihp_v3 10.5 "AREA 3" 75
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_klayout_drc.sh ihp-sg13g2 \
  /tmp/ll_ihp/runs/ihp_v3/final/gds/tt_um_leanqbe_tv0bio.gds tt_um_leanqbe_tv0bio /tmp/drc_ihp
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/run_gls.sh ihp-sg13g2 \
  /tmp/ll_ihp/runs/ihp_v2/final/nl/tt_um_leanqbe_tv0bio.nl.v /tmp/tv0bio_rom_v2.hex /tmp/gls_ihp_v2
./LeanQbe/T/Examples/Quartz/TinySilicon/tools/analyze_metrics.py \
  IHP-v3=/tmp/ll_ihp/runs/ihp_v3 --json-out /tmp/signoff_summary.json

# Live Tier-1 Zero-Gap post-P&R certificates (run from tier1/)
cd tier1
TINYSILICON_ARTIFACT_DIR=<dir> lake build \
  TinySiliconSafeGuard \
  TinySiliconTv0BioIhp \
  TinySiliconTv0BioGf180 \
  TinySiliconTv0BioV3Ihp \
  TinySiliconTv0BioV3Gf180
```
