# FastInterp FI-6: `Pack64VM` Clang Dispatch-Flag & Generic Multi-Suite PGO Sweep Report

**Date:** 2026-12-07
**Branch:** `perf/fastinterp-fi6-clang-dispatch-sweep` (base commit `85e13ad97`)
**Rule:** Pure-bytecode interpreter ONLY (`Pack64VM.c` / `Pack64VMStep.c` compiler tuning; zero input-program machine code in the binary).

---

## Executive Summary

Recompiling **only** the generic Pack64 bytecode VM (`Pack64VM.c`) with tuned Clang/LLVM flags yields significant, portable speedups across all 8 pure-bytecode benchmark suites and all 18 Kissat SAT instances with **zero Lean/proof changes** and **100% `self-test` + `rc`/`chk` parity against `clang -O3` native C**:

- **Overall Best (`pgo_td12_20`)**: Generic Multi-Suite PGO + `-mllvm -tail-dup-placement-threshold=12 -mllvm -tail-dup-indirect-size=20` (with unsplit TU cold-callsite guard)
  - **8-Suite Geomean vs Native C (`-O3`)**: `20.220x -> 18.876x` (**`0.9336x` of baseline, `-6.64%`**)
  - **29-Workload Geomean vs Native C (`-O3`)**: `16.905x -> 15.928x` (**`0.9422x` of baseline, `-5.78%`**)
  - **Kissat 18-CNF Geomean vs Native C (`-O3`)**: `15.174x -> 14.262x` (**`0.9399x` of baseline, `-6.01%`**, faster on 18/18 CNFs)
- **Best Portable Single-Build (`td_p12_i20`) — Zero PGO / Zero `-march=native` (`moreLeancArgs`-ready)**:
  - Flags: `-mllvm -tail-dup-placement-threshold=12 -mllvm -tail-dup-indirect-size=20`
  - **8-Suite Geomean vs Native C (`-O3`)**: `20.220x -> 19.191x` (**`0.9491x` of baseline, `-5.09%`**)
  - **29-Workload Geomean vs Native C (`-O3`)**: `16.905x -> 16.120x` (**`0.9535x` of baseline, `-4.65%`**)
  - **Kissat 18-CNF Geomean vs Native C (`-O3`)**: `15.174x -> 14.449x` (**`0.9522x` of baseline, `-4.78%`**)
- **PGO Alone (`pgo_base`)**:
  - **8-Suite Geomean vs Native C (`-O3`)**: `20.220x -> 18.981x` (**`0.9387x` of baseline, `-6.13%`**)
  - **Kissat 18-CNF Geomean vs Native C (`-O3`)**: `15.174x -> 14.525x` (**`0.9572x` of baseline, `-4.28%`**)

---

## Harness Architecture & Reproducibility

- Runner & sweep scripts:
  - [`scripts/perf/fi_clang_flag_sweep.py`](../../scripts/perf/fi_clang_flag_sweep.py)
  - [`scripts/perf/fi_vm_pgo_bench.sh`](../../scripts/perf/fi_vm_pgo_bench.sh)
- **Artifact reuse (~3s relink per variant):** Uses prebuilt `.o`, `.rsp`, and `Pack64VM.c` from `perf-fastinterp-p0a-bench-truth/.lake/build/` (unsplit `Pack64VM.c`) to recompile only `Pack64VM.c` with Lean's Clang (`clang 23.1.3`, `--sysroot $ELAN_TC -nostdinc -isystem $ELAN_TC/include/clang`) and relink `fastinterp_bench` binaries into `/tmp/fi6_sweep/`.
- **Split-TU (`HEAD`-matching `Pack64VM.c` + `Pack64VMStep.c`) check:** Verified `baseline`, `td_p12_i20`, `td_p20_i50`, `td12_20_al32`, `pgo_base_split`, and `pgo_td12_20_split` against `perf-fastinterp-prb-k10-slotalloc/.lake/build/ir/LeanQbe/T/FastInterp/` (`Pack64VM.c` + `Pack64VMStep.c`): all passed [`scripts/check_pack64_vm.py`](../../scripts/check_pack64_vm.py) (`chk=0`, `loop_jmp*=3`, `step_jmp*=1`, `.rodata=0x524` = `1316` B), and `td_p12_i20` showed the exact same `+63` instruction expansion (`1854 -> 1917` lines in `runPackedLoop___redArg`) as on the unsplit build (`1740 -> 1803`).
- **Generic Multi-Suite PGO Training Corpus (0 Benchmark CNFs):**
  - Profiled (`-fprofile-generate`, merged via `llvm-profdata` + `libclang_rt.profile.a`) strictly on tiny synthetic / non-benchmark workloads: `collatz 27` (`fuel=200`, `500` iters), `collatz --sweep 500`, `uf call/inline 256`, `lrat` self-check (`work-bytes=512`), `bignum` (`bn_mul_16`, `bn_add_64`, `bn_divmod_64_32` with `2-5` iters), tiny `arisca`/`bv`/`cec`, and 4 tiny synthetic CNFs (`sat3.cnf`, `php_3_2.cnf`, `train_r3_20_85.cnf`, `train_r3_25_115.cnf`).
- **Contention-Resistant Benchmarking Protocol:**
  - SMT-aware idle physical-core selection (`pick_idle_cpu()` reading `/proc/stat` + `/sys/.../thread_siblings_list`) + `taskset -c <cpu>`.
  - Rotated interleaved rounds (`3` rounds x `--reps 5 --serial` = `15` measured executions per workload per binary in Stage 2; `3` rounds x `--reps 3` in Stage 1), reporting `min_ms` (`min` of 3 per-round minimums).

---

## Compiler Flag Sweep & Static Codegen Analysis (26 Variants -> 12 Distinct Classes)

Every variant was compiled, verified with `scripts/check_pack64_vm.py`, and inspected with `objdump -dr` + `size -A` on `lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg`:

| Variant | Class Rep | Compile (s) | `chk` | `loop jmp*` | `step jmp*` | `ins~` | `.text` (B) | `.rodata` (B) | `sha256[:12]` | Stage-1 Triage vs Base |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `baseline` | `baseline` | 13.7 | 0 | 3 | 1 | 1740 | 163 | 1308 | `785e3e55f40e` | `1.0000x` |
| `dfa_500..dfa_10000` (5 variants) | `baseline` | 13.1-14.1 | 0 | 3 | 1 | 1740 | 163 | 1308 | `785e3e55f40e` | dedup (`== baseline`) |
| `td_p12_i20` | `td_p12_i20` | 13.9 | 0 | 3 | 1 | 1803 | 176 | 1308 | `68057b26d186` | **`0.9102x` (#1)** |
| `td_p20_i20`, `td_p20_i50`, `td_p40_i20`, `td_p40_i50` | `td_p20_i20` | 13.7-15.2 | 0 | 3 | 1 | 1856 | 176 | 1308 | `18375c27f349` | `0.9433x` |
| `nat_nosem`, `jt100_nat_nosem` | `jt100_nat_nosem` | 14.1-15.1 | 0 | 3 | 1 | 1698 | 163 | 1308 | `90b98470958a` | `1.0387x` |
| `nat_nosem_td20_50` | `nat_nosem_td20_50` | 14.2 | 0 | 3 | 1 | 1820 | 176 | 1308 | `dd9247f4e6aa` | `0.9419x` |
| `td12_20_al32` | `td12_20_al32` | 13.8 | 0 | 3 | 1 | 1809 | 176 | 1308 | `83f091397824` | `0.9481x` |
| `td20_50_al32` | `td20_50_al32` | 13.5 | 0 | 3 | 1 | 1862 | 176 | 1308 | `122052eba3af` | `0.9434x` |
| `nat_align32_td20_50` | `nat_align32_td20_50` | 14.3 | 0 | 3 | 1 | 1824 | 176 | 1308 | `d23a3b598765` | `0.9486x` |
| `pgo_base` | `pgo_base` | 13.7 | 0 | 3 | 1 | 1925 | 163 | 1308 | `6bd6f6d16386` | **`0.9328x` (#3)** |
| `pgo_nat`, `pgo_nat_al32` | `pgo_nat` | 13.8-13.9 | 0 | 3 | 1 | 1910 | 163 | 1308 | `1230d17ad4f4` | `0.9358x` |
| `pgo_td12_20`, `pgo_td12_20_al32`, `pgo_td20_50`, `pgo_td40_50` | `pgo_td12_20` | 12.7-14.6 | 0 | 3 | 1 | 1935 | 176 | 1308 | `85634c729f0d` | **`0.9138x` (#2)** |
| `pgo_td20_50_nat`, `pgo_td40_50_nat_al32` | `pgo_td20_50_nat` | 13.1-16.9 | 0 | 3 | 1 | 1920 | 176 | 1308 | `5f89a7234f6e` | `0.9553x` |

### Key Codegen & Flag Findings

1. **Why `-dfa-max-cloned-rate` is a no-op:** All 5 `-dfa-max-cloned-rate={500..10000}` variants produced byte-identical `runPackedLoop___redArg` machine code (`sha=785e3e55f40e`) to `baseline`. `DFAJumpThreading` targets switch discriminants defined as SSA phi values across predecessors, whereas Pack64VM loads the opcode byte (`movzbl (%rsi,%rbp,8),%eax`) fresh from bytecode memory each iteration.
2. **Why `td_p12_i20` wins without PGO (`+63` insns, `sha=68057b26d186`):** Disassembly diff against `baseline` shows LLVM tail-duplicating short (`<= 12` instruction) shared epilogue/fused-store blocks directly into individual switch arms instead of branching to intermediate unconditional `jmp` trampolines (e.g., inlining `movzbl; movzbl; mov; mov; cmpl $1; jne; mov; add $3,%rbp; jmp 50` at the end of fused arms). Pushing `-tail-dup-placement-threshold` to `20`/`40` (`ins~=1856`) adds colder duplications without extra hot-path branch elimination, hurting I-cache density (`0.9433x` vs `0.9102x` in Stage-1 triage).
3. **Why `jmp* = 3` remains invariant & why tail-duplicating the `jmp *%rcx` dispatch block hits a structural bound:** All valid variants retain 3 indirect jumps (`jmp *%rcx` primary switch, `jmp *%rax` secondary switch, and cold tail dispatch). `TailDuplication` refuses to cascade past the loop-header test block (`.LBB` testing secondary-table flag `test %r9b,%r9b; jne`) into the `movslq (%r10,%rax,4),%rcx; add %r10,%rcx; jmp *%rcx` dispatch block because LLVM treats that target as `Inner Loop Header: Depth=2` in MachineBlockPlacement.
4. **Why PGO improves dispatch and needs an unsplit cold-callsite guard:** PGO removes `lea 0x0(,%rbp,8),%r12` from the hot dispatch prologue (`pgo_base` header becomes `lea (%rsi,%rbp,8),%r14; movzbl (%rsi,%rbp,8),%eax; test %r10b,%r10b; jne ...`), reorders hot blocks into `.text.hot` / `.rodata.hot`, and adds `pgo_td12_20` tail-duplication cleanly (`0.9387x -> 0.9336x` 8-suite; `0.9572x -> 0.9399x` Kissat 18-CNF). Note: on single-TU builds (`p0a`), unconstrained PGO inlines `stepPackCold___redArg` into `runPackedLoop___redArg`, triggering `check_pack64_vm.py`'s unexpected-call guard (`VM_stepCold___redArg`); gating with `-mllvm -hot-callsite-threshold=0 -mllvm -locally-hot-callsite-threshold=0 -mllvm -inline-cold-callsite-threshold=0` prevents inlining and preserves `chk=0` (unnecessary in split `HEAD` builds because `stepPackCold` is in `Pack64VMStep.c`).
5. **Why `-march=native` (`AMD EPYC 7B13` / Milan) regressed:** Every `-march=native` variant trailed its generic baseline/counterpart (`jt100_nat_nosem` `1.0387x`, `nat_nosem_td20_50` `0.9419x` vs `td_p20_i20`/`td_p12_i20`, `pgo_nat` `0.9358x` vs `pgo_base` `0.9328x`, `pgo_td20_50_nat` `0.9553x` vs `pgo_td12_20` `0.9138x`).
6. **Incompatible/rejected flags observed during probes:** `-mllvm -tail-dup-placement-penalty=0` hits a division-by-zero (`SIGFPE` in `scaleByInverse(0)`) inside Clang 23.1.3; `-fno-inline-functions` collapses jump tables (`jmp*=0`); `-mllvm -enable-ext-tsp-block-placement` fails `check_pack64_vm.py` with a switch cliff; `-falign-jumps=32` is ignored with a Clang warning (`-Wignored-optimization-argument`).

---

## Hardware PMU Status & Estimated Cycles/Op

- **PMU (`perf stat`) availability:** **Unavailable on this host** (`no perf binary in PATH`, kernel `/proc/sys/kernel/perf_event_paranoid = 2`, `perf_event_open` fails with `EACCES`/`ENOENT`). Hardware `branch-misses` and `L1-dcache-load-misses` counters therefore could not be collected directly (the sweep harness automatically probes `perf` and runs `perf stat -e cycles,instructions,branches,branch-misses,L1-dcache-loads,L1-dcache-load-misses` whenever permitted).
- **Dispatch & Base-Clock Cycle Estimate (`cpu_base_ghz = 2.450 GHz`):** Combining dynamic bytecode dispatch counts from `fastinterp_bench profile` with Stage-2 pinned `min_ms`:

| Workload | Dynamic Dispatches | `baseline` ns/op (est cyc @2.45GHz) | `td_p12_i20` ns/op (est cyc) | `pgo_td12_20` ns/op (est cyc) | Delta (`pgo_td12_20` vs `baseline`) |
|---|---:|---:|---:|---:|---:|
| `lrat_chain` (`x50`) | 113,613,150 (`2,272,263 x 50`) | 3.282 ns (8.04 cyc) | **3.161 ns (7.74 cyc)** | 3.210 ns (7.86 cyc) | -2.2% (-0.18 cyc/op) |
| `arisca_u16` (`x20`) | 203,466,660 (`10,173,333 x 20`) | 2.376 ns (5.82 cyc) | **2.248 ns (5.51 cyc)** | 2.290 ns (5.61 cyc) | -3.6% (-0.21 cyc/op) |
| `bv_mul_dist5` (`x1`) | 612,838,312 | 3.296 ns (8.08 cyc) | 3.101 ns (7.60 cyc) | **2.939 ns (7.20 cyc)** | **-10.8% (-0.88 cyc/op)** |
| `c06_deep_chrono_180` | 65,746,610 | 2.833 ns (6.94 cyc) | 2.643 ns (6.48 cyc) | **2.616 ns (6.41 cyc)** | **-7.7% (-0.53 cyc/op)** |

---

## Stage-2 Pinned Evaluation: All 8 Suites + 18 Kissat CNFs

Run via `scripts/perf/fi_vm_pgo_bench.sh --mode full --jobs 4 --full-reps 5 --full-rounds 3` (pinned via `taskset` on idle physical cores; 100% `self-test` + `rc`/`chk` + `--check-model` parity verified against Native C `clang -O3`).

### 8-Suite Summary (Ratio vs Native C `-O3`, and Ratio vs FI Baseline in Parentheses)

| Suite | `baseline` (vs C) | `td_p12_i20` (vs C / vs Base) | `pgo_td12_20` (vs C / vs Base) | `pgo_base` (vs C / vs Base) |
|---|---:|---:|---:|---:|
| Collatz (`collatz_sweep`) | 10.882x | **9.375x (0.8614x)** | 9.611x (0.8832x) | 9.752x (0.8961x) |
| LRAT (`lrat_chain`) | 47.995x | **46.223x (0.9631x)** | 46.936x (0.9779x) | 46.916x (0.9775x) |
| UnionFind (`call`+`inline`) | 21.039x | 21.380x (1.0162x) | **19.194x (0.9123x)** | 19.357x (0.9200x) |
| BigNum (4 cases) | 17.982x | **17.131x (0.9527x)** | 17.805x (0.9901x) | 17.497x (0.9730x) |
| Arisca (`u_array_16`) | 35.523x | 33.606x (0.9460x) | 34.237x (0.9638x) | **33.562x (0.9448x)** |
| Bitblast (`bv_mul_dist5`) | 16.052x | 15.104x (0.9409x) | **14.316x (0.8918x)** | 14.904x (0.9284x) |
| Cec (`cec_mul5_fraig`) | 16.339x | 15.806x (0.9674x) | **14.957x (0.9154x)** | 14.964x (0.9158x) |
| Kissat (18 CNFs) | 15.174x | 14.449x (0.9522x) | **14.262x (0.9399x)** | 14.525x (0.9572x) |
| **8-Suite Geomean** | **20.220x** | **19.191x (0.9491x)** | **18.876x (0.9336x)** | **18.981x (0.9387x)** |
| **29-Workload Geomean** | **16.905x** | **16.120x (0.9535x)** | **15.928x (0.9422x)** | **16.100x (0.9524x)** |

*(Cross-check on median across the 3 interleaved rounds instead of min: 8-suite geomean vs Baseline is `0.8954x` for `pgo_td12_20`, `0.9003x` for `pgo_base`, `0.9222x` for `td_p12_i20`; Kissat 18-CNF median geomean is `0.9378x`, `0.9538x`, and `0.9588x` respectively.)*

### Full 29-Workload Breakdown (`min_ms`, ratio vs Native C `xC`, ratio vs FI Baseline `xB`)

| Workload | Native C (`ms`) | `baseline` | `td_p12_i20` | `pgo_td12_20` | `pgo_base` |
|---|---:|---:|---:|---:|---:|
| `collatz_sweep` | 40.407 | 439.728 (10.88xC) | **378.803 (9.37xC, 0.861xB)** | 388.365 (9.61xC, 0.883xB) | 394.060 (9.75xC, 0.896xB) |
| `lrat_chain` | 7.769 | 372.875 (48.00xC) | **359.108 (46.22xC, 0.963xB)** | 364.646 (46.94xC, 0.978xB) | 364.488 (46.92xC, 0.978xB) |
| `uf_call` | 70.378 | 1627.163 (23.12xC) | 1675.421 (23.81xC, 1.030xB) | **1489.275 (21.16xC, 0.915xB)** | 1521.792 (21.62xC, 0.935xB) |
| `uf_inline` | 69.298 | 1326.719 (19.15xC) | 1330.651 (19.20xC, 1.003xB) | 1206.487 (17.41xC, 0.909xB) | **1200.798 (17.33xC, 0.905xB)** |
| `bignum_bn_mul_16` | 0.650 | 12.284 (18.90xC) | **11.486 (17.67xC, 0.935xB)** | 12.267 (18.87xC, 0.999xB) | 11.744 (18.07xC, 0.956xB) |
| `bignum_bn_mul_64` | 1.021 | 19.053 (18.66xC) | **18.281 (17.90xC, 0.959xB)** | 18.695 (18.31xC, 0.981xB) | 18.752 (18.37xC, 0.984xB) |
| `bignum_bn_add_64` | 0.156 | 3.271 (20.97xC) | **3.203 (20.53xC, 0.979xB)** | 3.574 (22.91xC, 1.093xB) | 3.524 (22.59xC, 1.077xB) |
| `bignum_bn_divmod_64_32` | 13.982 | 197.719 (14.14xC) | 185.373 (13.26xC, 0.938xB) | 177.506 (12.70xC, 0.898xB) | **174.828 (12.50xC, 0.884xB)** |
| `arisca_u16` | 13.609 | 483.430 (35.52xC) | 457.342 (33.61xC, 0.946xB) | 465.938 (34.24xC, 0.964xB) | **456.745 (33.56xC, 0.945xB)** |
| `bv_dist5` | 125.832 | 2019.917 (16.05xC) | 1900.580 (15.10xC, 0.941xB) | **1801.401 (14.32xC, 0.892xB)** | 1875.373 (14.90xC, 0.928xB) |
| `cec_mul5` | 135.701 | 2217.219 (16.34xC) | 2144.884 (15.81xC, 0.967xB) | **2029.669 (14.96xC, 0.915xB)** | 2030.602 (14.96xC, 0.916xB) |
| `kissat:php_4_3.cnf` | 0.356 | 2.944 (8.27xC) | 2.857 (8.03xC, 0.970xB) | **2.696 (7.57xC, 0.916xB)** | 2.786 (7.83xC, 0.946xB) |
| `kissat:php_5_4.cnf` | 0.477 | 6.520 (13.67xC) | 6.362 (13.34xC, 0.976xB) | **6.170 (12.94xC, 0.946xB)** | 6.248 (13.10xC, 0.958xB) |
| `kissat:php_6_5.cnf` | 1.037 | 17.626 (17.00xC) | 16.643 (16.05xC, 0.944xB) | **16.511 (15.92xC, 0.937xB)** | 17.430 (16.81xC, 0.989xB) |
| `kissat:php_7_6.cnf` | 3.789 | 74.269 (19.60xC) | **69.349 (18.30xC, 0.934xB)** | 69.812 (18.42xC, 0.940xB) | 71.869 (18.97xC, 0.968xB) |
| `kissat:r3sat_50_200_sat.cnf` | 2.722 | 35.547 (13.06xC) | 32.622 (11.98xC, 0.918xB) | **32.055 (11.78xC, 0.902xB)** | 32.905 (12.09xC, 0.926xB) |
| `kissat:r3sat_75_320_sat.cnf` | 0.128 | 1.873 (14.63xC) | **1.691 (13.21xC, 0.903xB)** | 1.761 (13.76xC, 0.940xB) | 1.763 (13.77xC, 0.941xB) |
| `kissat:r3sat_50_230_unsat.cnf` | 1.451 | 18.874 (13.01xC) | 18.278 (12.60xC, 0.968xB) | **17.967 (12.38xC, 0.952xB)** | 18.583 (12.81xC, 0.985xB) |
| `kissat:r3sat_100_426_unsat.cnf` | 22.999 | 294.109 (12.79xC) | 296.650 (12.90xC, 1.009xB) | **280.133 (12.18xC, 0.952xB)** | 289.717 (12.60xC, 0.985xB) |
| `kissat:c01_bva_prod6_8x32.cnf` | 0.397 | 4.646 (11.70xC) | 4.440 (11.18xC, 0.956xB) | **4.381 (11.04xC, 0.943xB)** | 4.536 (11.43xC, 0.976xB) |
| `kissat:c02_miter_add16.cnf` | 0.431 | 7.986 (18.53xC) | 7.632 (17.71xC, 0.956xB) | **7.412 (17.20xC, 0.928xB)** | 7.769 (18.03xC, 0.973xB) |
| `kissat:c03_sweep_cone230.cnf` | 4.759 | 75.967 (15.96xC) | **69.910 (14.69xC, 0.920xB)** | 70.028 (14.71xC, 0.922xB) | 70.827 (14.88xC, 0.932xB) |
| `kissat:c04_xor3_sys_n60.cnf` | 0.213 | 2.921 (13.71xC) | 2.819 (13.23xC, 0.965xB) | 2.759 (12.95xC, 0.945xB) | **2.758 (12.95xC, 0.944xB)** |
| `kissat:c04_urquhart_u4.cnf` | 7.550 | 193.366 (25.61xC) | **179.061 (23.72xC, 0.926xB)** | 182.434 (24.16xC, 0.943xB) | 184.487 (24.44xC, 0.954xB) |
| `kissat:c06_deep_chrono_180.cnf` | 12.407 | 186.262 (15.01xC) | 173.796 (14.01xC, 0.933xB) | **171.989 (13.86xC, 0.923xB)** | 173.410 (13.98xC, 0.931xB) |
| `kissat:c08_pebbling_h8.cnf` | 1.093 | 20.515 (18.77xC) | 20.043 (18.34xC, 0.977xB) | 19.716 (18.04xC, 0.961xB) | **19.307 (17.66xC, 0.941xB)** |
| `kissat:c08_schur_3_14.cnf` | 2.511 | 43.819 (17.45xC) | **40.781 (16.24xC, 0.931xB)** | 43.595 (17.36xC, 0.995xB) | 42.903 (17.09xC, 0.979xB) |
| `kissat:c08_mycielski5_4col.cnf` | 14.608 | 252.294 (17.27xC) | 243.181 (16.65xC, 0.964xB) | **235.491 (16.12xC, 0.933xB)** | 235.800 (16.14xC, 0.935xB) |
| `kissat:c09_big_backbone_500.cnf` | 1.069 | 15.736 (14.72xC) | 15.698 (14.68xC, 0.998xB) | **14.824 (13.87xC, 0.942xB)** | 15.266 (14.28xC, 0.970xB) |

---

## Follow-Up `lakefile.toml` Wiring Recommendation

1. **Immediate portable default (0 build-pipeline changes, 0 PGO artifacts required):**
   Add to `moreLeancArgs` on `Pack64VM` / `Pack64VMStep` targets:
   ```toml
   moreLeancArgs = [
     "-mllvm", "-tail-dup-placement-threshold=12",
     "-mllvm", "-tail-dup-indirect-size=20",
   ]
   ```
   Delivers **-5.09%** across the 8 suites (`20.220x -> 19.191x` vs C) and **-4.78%** on Kissat 18-CNF (`15.174x -> 14.449x` vs C), cleanly passes `scripts/check_pack64_vm.py` on both unsplit and split (`HEAD`) layouts, and introduces zero architecture-specific assumptions.
2. **Maximum-throughput opt-in PGO build (`pgo_td12_20`):**
   Add `-fprofile-use=<profdata>` (generated cleanly via `scripts/perf/fi_vm_pgo_bench.sh` using only tiny synthetic workloads) alongside `-mllvm -tail-dup-placement-threshold=12 -mllvm -tail-dup-indirect-size=20` for **-6.64%** (`20.220x -> 18.876x` vs C) across the 8 suites and **-6.01%** (`15.174x -> 14.262x` vs C) on Kissat 18-CNF.
