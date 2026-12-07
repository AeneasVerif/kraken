# FastInterp FI-5: 8-Suite Dynamic Opcode & Generic SuperOp Census

**Branch:** `perf/fastinterp-fi5-superop-miner` (off `94fd7ccf5`)
**Deliverables:**
- `scripts/perf/fi_primary42_ranker.py` — 8-suite Primary/Secondary/Cold census, clang switch-cliff re-ranker (42 / 64 / 80 arms), Cold-promotion ceilings.
- `scripts/perf/fi_superop_miner.py` — Exact CFG/liveness-safe N-gram + greedy non-overlapping DP miner over `Pack64`-feasible (`<= 6` operand bytes) generic superinstructions.
- `docs/reports/fi_superop_8suite_census.md` — This quantitative specification.

**Hard Constraint:** Pure-bytecode interpreter ONLY. Every mined opcode and superinstruction is a generic C0/QBE-IR sequence (0 program-specific constants, >= 2 suites hit), verified against exact basic-block CFG boundaries and backward liveness bitmasks.

---

## 1. Executive Summary

Tracing all **8 FastInterp benchmark suites (28 workloads, 1,848,213,186 raw `VM.stepSafe` instructions -> 1,443,373,814 `Pack64VM` dispatches)** establishes why pure-bytecode dispatch lags native C especially on **LRAT (`50.67x`)** and **Arisca (`35.85x`)**, and quantifies two orthogonal pure-bytecode levers:

1. **Primary-42 Re-Ranking (Zero New SuperOps, `+14.59 pp` EQ8 Primary Hit):**
   - Current `Pack64VM` (`HEAD 94fd7ccf5`) hits **Primary (`0..40`) on only `68.17%` EQ8 mean** (`66.73%` total-weighted), sending **`29.16%` to Secondary (`41..113`)** and **`2.67%` to `@[noinline] stepPackCold` (`255`)** (`31.83%` combined miss rate; **`42.74%` miss in LRAT**, **`60.93%` miss in UnionFind**).
   - Swapping **12** cold/underused Primary opcodes (including **dead `op 15 SUPER(lshrI,addI64,jmp)` at `0.000%`**, `op 8 SUPER(addI32,jmp)` at `0.018%`, `op 19 SUPER(addI64,jmp)` at `0.080%`) for hot Secondary opcodes (`103 incjlt`, `44 xor`, `61 jtst8`, `42 st8`, `41 ld1`, `48 and`, `46 jne`, `57 mulI64`, `68 ret`, `70 call`, `45 jmp`, `86 cmpIuge_pool`) lifts EQ8 Primary hit rate to **`82.76%`** (`Sec = 14.57%`, cutting Secondary misses in half; **LRAT Primary `57.26% -> 73.97%`**, **Arisca `81.41% -> 88.26%`**, **Collatz `100.00%`**).
   - Empirically across 12 `leanc`/`clang` flag configurations, Lean 4's nested `lean_uint8_dec_eq` cascade hits an un-lifted **42-case `SimplifyCFG` switch cliff** (`42` literal arms -> 1 jump table; `64` -> `[22, 42]`; `80` -> `[38, 42]`). Lifting that cliff via balanced dispatch or C-native `switch` unlocks **`92.05%` Primary at 64 arms** (`Sec = 5.28%`) and **`95.66%` Primary at 80 arms** (`Sec = 1.67%`).

2. **Top-22 Generic `Pack64` SuperOps (`-9.45%` EQ8 / `-6.90%` TOT Incremental Dispatch Reduction):**
   - Exact weighted-interval DP over basic blocks shows existing `superTable` (32 entries) already cuts raw `VM.stepSafe` steps by `19.91%` EQ8 (`21.91%` TOT).
   - Adding the top **22 generic `Pack64`-feasible (`<= 6` operand bytes) superinstructions** (`incjlt32`, `lshrI_jneI8`, `st8_incjlt`, `cmpIpool16_jnz`, `addI_self_jcc`, `st8x_incjlt` 4-op, `addI_cmpI8_self_jnz` 3-op, `and_jneI0`, `ld1_inc1`, `subI_self_jnz`, ...) yields an additional **`-9.45%` EQ8** (`-6.90%` TOT: `1,443,373,814 -> 1,343,775,030`) dispatch reduction (**`-29.36%` EQ8 / `-27.29%` TOT combined vs raw `VM.stepSafe`**), led by **Arisca (`-17.02%`)**, **LRAT (`-15.84%`)**, and **Collatz (`-14.31%`)**, with **zero Kissat overfitting** (`Kissat -5.80% < EQ8 -9.45%`).
   - Adding 22 specialized superops fragments a fixed 42-arm ceiling (`joint P42 = 75.38%` vs `82.76%`), yet **total weighted dispatch cost still improves monotonically across `K_new = 0 -> 22` (`1.197 -> 1.142` under P42, `1.122 -> 1.062` under P64, `1.093 -> 1.022` under P80)**.

---

## 2. Benchmark Suite & Exact Tracing Methodology

All traces were captured from exact `VM.stepSafe` execution linked against the prebuilt `5f09f8800` FastInterp library (`bench/fastinterp/solvers.sh` workloads & weights) and verified against the `fastinterp_bench profile` oracle (`lrat_chain` exact `2,272,263` steps, `arisca_u16` exact `10,173,333` steps). Every instruction was then re-evaluated under `HEAD` (`94fd7ccf5`) `Pack64.lean` encoding + `SuperOpSpec.lean` `superTable` (`baseline_p0a` vs `baseline_head` produced `0.00%` diff across all 8 suites because newly promoted `HEAD` opcodes `82/87/92/112/113` had no additional cold hits in these workloads).

| Suite | Workloads (Weights) | Static `Ins` | Return (`rc`) | Raw `VM.stepSafe` | `HEAD` `Pack64VM` Steps | `super32` Red. |
|---|---|---:|---:|---:|---:|---:|
| **Collatz** | `collatz_sweep` (`n=200000, fuel=1000`) | 61 | `1` | 161,649,524 | 161,649,522 | -0.00% |
| **UnionFind** | `uf_call` + `uf_inline` (`N=65536, R=40`) | 133 | `15604420416088346202` | 390,675,076 | 323,788,328 | -17.12% |
| **LRAT** | `lrat_chain` (`lrat_chain.{cnf,lrat}`) | 922 | `1` | 2,272,263 | 2,028,620 | -10.72% |
| **BigNum** | `mul16`x1000, `mul64`x100, `add64`x2000, `divmod64_32`x100 | 3,583 | `32/128/65/1` | 153,609,800 | 82,545,200 | -46.26% |
| **Arisca** | `arisca_u16` (`u_array_16.{aig,art}`) | 7,169 | `20` | 10,173,333 | 7,095,777 | -30.25% |
| **Bitblast** | `bv_dist5` (`bv_mul_dist5.bvp`) | 78,668 | `20` | 612,838,312 | 469,651,786 | -23.36% |
| **Cec** | `cec_mul5` (`cec_mul5_fraig.{prob,hints}`) | 80,414 | `20` | 127,135,727 | 99,364,728 | -21.84% |
| **Kissat** | 18 CNFs (`php_4_3`..`c09_big_backbone_500`) | 73,188 | `10` / `20` | 389,859,151 | 297,249,853 | -23.75% |
| **EQ8-MEAN** | Unweighted 8-suite mean | — | — | — | — | **-19.91%** |
| **TOT-WGHT** | Sum across all 8 suites | — | — | **1,848,213,186** | **1,443,373,814** | **-21.91%** |

**Suite Sub-Workload Bounds & Packing Invariants:**
- **UnionFind:** `uf_call = 199,269,632`, `uf_inline = 191,405,444` raw steps.
- **BigNum (`1` iter raw steps):** `mul16 = 5,601`, `mul64 = 84,501`, `add64 = 876`, `divmod64_32 = 1,378,067` (dominated by `divmod64_32` at `100 x 1,378,067 = 137,806,700` = `89.7%` of weighted BigNum steps).
- **Kissat (18 CNFs raw steps):** spans `514,913` (`05_r3sat_75_320_sat`) and `836,880` (`00_php_4_3`) up to `65,746,610` (`13_c06_deep_chrono_180`), `68,371,128` (`16_c08_mycielski5_4col`), and `107,494,628` (`07_r3sat_100_426_unsat`).
- **Bit-Width Bounds Across All 8 Programs:** `max_pc = 80,414`, `max_slots = 82` (every local slot fits cleanly in `1` byte `u8`), and `max |rel_tgt| = +/-1,874` across all intra-function branches (100% of branches fit a **2-byte `Int16` relative offset**, saving 2 operand bytes over `tgt32:4` in `Pack64`).

---

## 3. Baseline Dispatch Census (`Pack64VM` HEAD `94fd7ccf5`)

### 3.1 Per-Suite Primary (`0..40`) vs Secondary (`41..113`) vs Cold (`255`)

| Suite | Native Slowdown Note | Primary (`0..40`) | Secondary (`41..113`) | Cold (`255`) | Total Non-Primary Miss (`Sec + Cold`) |
|---|---|---:|---:|---:|---:|
| **Collatz** | — | 76.40% | 23.60% | 0.00% | 23.60% |
| **UnionFind** | — | **39.07%** | 46.35% | **14.57%** | **60.93%** |
| **LRAT** | **Spotlight `50.67x`** | **57.26%** | **36.52%** | **6.21%** | **42.74%** |
| **BigNum** | — | 65.13% | 34.87% | 0.00% | 34.87% |
| **Arisca** | **Spotlight `35.85x`** | 81.41% | 18.14% | 0.46% | 18.59% |
| **Bitblast** | — | 74.74% | 25.23% | 0.03% | 25.26% |
| **Cec** | — | 75.02% | 24.95% | 0.03% | 24.98% |
| **Kissat** | — | 76.32% | 23.64% | 0.05% | 23.68% |
| **EQ8-MEAN** | — | **68.17%** | **29.16%** | **2.67%** | **31.83%** |
| **TOT-WGHT** | — | **66.73%** | **29.97%** | **3.30%** | **33.27%** |

### 3.2 Root Causes of `Cold (255)` (`@[noinline] stepPackCold`) Hits

Every `255` step exits the inline dispatch switch into `@[noinline] stepPackCold` (paying C ABI frame spill + full `Instr` descriptor decode):

- **UnionFind (`14.57%` Cold = `47,185,920` steps):** 100% caused by two 64-bit SplitMix hash constants overflowing `consts[pool16]` (`mulI64_imm64`: `31,457,280` = `9.72%`; `addI64_imm64`: `15,728,640` = `4.86%`). *(No `super32` or Primary re-ordering alone fixes this without 64-bit immediate pooling/promotion.)*
- **LRAT (`6.21%` Cold = `126,050` steps — Spotlight `50.67x`):** Caused by **four generic scalar instructions** absent from `Pack64`:
  1. `ashrI_amt63_sh0` (arithmetic shift right for signed propagation / sign-mask): `38,015` (**`1.87%`**)
  2. `sext_sh32_w64` (`sext` 32->64 literal decode): `36,015` (**`1.78%`**)
  3. `negM_64` (64-bit integer negate): `26,010` (**`1.28%`**)
  4. `sext_sh56_w64` (`sext` 8->64 signed byte decode): `24,010` (**`1.18%`**)
  5. `cmpI_sge_sh0` (64-bit signed `>= imm`): `2,000` (`0.10%`)
- **Arisca (`0.46%` Cold = `32,562` steps — Spotlight `35.85x`):** `cmpI_slt_sh32` (`10,328`, `0.15%`), `lshr_n32` (`8,448`, `0.12%`), `sext_sh32_w64` (`6,409`, `0.09%`), `mulI64_imm64` (`3,584`, `0.05%`), `cmpI_sge_sh32` (`2,561`, `0.04%`), `shlM_32` (`992`, `0.01%`), `addI64_imm64` (`240`, `0.003%`).
- **Bitblast / Cec / Kissat (`0.03%`–`0.05%` Cold):** Tail mix of `mulI64_imm64`, `addI64_imm64`, `subI64_imm64`, `umulw_32`, `notM_32`, `urem`, `udiv`, `zext`, `shlM_32`, `cmpI_slt_sh56`.

### 3.3 Why LRAT (`50.67x`) & Arisca (`35.85x`) Miss in Secondary (`41..113`) Today

- **LRAT (`36.52%` Secondary + `6.21%` Cold = `42.74%` Miss):** Hot base operations live outside `0..40`: `ld1` (**`6.99%`**, op 41), `cmpIult32` (**`3.25%`**, op 78), `xor` (**`3.06%`**, op 44), `subM64` (**`3.06%`**, op 65), `st8` (**`3.05%`**, op 42), `jtst8` (**`2.75%`**, op 61), `incjlt` (**`2.16%`**, op 103), `cmpIeq32` (**`2.07%`**, op 90), `shlM64` (**`1.86%`**, op 83), `cmpIslt64_32` (**`1.18%`**, op 101), `jne` (**`1.03%`**, op 46). Worse, LRAT's tightest loops (`inc/cmp/jcc`, cursor `*p++` `ld1+addI64`, `ld+jccI8`, `st8x_incjlt`) execute unfused.
- **Arisca (`18.14%` Secondary + `0.46%` Cold):** Already hits `81.41%` Primary and `-30.25%` `super32` reduction, yet `4.04%` hits Secondary `and` (op 48), `2.75%` hits Secondary `SUPER(ld4x,st4)` (op 63), `1.82%` hits Secondary `st8` (op 42), and crucially **`8.15%` of its VM dispatches are 32-bit `addI32 + jult` (`incjlt32`, missing from `super32` because `op 103 incjlt` is 64-bit `addI64 + jult` only!)**, plus `3.64%` `and_jneI0` and `2.36%` `addI_cmpI8_self_jnz`.

### 3.4 Existing `superTable` (32 Entries) Dynamic Utilization Audit

Several existing `superTable` entries occupy hot Primary slots while delivering negligible or zero traffic across all 8 suites:

| `sid` | `op` | Tier | Pattern | EQ8 Mean | TOT Share | Status |
|---:|---:|---|---|---:|---:|---|
| 1 | 2 | PRI | `SUPER(shlI64,addM64,ld8)` | **4.710%** | **3.212%** | Keep PRI (#3 overall; BigNum 22.2%) |
| 2 | 5 | PRI | `SUPER(shlI64,addM64)` | **2.355%** | **2.085%** | Keep PRI |
| 5 | 14 | PRI | `SUPER(shlI64,or,st8)` | **2.008%** | 0.935% | Keep PRI (BigNum 15.9%) |
| 3 | 7 | PRI | `SUPER(shlI64,addM64,ld4)` | **1.778%** | **2.708%** | Keep PRI |
| 14 | 38 | PRI | `SUPER(addM64,ld8,st8)` | **1.144%** | 0.536% | Keep PRI |
| 9 | 23 | PRI | `SUPER(cmpIult32,jnz)` | 0.835% | 0.509% | Keep PRI |
| 11,8,13,10,12,15 | 30,20,36,24,33,40 | PRI | `addM64+ld4`..`addM64+movI32+st1` | 0.317%–0.540% | 0.340%–0.773% | Demote to SEC in P42 |
| 7 | 19 | PRI | `SUPER(addI64,jmp)` | **0.080%** | **0.009%** | **Dead weight in PRI** -> Demote/Retire |
| 4 | **8** | PRI | `SUPER(addI32,jmp)` | **0.018%** | **0.012%** | **Dead weight in PRI** -> Demote/Retire |
| 6 | **15** | PRI | `SUPER(lshrI,addI64,jmp)` | **0.000%** | **0.000%** | **Zero hits in 8 suites** -> Retire! |
| 23 | **59** | SEC | `SUPER(st8,addI32,jmp)` | **0.004%** | **0.000%** | Near-zero -> Retire if budget tight |
| 17 | **49** | SEC | `SUPER(st8,addI64,jmp)` | **0.000%** | **0.000%** | **Zero hits in 8 suites** -> Retire! |

---

## 4. Empirical Clang 42-Arm Switch Cliff & Lifting Analysis

Lean 4 compiles `match op : UInt8 with | 0 => ... | 1 => ...` in `stepPacked` to a **nested chain of `lean_uint8_dec_eq` + `if (cmp == 0)` comparisons** (`test_lean_cliff.c` L307–329), NOT a C `switch`. Clang depends on LLVM `SimplifyCFG` to fold that `if-else` cascade into an LLVM `switch` lowered as a single indirect jump table (`jmpq *(%rax)`).

Testing Lean-generated functions `l_stepN__42`, `l_stepN__43`, `l_stepN__64`, `l_stepN__80` (contiguous arms `0..N-2` plus `255` hole) across `leanc` flag sets establishes a **hard 42-case ceiling in LLVM's branch-to-switch folder**:

| `leanc` / `clang` Flags | `arms = 42` (`sw`, `jmp*`, `.rodata`) | `arms = 43` | `arms = 64` | `arms = 80` |
|---|---|---|---|---|
| `-O2` | `[42]`, `1`, `0x400` | `[42]`, `1`, `0xa8` | `[22, 42]`, `2`, `0x400` | `[38, 42]`, `2`, `0x400` |
| `-O3` | `[42]`, `1`, `0x400` | `[42]`, `1`, `0xa8` | `[22, 42]`, `2`, `0x400` | `[38, 42]`, `2`, `0x400` |
| `-O1` | `[8, 42]`, `2`, `0x420` | `[8, 42]`, `2`, `0xc8` | `[22, 8, 42]`, `3`, `0x430` | `[38, 8, 42]`, `3`, `0x438` |
| `-O3 -mllvm -simplifycfg-branch-fold-threshold=100` | `[42]`, `1`, `0x400` | `[42]`, `1`, `0xa8` | `[22, 42]`, `2`, `0x400` | `[38, 42]`, `2`, `0x400` |
| `-O3 -mllvm -two-entry-phi-node-folding-threshold=100 -mllvm -bonus-inst-threshold=20` | `[42]`, `1`, `0x400` | `[42]`, `1`, `0xa8` | `[22, 42]`, `2`, `0x400` | `[38, 42]`, `2`, `0x400` |
| `-O3 -mllvm -jump-table-density=1 -mllvm -min-jump-table-entries=4` | `[42]`, `1`, `0x400` | `[42]`, `1`, `0xa8` | `[22, 42]`, `2`, `0x400` | `[38, 42]`, `2`, `0x400` |
| `-O3 -mllvm -max-jump-table-size=256` | `[42]`, `1`, `0x400` | `[42]`, `1`, `0xa8` | `[22, 42]`, `2`, `0x400` | `[38, 42]`, `2`, `0x400` |
| `-O3 -mllvm -simplifycfg-max-small-block-size=100` | `[42]`, `1`, `0x400` | `[42]`, `1`, `0xa8` | `[22, 42]`, `2`, `0x400` | `[38, 42]`, `2`, `0x400` |
| `-O3 -fno-jump-tables` | `[42]`, `0`, `0x0` | `[42]`, `0`, `0x0` | `[22, 42]`, `0`, `0x0` | `[38, 42]`, `0`, `0x0` |

**Conclusion:** Compiler `-mllvm` flags **do NOT lift the 42-arm cliff** on Lean's linear `if-else` cascade (`42` literal arms = **41 fast opcodes `0..40` + 1 Cold hole `255`** is the true single-jump-table limit). Beyond `42`, Clang always splits off a second range-checked jump table (`[22, 42]` at `64`, `[38, 42]` at `80`), so lifting Primary to `64` or `80` arms cleanly requires a source-level change (e.g., C FFI `switch` dispatch or an explicit binary/two-tier dispatch tree) rather than `-mllvm` flags.

---

## 5. Optimal Primary-42, Primary-64, and Primary-80 Dispatch Tables

Using `scripts/perf/fi_primary42_ranker.py`, we compute optimal Primary tables minimizing misses under **equal 8-suite weighting** (avoiding Kissat/Bitblast dominance) and compare against **total-dispatch weighting**:

### 5.1 Equal-Weighted Optimal Primary Tables (`42` vs `64` vs `80` Arms)

| Suite | `HEAD` P42 | **Opt P42 (`41+255`)** | `dSec` (P42) | **Opt P64 (`63+255`)** | **Opt P80 (`79+255`)** | Cold (`255`) |
|---|---:|---:|---:|---:|---:|---:|
| **Collatz** | 76.40% | **100.00%** | -23.60 pp | 100.00% | 100.00% | 0.00% |
| **UnionFind** | 39.07% | **85.43%** | -46.35 pp | 85.43% | 85.43% | 14.57% |
| **LRAT** (`50.67x`) | 57.26% | **73.97%** | **-16.71 pp** | **85.51%** | **90.73%** | 6.21% |
| **BigNum** | 65.13% | **91.17%** | -26.05 pp | 96.40% | 99.19% | 0.00% |
| **Arisca** (`35.85x`) | 81.41% | **88.26%** | **-6.86 pp** | **95.63%** | **98.04%** | 0.46% |
| **Bitblast** | 74.74% | 74.71% | +0.03 pp | 91.70% | 97.44% | 0.03% |
| **Cec** | 75.02% | 75.68% | -0.66 pp | 91.02% | 97.37% | 0.03% |
| **Kissat** | 76.32% | 72.84% | +3.48 pp | 90.71% | 97.08% | 0.05% |
| **EQ8-MEAN Prim** | **68.17%** | **82.76%** | **-14.59 pp** | **92.05%** | **95.66%** | 2.67% |
| **EQ8-MEAN Sec / Miss** | 29.16% / 31.83% | **14.57% / 17.24%** | — | **5.28% / 7.95%** | **1.67% / 4.34%** | 2.67% |
| **TOT-WGHT Prim / Sec** | 66.73% / 29.97% | **80.63% / 16.06%** | -13.91 pp | **91.25% / 5.45%** | **95.05% / 1.65%** | 3.30% |

*(Under `--weighting total`: P42 achieves `TOT Prim = 82.14%` (`Sec = 14.56%`) / `EQ8 = 80.54%`, penalizing LRAT to `60.01%` and Arisca to `77.41%`; equal weighting is strictly superior for cross-suite robustness while still capturing `80.63%` of total steps.)*

### 5.2 Exact Optimal Primary-42 Composition (12-for-12 Swap vs `HEAD`)

- **Promoted from Secondary -> Primary (`12`):**
  `103: incjlt` (`3.728%`), `44: xor` (`2.969%`), `61: jtst8` (`2.345%`), `42: st8` (`2.023%`), `41: ld1` (`1.182%`), `48: and` (`1.148%`), `46: jne` (`1.125%`), `57: mulI64` (`1.074%`), `68: ret` (`0.772%`), `70: call` (`0.772%`), `45: jmp` (`0.748%`), `86: cmpIuge_pool` (`0.663%`).
- **Demoted from Primary -> Secondary (`12`):**
  `15: SUPER(lshrI,addI64,jmp)` (`0.000%`), `8: SUPER(addI32,jmp)` (`0.018%`), `19: SUPER(addI64,jmp)` (`0.080%`), `31: xorI32` (`0.281%`), `40: SUPER(addM64,movI32,st1)` (`0.317%`), `33: SUPER(addI32,shlI64,addM64)` (`0.335%`), `24: SUPER(movI32,st4)` (`0.409%`), `18: ld8d` (`0.435%`), `34: jneI_pool` (`0.505%`), `36: SUPER(mov,jmp)` (`0.513%`), `20: SUPER(addI64,ld4)` (`0.526%`), `30: SUPER(addM64,ld4)` (`0.540%`).
- **Retained Core (`29` + `255`):** `[0 jult, 1 jeqI8, 2 SUPER(shlI64,addM64,ld8), 3 juge, 4 ld4x, 5 SUPER(shlI64,addM64), 6 st4, 7 SUPER(shlI64,addM64,ld4), 9 addM64, 10 movI32, 11 addI64, 12 lshrI, 13 jnz, 14 SUPER(shlI64,or,st8), 16 mov, 17 addI32, 21 shlI32, 22 st4x, 23 SUPER(cmpIult32,jnz), 25 ld4, 26 andI32, 27 jneI8, 28 ld8, 29 shlI64, 32 or, 35 jeq, 37 trunc32, 38 SUPER(addM64,ld8,st8), 39 subI64] + [255 COLD]`.

### 5.3 Primary-64, Primary-80, and Cold-Promotion Ceilings

- **Primary-64 (`63` + `255`)** keeps all 41 P42 opcodes plus restores `{18 ld8d, 20 SUPER(addI64,ld4), 24 SUPER(movI32,st4), 30 SUPER(addM64,ld4), 33 SUPER(addI32,shlI64,addM64), 34 jneI_pool, 36 SUPER(mov,jmp), 40 SUPER(addM64,movI32,st1)}` and promotes `{43 SUPER(movI32,movI32), 50 jtst_pool, 51 addM32, 53 SUPER(lshrI,juge), 55 SUPER(movI32,jmp), 56 SUPER(cmpIuge32,jnz), 60 SUPER(addM64,ld8,subb), 62 SUPER(ld4x,addI64), 63 SUPER(ld4x,st4), 64 SUPER(addM64,ld4x), 65 subM64, 66 ld1x, 67 jeqI_pool, 78 cmpIult32}` (**leaving only `{8, 15, 19, 31}` demoted** -> **`92.05%` EQ8 Primary**).
- **Primary-80 (`79` + `255`)** keeps all 63 P64 opcodes plus adds `{31 xorI32, 47 mulI32, 52 SUPER(addI64,ld8), 54 SUPER(addM64,ld1,jeqI8), 58 subI32, 73 SUPER(addM64,ld8), 74 cmpIuge32, 75 orI32, 77 st1, 79 SUPER(ld1x,cmpIsge8,jnz), 81 lshr, 83 shlM64, 85 addc64, 88 cmpIsge8, 90 cmpIeq32, 102 st1x}` (**leaving only dead/near-dead `{8, 15, 19}` out of Primary** -> **`95.66%` EQ8 Primary**, `1.67%` Sec).
- **If Cold-255 Fast Encodings (`COLD+`) Are Also Added (`mulI64_imm64, addI64_imm64, ashrI_amt63_sh0, sext_sh32_w64, negM_64, sext_sh56_w64, cmpI_slt_sh32, lshr_n32`):**
  - P42 ceiling: **`83.35%`** Primary / `16.63%` Sec / `0.03%` Cold (UnionFind Cold `14.57% -> 0.00%`; LRAT Cold `6.21% -> 0.10%`!).
  - P64 ceiling: **`93.26%`** Primary / `6.72%` Sec / `0.03%` Cold.
  - P80 ceiling: **`97.33%`** Primary / `2.65%` Sec / `0.03%` Cold.

---

## 6. Dynamic 1-Gram, 2-Gram, 3-Gram, and 4-Gram Census (Pre-SuperTable Raw Stream)

CFG-safe N-grams respect basic-block boundaries (`entry`, branch targets, and call-return fallthroughs); Trace N-grams record actual executed transitions across branches/loop headers.

### 6.1 Top-12 CFG-Safe 1-Grams & 2-Grams (% of Raw `VM.stepSafe`, EQ8 Mean)

| Rank | 1-Gram Pattern | EQ8 % | Suites | Top 2-Gram (CFG-Safe) | EQ8 % | Suites | Idiom Role |
|---:|---|---:|---:|---|---:|---:|---|
| 1 | `addM64` | 10.62% | 7 | `shlI64_3 -> addM64` | **4.30%** | 7 | 64-bit array index `b + (i<<3)` |
| 2 | `jeqI` | 6.19% | 8 | `addM64 -> ld864` | **4.21%** | 7 | Struct field / `ld8` load |
| 3 | `ld864` | 5.41% | 7 | `shlI64_2 -> addM64` | **2.54%** | 4 | 32-bit array index `b + (i<<2)` |
| 4 | `shlI64_3` | 4.33% | 7 | `addM64 -> ld432` | **1.87%** | 4 | Struct field / `ld4` load |
| 5 | `jnz` | 3.56% | 8 | `subI64_1 -> jtst` | 1.80% | 3 | Decrement & bit test (`Collatz 14.2%`) |
| 6 | `jneI` | 3.46% | 7 | `lshrI -> xor` | 1.51% | 1 | Hash mix (`UnionFind 12.1%`) |
| 7 | `st8` | 3.38% | 7 | `lshrI_1 -> jneI` | 1.19% | 1 | Parity branch (`Collatz 9.5%`) |
| 8 | `lshrI` | 2.88% | 6 | **`addI32_1 -> jult`** | **1.10%** | **4** | **32-bit `incjlt32` loop (`Arisca 6.0%, Kissat 1.4%`)** |
| 9 | `ld432` | 2.86% | 5 | `ld864 -> shlI64_1` | 1.09% | 4 | Shift-after-load (`BigNum 8.5%`) |
| 10 | `jult` | 2.72% | 6 | `or -> st8` | 1.09% | 2 | Word-store compose (`BigNum 8.5%`) |
| 11 | `jtst` | 2.69% | 6 | `st8 -> lshrI` | 1.07% | 1 | Limb shift-out (`BigNum 8.5%`) |
| 12 | `subI64_1` | 2.56% | 7 | `lshrI -> incjlt` | 1.07% | 1 | Limb loop tail (`BigNum 8.5%`) |

### 6.2 Top CFG-Safe 3-Grams, 4-Grams, and Dynamic Trace Transitions

| Rank | CFG-Safe 3-Gram | EQ8 % | Su | CFG-Safe 4-Gram | EQ8 % | Su | Dynamic Trace 2/3-Gram (`cross-BB`) | EQ8 % |
|---:|---|---:|---:|---|---:|---:|---|---:|
| 1 | `shlI64_3->addM64->ld864` | 3.42% | 7 | `shlI64_3->addM64->ld864->shlI64_1` | 1.07% | 1 | `shlI64_3->addM64` (2-tr) | 4.30% |
| 2 | `shlI64_2->addM64->ld432` | 1.46% | 4 | `addM64->ld864->shlI64_1->or` | 1.07% | 1 | `addM64->ld864` (2-tr) | 4.21% |
| 3 | `addM64->ld864->shlI64_1` | 1.07% | 1 | `ld864->shlI64_1->or->st8` | 1.07% | 1 | `jeqI->jeqI` (Collatz flag test) | 1.99% |
| 4 | `addM64->ld864->st8` | 0.83% | 2 | `or->st8->lshrI->incjlt` | 1.07% | 1 | `jeqI->subI64_1` | 1.96% |
| 5 | `shlI64_3->addM64->st8` | **0.63%** | **7** | **`shlI64_3->addM64->st8->incjlt`** | **0.44%** | **4** | **`incjlt->shlI64_3->addM64` (loop hdr!)** | **1.79%** |

**Architectural Takeaway from 3/4-Grams vs Existing `superTable`:**
Notice why naive frequent N-gram mining misleads: `shlI64_3 -> addM64 -> ld864` (`3.42%`), `shlI64_2 -> addM64 -> ld432` (`1.46%`), and `addM64 -> ld864 -> st8` (`0.83%`) are **already fused by `superTable` (`op 2`, `op 7`, `op 38`)**! Meanwhile, the **highest-value unfused 4-op chain hitting 4–7 suites is `shlI64_3 -> addM64 -> st8 -> incjlt` (`0.44%` standalone / `-0.984%` over `HEAD` via `st8x_incjlt`)**, while 1-suite BigNum/Collatz/UnionFind unrolled chains (`1.01%`–`1.07%` eq8 on `su=1`) are rejected or superseded by our `--min-suites 2` generic filter.

---

## 7. Top-22 Generic `Pack64` SuperInstructions (`<= 6` Operand Bytes)

Every candidate below is strictly pure-bytecode (`op:1 + <=6B operands` in `UInt64`, verified CFG/liveness safe via backward liveness bitmasks, hitting **>= 2 suites**, using `Int16` relative offsets justified by `max |rel_tgt| = 1,874`). Greedy non-overlapping exact basic-block DP selects the optimal 22 additions over `HEAD` `superTable`:

| # | `tot#` | Candidate (`Arity`, `Ops B`) | Generic Semantics & `Pack64` Layout (`op:1 + <=6B`) | Guard | `dEQ8` | `dTOT` | `CumEQ8` | Hot Suites (`<= -0.05%`) |
|---:|---:|---|---|---|---:|---:|---:|---|
| **1** | 4 | `incjlt32` (2op, 6B) | `i:=(i+1)&&&u32; if i<lim goto rel16` (`i:1,lim:1,tgt/rel:<=4`) | `none` | **-1.408%** | -0.684% | -1.408% | **Ar -8.15%**, Ki -1.49%, Bi -0.88%, Ce -0.75% |
| **2** | 1 | `lshrI_jneI8` (2op, 6B) | `d:=a>>>amt; if d!=imm8 goto rel16` (`d,a,amt,imm8:1,rel16:2`) | `none` | **-1.192%** | **-1.065%** | -2.600% | **Co -9.49%**, Ar -0.03% |
| **3** | 7 | `st8_incjlt` (2op, 6B) | `mem64[p]:=v; i+=1; if i<lim goto rel16` (`v,p,i,lim:1,rel16:2`) | `none` | **-1.040%** | -0.656% | -3.640% | **BN -4.24%**, LR -2.16%, UF -1.62%, Ce -0.17%, Bi -0.07%, Ki -0.06% |
| **4** | 5 | `cmpIpool16_jnz` (2op, 6B) | `if cmpI(op_w, a, consts[pool16]) goto rel16` (`a,op_w:1,pool16:2,rel16:2`) | `deadBr(d)` | **-0.632%** | -0.582% | -4.272% | **Co -4.71%**, Ki -0.12%, Ce -0.09%, Bi -0.08%, Ar -0.07% |
| **5** | 9 | `addI_self_jcc` (2op, 6B) | `a:=(a+imm8)&&&w; if cmp(a,b) goto rel16` (`a,b,imm8,cmp_w:1,rel16:2`) | `none` | **-0.555%** | -0.258% | -4.827% | **LR -2.56%**, Ar -0.63%, Bi -0.49%, Ce -0.47%, Ki -0.29% |
| **6** | 2 | **`st8x_incjlt`** (4op, 6B) | `mem64[b+(i<<<3)]:=v; i+=1; if i<lim goto rel16` (`v,b,i,lim:1,rel16:2`) | `dead(shl,add)` | **-0.492%** | -0.375% | -5.319% | **LR -2.16%** (*-4.33% solo*), **UF -1.62%** (*-3.24%*), Bi -0.16% |
| **7** | 14 | **`addI_cmpI8_self_jnz`** (3op, 6B) | `a:=(a+immA)&&&w; if cmp(a,immB) goto rel16` (`a,iA,iB,cmp_w:1,rel16:2`) | `dead(t)` | **-0.485%** | -0.215% | -5.804% | **Ar -2.36%**, LR -0.58%, Ki -0.42%, Bi -0.31%, Ce -0.20% |
| **8** | 21 | `and_jneI0` (2op, 6B) | `if (a&&&b)!=0 goto tgt` (`a,b:1,tgt32:4` or `rel16:2`) | `deadBr(d)` | **-0.472%** | -0.042% | -6.277% | **Ar -3.64%**, Ce -0.08%, Bi -0.06% |
| **9** | 22 | `ld1_inc1` (2op, 3B) | `d:=mem8[p_in]; p_out:=p_in+1` (`d,p_out,p_in:1`) | `none` | **-0.438%** | -0.005% | -6.714% | **LR -3.44%**, Ar -0.06% |
| **10** | 3 | `subI_self_jnz` (2op, 5B) | `d:=(a-imm8)&&&64; if d!=0 goto rel16` (`d,a,imm8:1,rel16:2`) | `none` | **-0.420%** | **-0.740%** | -7.135% | **UF -3.24%**, Co -0.12% |
| **11** | 6 | `trunc32_st4` (2op, 2B) | `mem32[p]:=v` (`v,p:1`) | `dead(trunc)` | -0.387% | -0.440% | -7.522% | Ce -0.92%, Bi -0.87%, LR -0.79%, Ki -0.45%, Ar -0.07% |
| **12** | 13 | `ld_jccI8` (2op, 6B) | `d:=mem{1,4,8}[b]; if d==/!=imm8 goto rel16` (`d,b,imm8,sz:1,rel16:2`) | `none` | -0.386% | -0.218% | -7.908% | **LR -1.97%**, Ki -0.50%, Ce -0.34%, Bi -0.27% |
| **13** | 11 | `cmpI8_jnz` (2op, 5B) | `if cmpI(cmp_sh, a, imm8) goto rel16` (`a,cmp_sh,imm8:1,rel16:2`) | `deadBr(d)` | -0.322% | -0.235% | -8.230% | **LR -1.28%**, Ce -0.57%, Bi -0.49%, Ki -0.17%, Ar -0.07% |
| **14** | 8 | `ld_juge` (2op, 6B) | `d:=mem{4,8}[b]; if d>=u rhs goto rel16` (`d,b,rhs,sz:1,rel16:2`) | `none` | -0.226% | -0.276% | -8.456% | Ce -0.57%, Ki -0.54%, Bi -0.38%, Ar -0.32% |
| **15** | 16 | `st8x` (3op, 5B) | `mem64[b+(i<<<3)+disp16]:=v` (`v,b,i:1,disp16:2`) | `dead(shl,add)` | -0.191% | -0.164% | -8.647% | Ar -0.67%, Bi -0.29%, Ki -0.24%, Ce -0.22%, LR -0.10% |
| **16** | 12 | `addM64_st4` (2op, 3B) | `mem32[b+off]:=v` (`v,b,off:1`) | `dead(add)` | -0.166% | -0.229% | -8.813% | Ki -0.54%, Ce -0.40%, Bi -0.28%, Ar -0.12% |
| **17** | 10 | `addI_jcc_live` (2op, 6B) | `d:=(a+imm4)&&&w; if cmp(d,rhs) goto rel16` (`d,a,rhs,imm4_cmp:1,rel16:2`) | `none` | -0.160% | -0.237% | -8.973% | Bi -0.49%, Ce -0.35%, Ki -0.25%, Ar -0.18% |
| **18** | 17 | `ld_jult` (2op, 6B) | `d:=mem{4,8}[b]; if d<u rhs goto rel16` (`d,b,rhs,sz:1,rel16:2`) | `none` | -0.129% | -0.130% | -9.102% | Ar -0.43%, Ki -0.31%, Bi -0.17%, Ce -0.12% |
| **19** | 15 | `ld4x_jtst_pool16` (2op, 6B) | `if (mem32[b+(i<<<2)]&&&consts[pool16])!=0 goto rel16` (`b,i:1,pool:2,rel:2`) | `deadBr(d)` | -0.119% | -0.204% | -9.221% | Bi -0.45%, Ce -0.34%, Ki -0.17% |
| **20** | 20 | `trunc8_st1` (2op, 2B) | `mem8[p]:=v` (`v,p:1`) | `dead(trunc)` | -0.103% | -0.042% | -9.324% | **LR -0.59%**, Ce -0.10%, Bi -0.06%, Ki -0.08% |
| **21** | 18 | `ld_jne_jeq` (2op, 6B) | `d:=mem{4,8}[b]; if d==/!=rhs goto rel16` (`d,b,rhs,sz:1,rel16:2`) | `none` | -0.093% | -0.060% | -9.417% | Ar -0.23%, LR -0.20%, Ki -0.14%, Ce -0.11%, Bi -0.06% |
| **22** | 19 | `st4_incjlt` (2op, 6B) | `mem32[p]:=v; i+=1; if i<lim goto rel16` (`v,p,i,lim:1,rel16:2`) | `none` | -0.033% | -0.044% | **-9.450%** | Ce -0.14%, Bi -0.07%, Ki -0.05% |

*Notes:* Both `--weighting equal` and `--weighting total` select the **exact same 22-pattern set** (only ordering differs, e.g. `lshrI_jneI8`, `st8x_incjlt`, `subI_self_jnz` rank `#1,#2,#3` by total dispatches). Notice `st8x_incjlt` saves **3 dispatches per hit** (`4op -> 1`), so standalone `-0.984%` EQ8 split cleanly after `st8_incjlt` claims the unindexed suffix leaving `-0.492%` marginal gain for full 4-op indexed loops!

---

## 8. Predicted Dispatch Reduction & Primary-42 Fragmentation Trade-off

### 8.1 Exact Predicted Dispatch Reduction per Suite (`HEAD` + Top-22 FI-5)

| Suite | Raw `VM.stepSafe` | `HEAD` (`super32`) | **Post-FI5 (`+Top22`)** | Incremental vs `HEAD` | Combined vs Raw |
|---|---:|---:|---:|---:|---:|
| **Collatz** | 161,649,524 | 161,649,522 | **138,510,920** | **-14.31%** | -14.31% |
| **UnionFind** | 390,675,076 | 323,788,328 | **302,816,726** | **-6.48%** | -22.49% |
| **LRAT** (`50.67x`) | 2,272,263 | 2,028,620 | **1,707,255** | **-15.84%** | **-24.87%** |
| **BigNum** | 153,609,800 | 82,545,200 | **78,909,200** | **-4.40%** | **-48.63%** |
| **Arisca** (`35.85x`) | 10,173,333 | 7,095,777 | **5,887,747** | **-17.02%** | **-42.13%** |
| **Bitblast** | 612,838,312 | 469,651,786 | **442,485,706** | **-5.78%** | -27.80% |
| **Cec** | 127,135,727 | 99,364,728 | **93,447,927** | **-5.95%** | -26.50% |
| **Kissat** | 389,859,151 | 297,249,853 | **280,009,549** | **-5.80%** | -28.18% |
| **EQ8-MEAN** | — | — | — | **-9.45%** | **-29.36%** |
| **TOT-WGHT** | **1,848,213,186** | **1,443,373,814** | **1,343,775,030** | **-6.90%** | **-27.29%** |

### 8.2 Spotlight Synthesis: What Fixes LRAT (`50.67x`) & Arisca (`35.85x`)?

- **LRAT (`-15.84%` dispatches + `-16.71 pp` Sec miss):**
  1. `ld1_inc1` (`-3.44%`), `addI_self_jcc` (`-2.56%`), `st8x_incjlt` (`-2.16%`) + `st8_incjlt` (`-2.16%`), `ld_jccI8` (`-1.97%`), `cmpI8_jnz` (`-1.28%`), `trunc32_st4` (`-0.79%`), `trunc8_st1` (`-0.59%`), `addI_cmpI8_self_jnz` (`-0.58%`) slash LRAT's parser/trail/clause-check inner loops by `-15.84%`.
  2. Promoting `ld1`, `st8`, `xor`, `jtst8`, `incjlt`, `jne` into Primary-42 drops LRAT's Secondary rate from `36.52% -> 19.81%`.
  3. Encoding the 4 missing Cold scalar ops (`ashrI`, `sext`, `negM`, `cmpI_sge`) drops LRAT Cold exits from **`6.21% -> 0.10%`**.
- **Arisca (`-17.02%` dispatches + `-6.86 pp` Sec miss):**
  1. `incjlt32` (`-8.15%`), `and_jneI0` (`-3.64%`), `addI_cmpI8_self_jnz` (`-2.36%`), `st8x` (`-0.67%`), `addI_self_jcc` (`-0.63%`), `ld_jult` (`-0.43%`), `ld_juge` (`-0.32%`) remove **`1,208,030` dispatches** cleanly (`-42.13%` total vs raw `VM.stepSafe`).
  2. Promoting `incjlt`, `and`, `st8` into Primary-42 lifts Arisca to **`88.26%` Primary** (`95.63%` at 64 arms).

### 8.3 Budget K-Ablation: Dispatch Reduction vs Primary-42 Fragmentation

Adding new superinstructions splits existing base-opcode frequencies across multiple specialized opcodes, lowering joint Primary-42 hit coverage from **`82.76%` (`K=0`) to `75.38%` (`K=22`, where 3 FI-5 ops enter P42: `incjlt32` `1.64%`, `lshrI_jneI8` `1.39%`, `cmpIpool16_jnz` `0.73%`)**. Modeling per-dispatch cost as `(Prim = 1.0, Sec = 1.8, Cold = 4.0)` weighted by remaining `newVM / headVM` proves **net dispatch cost strictly decreases all the way to `K = 22`**, with or without retiring weak `super32` entries (`ops 8, 15, 49, 59`):

| `K_new` | EQ8 `dVM` | LRAT `dVM` | Arisca `dVM` | P42 Hit / Sec (`Cost`) | P64 Hit / Sec (`Cost`) | P80 Hit / Sec (`Cost`) | `K` Retire Weak `super32` (`4` ops) |
|---:|---:|---:|---:|---|---|---|---:|
| `0` | -0.00% | -0.00% | -0.00% | **82.8% / 14.6%** (`1.197`) | **92.1% / 5.3%** (`1.122`) | **95.7% / 1.7%** (`1.093`) | Baseline opt |
| `5` | -4.83% | -4.72% | -8.88% | 79.5% / 17.7% (`1.169`) | 90.5% / 6.8% (`1.085`) | 94.8% / 2.4% (`1.050`) | — |
| `8` | -6.28% | -7.46% | -14.88% | 78.1% / 19.1% (`1.162`) | 89.2% / 8.0% (`1.078`) | 94.1% / 3.1% (`1.041`) | — |
| `10` | -7.13% | -10.91% | -14.94% | 76.9% / 20.2% (`1.161`) | 88.3% / 8.8% (`1.076`) | 93.5% / 3.6% (`1.036`) | — |
| `12` | -7.91% | -13.67% | -15.02% | 76.6% / 20.4% (`1.153`) | 87.9% / 9.2% (`1.070`) | 93.2% / 3.9% (`1.030`) | — |
| `15` | -8.65% | — | — | 76.0% / 21.0% (`1.147`) | 87.3% / 9.8% (`1.065`) | 92.7% / 4.4% (`1.025`) | -8.62% (`cost=1.148`) |
| `18` | -9.10% | — | — | 75.5% / 21.6% (`1.146`) | 86.8% / 10.3% (`1.064`) | 92.2% / 4.9% (`1.025`) | -9.08% (`cost=1.146`) |
| **22** | **-9.45%** | **-15.84%** | **-17.02%** | **75.4% / 21.7%** (**`1.142`**) | **86.6% / 10.5%** (**`1.062`**) | **92.0% / 5.1%** (**`1.022`**) | -9.42% (`cost=1.142`) |

**Deployment Recommendation:**
- **Stage 1 (Zero new semantics, highest Primary ROI):** Deploy the **12-for-12 Primary-42 re-ranking** (and retire dead `op 15` / `op 49`), capturing `82.76%` Primary immediately.
- **Stage 2 (`FI-5` Pure-Bytecode SuperOps + Cold-255 Scalar Fix):** Implement the **Top-16 to Top-22 generic `Pack64` SuperOps** (starting with `#1 incjlt32`, `#2 lshrI_jneI8`, `#3 st8_incjlt`, `#6 st8x_incjlt`, `#5 addI_self_jcc`, `#7 addI_cmpI8_self_jnz`, `#8 and_jneI0`, `#9 ld1_inc1`, `#10 subI_self_jnz`, `#11 trunc32_st4`, `#12 ld_jccI8`) plus `ashrI`/`sext`/`negM` fast opcodes — cutting dispatches **`-9.45%` EQ8 (`-15.84%` LRAT, `-17.02%` Arisca)** — and lift the `SimplifyCFG` 42-arm switch cliff so Primary expands to **64 (`86.6%` post-FI5) or 80 (`92.0%`) arms**.

---

## 9. Anti-Overfitting Audit & Reproduction Commands

1. **Zero program-specific constants:** Every candidate superop operates purely over virtual registers, memory widths, generic ALU/branch flags, `Int8` small immediates, or existing `consts[pool16]` indices.
2. **Multi-suite generality:** All 22 selected superops hit **>= 2 distinct suites** (`--min-suites 2`, typically 3–7 suites). `Kissat`'s incremental reduction (`-5.80%`) is **smaller** than BigNum/Collatz/LRAT/Arisca, confirming zero SAT-specific bias (`EQ8 = -9.45%`).
3. **Strict CFG + liveness soundness:** Verified on all 28 trace programs that no superop crosses a basic-block leader and no fused dead-intermediate instruction (`dead`, `deadBr`) escapes into live downstream uses.

```bash
# Built-in unit self-tests (zero external trace files required):
python3 -B scripts/perf/fi_primary42_ranker.py --self-test
python3 -B scripts/perf/fi_superop_miner.py --self-test

# Full 8-suite analysis against captured trace directory ($TRACE_DIR):
python3 -B scripts/perf/fi_primary42_ranker.py --trace-dir "$TRACE_DIR" --arms 42,64,80 --weighting equal --json-out "$SCR/primary42_equal.json"
python3 -B scripts/perf/fi_superop_miner.py --trace-dir "$TRACE_DIR" --top-k 22 --min-suites 2 --weighting equal --json-out "$SCR/superop_equal.json"
```
