# 8-Suite Dual-Arch Static Assembly Census & RACE-6 Micro-Analysis (`6f898710a`)

- **Baseline commit:** `6f898710a` (`main` warm-base; includes `M0+A1`, `U1`, `X6-P1`, `C4`, `P1-RET+M4-ADDR`, `A1-FRAME`)
- **Tooling:** [c0_8suite_profile.py](file:///usr/local/google/home/andreser/kraken/leanqbe/wt/perf-compiler-cmp1-8suite-dual-arch-census/scripts/perf/c0_8suite_profile.py), [asm_census.py](file:///usr/local/google/home/andreser/kraken/leanqbe/wt/perf-compiler-cmp1-8suite-dual-arch-census/scripts/perf/asm_census.py), [dup_edge_blocks.py](file:///usr/local/google/home/andreser/kraken/leanqbe/wt/perf-compiler-cmp1-8suite-dual-arch-census/scripts/perf/dup_edge_blocks.py)
- **Comparison:** Verified LeanQbe backend (`leanqbe` x86-64 & `leanqbe-arm64` AArch64, default passes, `lrat_policy=b5`) vs `clang -O3` (`-target x86_64-linux-gnu` and `-target aarch64-linux-gnu`) across all **8 C0 suites** (`656` matched functions total).

---

## 1. Executive Summary

- **8-Suite Geomean (`LeanQbe / clang -O3`, matched functions):**
  - **x86-64:** **`.text` bytes = `0.929x`**, **active code bytes = `0.946x`**, **active insns = `0.920x`**. Aggregate across 656 matched functions: `424,083 -> 478,663 B` (`+54,580 B`, `1.129x`), dominated by Kissat (`+64,879 B`), while LeanQbe beats `clang -O3` on **UnionFind (`0.517x`)**, **BigNum (`0.547x`)**, and **LRAT (`0.933x`)**.
  - **AArch64:** **`.text` bytes = `1.019x`**, **active code bytes = `0.940x`**, **active insns = `0.940x`**. Aggregate across 656 matched functions: `345,444 -> 440,464 B` (`+95,020 B`, `1.275x`). Crucially, **active instructions (`0.940x`) already beat `clang -O3` in geometric mean**, and **alignment NOPs alone (`19,344 B` vs `clang`'s `0 B`) flip AArch64 `.text` geomean from `0.958x` (`--no-loop-align`) to `1.019x`**.
- **Top Cross-Suite Regressions Discovered by Dual-Arch Disassembly:**
  1. **Bitblast (`1.067x` x64 / `1.276x` A64):** `bv_read_u32` performs 4 separate `u8` loads + `shl`/`orr` byte assembly. `clang -O3` combines these into a single `movl`/`ldr w`, whereas LeanQbe emits `312` `ext_mov` (`movzbl`) on x64 (vs `clang` `7`) and ~35 extra insns in `bv_validate_node` alone (`+1,456 B` x64 / `+1,052 B` A64).
  2. **Cec (`1.102x` x64 / `1.286x` A64):** `ZeroPeel`/unrolling 4x-unrolls `cec_sim_chunk`'s input-mask loop containing a 6-way switch (`j == 0..5`) + 64-bit masks (`+992 B` / `3.82x` x64, `+880 B` / `3.89x` A64), plus `cec_clear_local` 4x-unrolls an indirect scatter store while A64 re-materializes `mov x17, #0xffffffff` on every arm (`36 -> 176 B`, `4.89x`).
  3. **Arisca (`1.062x` x64 / `0.981x` A64):** **45 of 46 functions beat `clang` decisively (`0.835x` x64, `0.843x` A64)**, but `ar_do_gate` alone regresses **`3,488 -> 10,336 B` (`+6,848 B`, `2.96x`) on x64** and **`2,820 -> 6,496 B` (`+3,676 B`, `2.30x`) on A64** because LeanQbe inlines + fully scalar-unrolls the 16-word `cx->dense` array loops (`416 str / 435 ldr` on A64; `310` stack ops on x64) where `clang` keeps helpers outlined (`30` vs `16` calls) or NEON-paired (`40 vec_stp`).
  4. **Kissat (`1.207x` x64 / `1.365x` A64):** Driven on both ISAs by edge-split copy trampolines (`1,031` / `6,744 B` x64; `1,208` / `10,196 B` A64), duplicated merge blocks (`2,425` instances / `25,147 B` x64; `2,122` / `22,480 B` A64), extra spills/reloads (`+3,503` x64; `+1,322` A64), extra unconditional branches (`+3,377` x64; `+3,279` A64), plus AArch64-specific alignment NOPs (`14,592 B`, of which `9,716 B` are fallthrough NOPs) and `x16`/`x17` scratch sequences (`3,906` `x16` + `6,065` `x17` across all 8 suites).
- **RACE-6 (`ar_merge_products` on ARM64):** LeanQbe's `ar_merge_products` is already smaller (`896 B` / `215 insns` vs `clang` `1,748 B` / `437 insns`) because `clang` inlines `ar_gallop`/`ar_mcmp`/`ar_cadd` and emits a `144`-insn runtime alias check (`0x1ee0..0x2120`) guarding a 4x NEON copy loop (`13 insns / 4 elems = 3.25 insns/elem`). However, LeanQbe's inner copy loop (`0x1d30..0x1d5c`) executes `12 insns/elem` (scalar indexed `ldr/str`), and outer-loop calls spill/reload `56` times (`vs 40`). Variant **B** (`2x` pointer-bumped `ldp`/`stp x`) captures `~3.4x` copy-loop insn reduction in tiny code without `clang`'s 576 B alias guard; Variant **A** (`ldp`/`stp q`) captures `3.7x` per element for large `e - cur`.

---

## 2. Full 8-Suite Dual-Arch Census (`6f898710a`)

### 2.1 Dual-Arch `.text`, Active Code, and Active Instruction Summary

| Suite | Matched Fns | x64 clang B | x64 QBE B | x64 `.text` Ratio | x64 Insns (C / Q) | x64 Insns Ratio | ARM64 clang B | ARM64 QBE B | ARM64 `.text` Ratio | ARM64 Code Ratio | ARM64 Insns (C / Q) | ARM64 Insns Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Collatz** | 2 | 192 | 268 | **1.396x** | 53 / 67 | 1.264x | 204 | 276 | **1.353x** | 1.157x | 51 / 59 | 1.157x |
| **LRAT** | 8 | 5,058 | 4,720 | **0.933x** | 1,385 / 1,275 | 0.921x | 5,328 | 4,532 | **0.851x** | 0.782x | 1,332 / 1,042 | 0.782x |
| **UnionFind** | 3 | 1,584 | 819 | **0.517x** | 339 / 204 | 0.602x | 1,340 | 776 | **0.579x** | 0.495x | 335 / 166 | 0.495x |
| **BigNum** | 38 | 31,690 | 17,337 | **0.547x** | 7,714 / 4,476 | 0.580x | 22,740 | 18,096 | **0.796x** | 0.739x | 5,685 / 4,200 | 0.739x |
| **Arisca** | 46 | 32,676 | 34,697 | **1.062x** | 8,014 / 7,847 | 0.979x | 29,844 | 29,288 | **0.981x** | 0.945x | 7,461 / 7,052 | 0.945x |
| **Bitblast** | 65 | 28,671 | 30,604 | **1.067x** | 7,987 / 8,072 | 1.011x | 24,064 | 30,696 | **1.276x** | 1.224x | 6,016 / 7,361 | 1.224x |
| **Cec** | 40 | 11,042 | 12,169 | **1.102x** | 2,988 / 3,186 | 1.066x | 9,564 | 12,304 | **1.286x** | 1.214x | 2,391 / 2,902 | 1.214x |
| **Kissat** | 454 | 313,170 | 378,049 | **1.207x** | 76,300 / 91,239 | 1.196x | 252,360 | 344,496 | **1.365x** | 1.306x | 63,090 / 82,426 | 1.306x |
| **Sum (Matched)** | **656** | **424,083** | **478,663** | **1.129x** | **104,780 / 116,366** | **1.111x** | **345,444** | **440,464** | **1.275x** | **1.218x** | **86,361 / 105,208** | **1.218x** |
| **8-Suite Geomean** | - | - | - | **0.929x** | - | **0.920x** | - | - | **1.019x** | **0.940x** | - | **0.940x** |

*Symbol-matching notes:*
- **UnionFind:** C driver `c0_bench_driver.c` names the non-inline function `uf_union_c` (`48 B` x64 / `72 B` A64), while `UnionFindProg.lean` names it `union` (`64 B` x64 / `80 B` A64), so exact-name matching covers the `3` shared symbols (`find`, `unionInline`, `uf_bench_run`); including `uf_union_c <-> union` yields `1,632 -> 883 B (0.541x)` x64 and `1,412 -> 856 B (0.606x)` A64.
- **LRAT:** `lrat_c.o` exports `lb_read_dimacs_nat` (`112 B` x64 / `144 B` A64), which is absent as an exported symbol in `lratBytesModule` (`8` exported fns matched).
- **BigNum:** `clang` (`bignum_r0.o` + `bignum_r1.o`) has `39` functions (`1` unmatched = `2 B`/`4 B` `lcnf_panic` stub), while `bignumFiMod` exports **`81` functions** (`29,609 B` x64, `7,577` insns; `30,720 B` A64, `7,213` insns) including `43` `lcnf_array_*` / `lcnf_ba_*` helpers; the `38` matched functions compare `clang` `31,690` vs `17,337 B` (x64) and `22,740` vs `18,096 B` (A64).

### 2.2 x86-64 Instruction Category & Layout Audit (Matched Census; Layout Across Module Objects)

| Suite | NOP B (C / Q) | Spills+Rel (C / Q) | `reg_mov` (C / Q) | `ext_mov` (C / Q) | `imm_mov` (C / Q) | `cmov+setcc` (C / Q) | `lea` (C / Q) | SIMD (C / Q) | `uncond_br` (C / Q) | CopyTramp (B) | ConstRetT | DupBlks (B) | FallNOP B |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Collatz** | 40 / 57 | 0 / 0 | 4 / 4 | 0 / 0 | 3 / 7 | 0 / 0 | 2 / 2 | 0 / 0 | 3 / 10 | 5 (29) | 4 | 1 (7) | 1 |
| **LRAT** | 340 / 190 | 66 / 59 | 138 / 104 | 73 / 43 | 15 / 13 | 7 / 29 | 68 / 49 | 0 / 0 | 53 / 72 | 16 (108) | 4 | 32 (311) | 110 |
| **UnionFind** | 162 / 60 | 37 / 20 | 36 / 19 | 0 / 0 | 17 / 11 | 2 / 5 | 9 / 11 | 34 / 0 | 12 / 8 | 1 (4) | 1 | 0 (0) | 21 |
| **BigNum** | 2,267 / 802 | 152 / 255 | 816 / 405 | 64 / 52 | 314 / 198 | 147 / 86 | 251 / 97 | 229 / 0 | 329 / 374 | 60 (451) | 26 | 69 (618) | 230 |
| **Arisca** | 1,792 / 736 | 740 / 999 | 825 / 625 | 39 / 58 | 204 / 235 | 138 / 109 | 327 / 234 | 357 / 0 | 300 / 415 | 144 (737) | 27 | 118 (1,011) | 254 |
| **Bitblast** | 1,240 / 1,237 | 478 / 538 | 1,170 / 891 | **7 / 312** | 154 / 267 | 258 / 152 | 503 / 417 | 103 / 0 | 222 / 601 | 68 (420) | 38 | 243 (2,530) | 254 |
| **Cec** | 596 / 549 | 70 / 156 | 362 / 380 | 5 / 43 | 82 / 129 | 77 / 37 | 93 / 97 | 21 / 0 | 57 / 161 | 67 (521) | 32 | 20 (182) | 140 |
| **Kissat** | 14,912 / 11,466 | 7,712 / 11,215 | 6,987 / 6,773 | 646 / 444 | 2,088 / 3,299 | 2,069 / 2,350 | 3,254 / 3,435 | 1,888 / 0 | 3,044 / 6,421 | 1,031 (6,744) | 255 | 2,425 (25,147) | 3,704 |
| **Total** | **21,349 / 15,097** | **9,255 / 13,242** | **10,338 / 9,201** | **834 / 952** | **2,877 / 4,159** | **2,698 / 2,768** | **4,507 / 4,342** | **2,632 / 0** | **4,020 / 8,062** | **1,392 (9,014)** | **387** | **2,908 (29,806)** | **4,714** |

### 2.3 AArch64 Instruction Category, Pairing, Scratch-Reg & Layout Audit

| Suite | QBE NOP B (FallNOP B) | LitPool B | Spills+Rel (C / Q) | `reg_mov` (C / Q) | `imm_mov` (C / Q) | `csel+cinc+ccmp` (C / Q) | `add x16` (C / Q) | `x17` (C / Q) | `stp`/`ldp` Slot Pair% (C / Q) | `uncond_br` (C / Q) | CopyTramp (B) | ConstRetT | DupBlks (B) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Collatz** | 40 (12) | 0 | 0 / 0 | 4 / 4 | 4 / 9 | 0 / 0 | 0 / 0 | 0 / 4 | 0% / 0% | 3 / 10 | 5 (40) | 4 | 1 (8) |
| **LRAT** | 364 (292) | 0 | 42 / 33 | 94 / 62 | 16 / 50 | 18 / 37 | 3 / 21 | 94 / 20 | 37.1% / 43.2% | 72 / 66 | 13 (112) | 4 | 33 (352) |
| **UnionFind** | 72 (52) | 40 | 22 / 17 | 13 / 9 | 70 / 6 | 0 / 5 | 0 / 0 | 0 / 21 | 54.5% / 51.0% | 13 / 5 | 1 (8) | 0 | 0 (0) |
| **BigNum** | 1,264 (1,088) | 32 | 246 / 366 | 378 / 303 | 419 / 403 | 148 / 91 | 34 / 91 | 69 / 238 | 56.5% / 34.1% | 282 / 381 | 53 (424) | 26 | 122 (1,864) |
| **Arisca** | 1,072 (704) | 8 | 259 / 434 | 284 / 325 | 230 / 620 | 182 / 111 | 84 / 108 | 318 / 163 | 31.5% / 20.5% | 251 / 394 | 153 (1,268) | 27 | 114 (1,152) |
| **Bitblast** | 1,244 (600) | 8 | 456 / 494 | 637 / 540 | 243 / 710 | 227 / 164 | 39 / 341 | 125 / 700 | 52.5% / 31.2% | 203 / 598 | 73 (656) | 48 | 235 (2,680) |
| **Cec** | 696 (392) | 0 | 227 / 230 | 246 / 283 | 126 / 244 | 70 / 41 | 4 / 43 | 13 / 157 | 53.4% / 37.5% | 54 / 155 | 67 (556) | 40 | 22 (192) |
| **Kissat** | 14,592 (9,716) | 200 | 4,189 / 5,511 | 4,742 / 4,571 | 3,325 / 6,697 | 1,900 / 2,538 | 386 / 1,206 | 1,859 / 4,762 | 35.6% / 25.6% | 2,624 / 5,903 | 1,208 (10,196) | 289 | 2,122 (22,480) |
| **Total** | **19,344 (12,856)** | **288** | **5,441 / 7,085** | **6,398 / 6,097** | **4,433 / 8,739** | **2,545 / 2,987** | **550 / 1,810** | **2,478 / 6,065** | **37.8% / 25.4%** | **3,502 / 7,512** | **1,573 (13,260)** | **438** | **2,649 (28,728)** |

*Note:* `clang` emits **0 NOP bytes** across all `656` functions on AArch64. Aggregate AArch64 `stp`/`ldp` vs `str`/`ldr` counts across matched functions: `clang` = `2,369 stp + 3,085 ldp` vs `5,993 str + 11,819 ldr` (`37.8%` slot pair ratio; `19,344 B` NOPs omitted vs `clang`), LeanQbe = `2,261 stp + 2,126 ldp` vs `9,153 str + 15,361 ldr` (`25.4%` slot pair ratio). Total matched `lit_pool_loads` on AArch64: `clang = 66` (`adrp`), LeanQbe = `274` (`256` in Kissat, `10` in UnionFind, `6` in BigNum, `1` in Arisca, `1` in Bitblast; literal pool data words = `288 B`).

---

## 3. Zero-Code-Cost Compiler Flag Ablations (`6f898710a`)

| Variant | x64 `.text` GM | x64 Code GM | x64 Insns GM | x64 Total Text Delta | A64 `.text` GM | A64 Code GM | A64 Insns GM | A64 Total Text Delta | Key Per-Suite Highlights |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`default` (Base)** | `0.9292` | `0.9464` | `0.9199` | `478,663 B` | `1.0194` | `0.9396` | `0.9396` | `440,464 B` | Baseline (`merge-rets`, `path-cond-min-size` default, loop `.p2align 4`) |
| **`--no-loop-align`** | **`0.8774`** | `0.9431` | `0.9199` | **`-10,975 B`** | **`0.9578`** | `0.9389` | `0.9389` | **`-15,512 B`** | `-22.76%` Collatz x64 / `-13.04%` A64; `-8,672 B` Kissat x64 / `-12,032 B` A64; `-7.24%` LRAT A64 |
| **`no-merge-rets`** | `1.0020` | `1.0456` | `1.1172` | `+34,474 B` | `1.1766` | `1.1127` | `1.1127` | `+53,176 B` | Catastrophic regression without `merge-rets`: Cec `+19.80%` x64 / `+33.06%` A64, Bitblast `+17.34%` / `+25.15%`, Arisca `+9.67%` / `+20.02%`; removes `1,002` x64 / `1,021` A64 `uncond_br` in Kissat at the cost of massive epilogue duplication |
| **`path-cond-min-size=0`** | `0.9220` | `0.9402` | `0.9131` | `-1,328 B` | `1.0124` | `0.9339` | `0.9339` | `-1,168 B` | Helps UF (`-3.91%`/`-4.12%`), BigNum (`-256 B`/`-160 B`), Bitblast (`-224 B`/`-80 B`), Kissat (`-800 B`/`-864 B`), but regresses LRAT (`+32 B` x64 / `+16 B` A64, `+3` `uncond_br`) |

*Key insight from `--no-loop-align` vs `no-merge-rets`:*
- On AArch64, `0` `clang -O3` functions emit intra-function `.p2align` NOPs, whereas LeanQbe emits `19,344 B` of NOPs—**`12,856 B` (`66.5%`) in fallthrough edges** where the loop preheader falls directly through the `nop` sled on every entry (observed e.g. in `ar_merge_products+0x98`, `find+0x28`, `collatz_check+0x8`). Note `--no-loop-align` changed active `insns` by `-1` in `uf_bench_run` and `+1` in `arisca_check_fi` only because `.p2align 3` before literal-pool `.word` constants either emitted or skipped a `0x00000000` (`udf #0`) word.
- `merge-rets` saves `34.5 KB` (x64) and `53.2 KB` (A64), but creates **`387` (x64) / `438` (A64) `const_ret_trampolines`** (`mov w0, #0/#1; b epilogue` in empty/tiny-epilogue functions like `collatz_check` and `bv_validate_node`). Selectively tail-duplicating only empty or `<= 2`-insn epilogues captures the wins without regressing Bitblast/Cec.

---

## 4. Deep-Dive Audit Across All 8 Suites (x86-64 & AArch64)

### 4.1 Bitblast (`1.067x` x64 / `1.276x` A64 — Top Uncovered Opportunity)
- **Single worst function — `bv_validate_node` (`688 -> 2,144 B`, `+1,456 B`, `3.12x` x64; `868 -> 1,920 B`, `+1,052 B`, `2.21x` A64):**
  - Excluding `bv_validate_node` alone drops Bitblast x64 from **`1.067x` -> `1.017x`** (`27,983 -> 28,460 B`).
  - *Root cause verified in C0 (`bitblast_c0.c`) + disassembly:* `bv_read_u32(prog_ptr, idx)` constructs a little-endian `u32` from 4 bytes (`b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)`). `clang -O3` matches the 4-byte LE gather idiom and emits a single `movl`/`ldr w`. LeanQbe lowers all 4 `ldrb`/`movzbl` loads and 3 shifts/ORs literally (`bv_validate_node+0xc..0xa8` on A64: 35 instructions to load 5 node fields!), driving **`ext_mov` from `7 -> 312` (`+305 movzbl`)** on x64 and inflating `bv_validate_node` (`218 -> 569` insns x64; `217 -> 477` A64).
- **Rotate / Shift / Extract helpers (`bv_blast_rotl` `4.11x` A64 / `1.94x` x64, `bv_blast_rotr` `4.00x` A64, `bv_blast_ashrc` `3.41x` A64, `bv_blast_extract` `3.00x` A64, `bv_blast_reverse` `3.25x` A64):**
  - In `bv_blast_rotl` (`152 -> 624 B` A64), `ZeroPeel`/unrolling emits a **4x-unrolled loop** with **4 duplicated `j < r` branch diamonds** inside the unrolled body (`3580..36a0` on A64, `36c4..37a0` on x64), whereas `clang` emits a clean `csel w13, w11, wzr, lo` branchless index loop on A64 (`40` insns total!) and `2`-way unrolled `cmovb` loop on x64.
  - Inline `bv_slice_ok` checks in `bv_blast_rotl` are NOT merged before lowering on LeanQbe (`34b4..3550` checks `h->oom != 0` twice and reloads `h->lits_ptr`), inflating the header (`38 -> 150` insns on A64).
- **Wins (`Clang > LeanQbe`):** `bv_eval_ops_core` (`0.52x` x64 / `0.75x` A64), `bv_eval_ops_shift_mul` (`0.47x` / `0.64x`), `bv_dimacs_write` (`0.80x` / `0.85x`), `bv_blast_and`/`bv_blast_or` (`0.13x`/`0.12x` — `clang` unrolled/vectorized).

### 4.2 Cec (`1.102x` x64 / `1.286x` A64)
- **Single worst function — `cec_sim_chunk` (`352 -> 1,344 B`, `+992 B`, `3.82x` x64; `304 -> 1,184 B`, `+880 B`, `3.89x` A64):**
  - `cec_sim_chunk` accounts for **`88%` of Cec's total x64 excess (`+992` of `+1,127 B`)**!
  - *Root cause:* In `while (j < n_cut)`, `cec_sim_cut_word(j, chunk)` is an inlined `if (j == 0) ... else if (j == 5) ... else bit`. `clang` peels iterations `0..5` once straight-line (`166a..16ed` x64, `134c..13ac` A64) and keeps only a tight 9-insn loop for `j >= 6`. LeanQbe instead 4x-unrolls the entire 6-arm switch (`19c0..1c00` x64, `1acc..1cc0` A64), emitting **4 copies of all 6 constant-mask branches + 24 `movabsq` 64-bit literals** and `21` copy trampolines (`248 B` x64 / `168 B` A64)!
- **Other A64/x64 Cec hotspots:**
  - `cec_clear_local` (`36 -> 176 B`, `4.89x` A64): `clang` emits a `9`-insn scalar post-increment loop (`ldr w12, [x9], #4; str w11, [x8, x12, lsl #2]`, `36 B`); LeanQbe peels `i=0`, 4x-unrolls `[x3, w4, uxtw #2]` (`add w4, w0, #1/#2/#3`), re-materializes `mov x17, #0xffffffff` in each section, and pads `24 B` of NOPs!
  - `cec_sim_map_cut_cone` (`464 -> 1,008 B`, `+544 B`, `2.17x` A64) + `cec_check_equiv_sim` (`+348 B` A64) + `cec_run_ctx` (`+244 B` A64): driven on A64 by `x16`/`x17` constant/address overhead (`28`/`25`/`14` insns) and `copy`/`const_ret` trampolines (`40 const_ret_trampolines` suite-wide).
- **Wins:** `cec_compute_layout` (`0.59x` x64 / `0.56x` A64), `cec_init_ctx` (`0.64x` / `0.53x`), `cec_check_fi` (`0.29x` / `0.32x`), `cec_check_bytes` (`0.28x` A64).

### 4.3 Arisca (`1.062x` x64 / `0.981x` A64)
- **45 of 46 functions beat `clang -O3` decisively (`0.835x` x64, `0.843x` A64)!** E.g., `ar_build_sp0` (`4,072 -> 1,376 B`, `0.34x` A64), `ar_merge_products` (`0.46x` x64 / `0.51x` A64), `ar_add_q` (`0.41x` A64), `ar_msig` (`0.22x` A64), `ar_sort_combine` (`0.58x` x64).
- **`ar_do_gate` alone causes the entire suite gap (`3,488 -> 10,336 B`, `+6,848 B`, `2.96x` x64; `2,820 -> 6,496 B`, `+3,676 B`, `2.30x` A64):**
  - Disassembly (`55b3..5705` x64, `4c74..4cc0` A64) confirms LeanQbe aggressively **inlines** the `16`-word dense polynomial helpers (`ar_dzero`, `ar_dlit`, `ar_dmul`, `ar_daxpy` -> `16` calls vs `clang`'s `30`) and **fully unrolls all `16`-element `cx->dense` loops inline** (`416 str + 435 ldr` on A64; `158 spills + 152 reloads = 310` stack ops on x64 because 16+ live `u64` limb values overflow all 16 GPRs!). Meanwhile `clang` keeps `ar_dlit`/`ar_dmul`/`ar_daxpy` as short calls and pairs `vec_stp` (`40 vec_stp` + `47` total `stp` vs QBE `0 vec_stp` + `42 gp_stp`).
- **Remaining Arisca issues:** `ar_setup_dynamic` has **`62` copy trampolines** (`297 B` x64 / `496 B` A64) and **`30` duplicate blocks** (`144 B` / `240 B`); `ar_parse_art_header_and_tables` has **`32` copy trampolines** and `110` stack ops on x64; A64 `adc_sbb=0` vs `clang=8` (`ar_cadd` uses 5 insns vs `adds`/`adc`).

### 4.4 Kissat (`1.207x` x64 / `1.365x` A64 — 454 Matched Functions)
- Biggest codebase (`79%` of QBE x64 `.text` bytes, `78%` of QBE A64 `.text` bytes).
- **Wins (`ZeroPeel` shines on array clearing):** `kissat_backtrack_after_conflict` (`0.18x` x64 / `0.30x` A64), `kissat_update_target_and_best_phases` (`0.15x` x64 / `0.26x` A64), `kissat_backtrack` (`0.18x` / `0.29x`), `kissat_compact_variables` (`0.48x` A64), where `clang` emits giant SIMD (`280`/`336`/`140` insns) runtime-alias-checked clearing loops vs LeanQbe's compact `ZeroPeel`.
- **Losses concentrated in high-CF / high-live-range search functions:**
  - `kissat_reorder_impl`: `2,880 -> 8,672 B` (`3.01x`, `sp 99 -> 503` x64), `2,212 -> 6,048 B` (`2.73x`, `sp 25 -> 153`, `copyT=23` A64).
  - `kissat_deduce_first_uip_clause`: `1,744 -> 6,016 B` (`3.45x`, `dup=64 (852 B)` x64), `1,520 -> 4,880 B` (`3.21x`, `dup=67 (672 B)`, `copyT=32` A64).
  - `kissat_walk_pick_literal` (`2.78x` x64 / `2.72x` A64), `kissat_probe` (`1.99x` / `1.84x`), `kissat_congruence_forward_subsume` (`dup=82 (987 B)` x64 / `79 (892 B)` A64).
- **Root-cause totals in Kissat:** `1,031` copy trampolines (`6,744 B`) / `25,147 B` dup blocks / `+3,503` stack ops on x64; `1,208` copy trampolines (`10,196 B`) / `22,480 B` dup blocks / `14,592 B` NOPs (`9,716 B` fallthrough) / `2,862 x16 + 4,762 x17` (`1,206 add_x16`) on A64, and `pair_slot_ratio` drops from `35.6%` (`clang`) to `25.6%` (QBE).

### 4.5 BigNum (`0.547x` x64 / `0.796x` A64)
- LeanQbe crushes `clang` on large arithmetic routines (`lcnf_nat_arith` `5,824 -> 1,504 B` `0.26x` x64 / `0.37x` A64; `lcnf_nat_bits` `0.35x` / `0.58x`; `bn_nat_gcd` `0.47x` x64; `lcnf_int_muldiv` `0.42x` / `0.57x`) where `clang` aggressively unrolls and vectorizes (`229` x64 / `140` A64 SIMD insns).
- **Residual small/medium bloat:**
  - `bn_zero` (`32 -> 160 B`, `5.00x` x64; `20 -> 144 B`, `7.20x` A64): `clang` tail-calls `memset` (`5` insns A64); LeanQbe emits full `ZeroPeel` + `0xbb0: mov x3, x2; b 0xb80` loop-backedge copy trampoline!
  - `lcnf_int_op` (`64 -> 240 B`, `3.75x` x64 / `4.00x` A64): `clang` compresses the 17-case dispatch into 3 `btq` bitmask checks (`15` lines total); LeanQbe emits 17 chained `cmp` + trampoline `call`/`jmp` arms.
  - `bn_bitwise` (`288 -> 576 B`, `2.00x` A64): LeanQbe 4x-unrolls the op-switch loop (emitting 4 copies of `and/orr/eor/csel/csel` + bounds checks) and emits `14` `x16/x17` insns, whereas `clang` specializes 3 clean loops (`AND`, `OR`, `XOR`) without unrolling.
  - A64 `pair_slot_ratio`: `56.5%` (`clang`) vs `34.1%` (QBE), plus `141` `jump_trampolines` (`129` chains) across the full `81`-function BigNum module.

### 4.6 LRAT (`0.933x` x64 / `0.851x` A64)
- Strong overall win on hot checkers: `lb_rup_check` (`0.73x` x64 / `0.73x` A64), `lb_rat_check` (`0.83x` / `0.80x`), `lb_parse_dimacs_body` (`0.71x` A64 — `clang` emitted `60` `x16/x17` insns there vs QBE's `12`), `lb_read_add_lits` (`0.68x` / `0.73x`), and QBE even exceeds `clang`'s A64 `pair_slot_ratio` (`43.2%` vs `37.1%`).
- **Remaining LRAT gaps:**
  - `lrat_check_bytes` (`370 -> 560 B`, `+190 B`, `1.51x` x64; `352 -> 484 B`, `+132 B`, `1.38x` A64): `ZeroPeel` inlines two separate zeroing loops (`byte[n_vars]` and `u64[cap]`) where `clang` calls `memset` twice (`14d4`, `14e4`).
  - A64 `add x16` (`21` vs `clang` `3` — e.g. `lsl x16, x6, #2; add x8, x16, #0xb` and `add x16, x19, x3; add x5, x16, #0x50` inside `lrat_check_bytes`) and `364 B` alignment NOPs (`292 B` fallthrough = `6.4%` of total LRAT `.text`!).

### 4.7 UnionFind (`0.517x` x64 / `0.579x` A64)
- `uf_bench_run` (`1,440 -> 675 B`, `0.47x` x64; `1,208 -> 568 B`, `0.47x` A64): `clang` aggressively unrolls and SIMD-vectorizes the benchmark driver loop (`34` SSE / `25` NEON insns).
- `find` (`48 -> 64 B`, `1.33x` x64; `48 -> 96 B`, `2.00x` A64): `clang` uses `12` insns (`48 B`, `0` NOPs on A64); LeanQbe emits `19` active insns + `20 B` NOPs (`0x28..0x2c`, `0x54..0x5c`) due to un-inverted loop bottom (`b.eq 0x50; b 0x30` instead of `b.ne 0x30`), an extra entry `mov x3, x0`, and a separate `mov x0, x1` return block.

### 4.8 Collatz (`1.396x` x64 / `1.353x` A64)
- Pure layout/alignment amplification on tiny functions (`192 -> 268 B` x64; `204 -> 276 B` A64):
  - `collatz_check` (`80 -> 112 B` on both ISAs): **`--no-loop-align` alone removes `61 B` (`-22.8%`) on x64 (`268 -> 207 B`) and `36 B` (`-13.0%`) on A64 (`276 -> 240 B`)**, because `collatz_check`+`collatz_sweep` have `57 B` (x64) / `40 B` (A64) of padding NOPs.
  - `merge-rets` forces `4` `const_ret_trampolines` (`mov eax/x0, #0/#1; jmp/b ret`), adding `+8` branches where `clang` simply executes early `ret` directly, plus non-coalesced loop-entry `uncond_br` (`10` vs `clang` `3`).

---

## 5. RACE-6 Micro-Analysis: ARM64 `ar_merge_products` (with `ar_do_gate` & `ar_compact`)

Before writing `CopyWiden` proofs for AArch64, RACE-6 benchmarks three copy-loop codegen strategies for `ar_merge_products` (`ArCtx.tm/ts/tl/th` = four parallel streams per element: `1x u32 + 3x u64` = `28 B/element`) on Neoverse-V2.

### 5.1 Static Profile (`aarch64-clang -O3` vs `leanqbe-arm64`, plus `x86_64` contrast)

| Function (Arch) | Compiler | `.text` B | Code B | Insns | NOP B | Spills / Reloads | Callee-SP Ops | `stp` / `ldp` (vec `stp`/`ldp`) | `str` / `ldr` | Indexed Mem | `x16` (`add x16`) / `x17` | `simd_vec` | Calls / Branches (`uncond`/`cond`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`ar_merge_products` (A64)** | `clang -O3` | 1,748 | 1,748 | 437 | 0 | 15 / 25 | 20 | 11 / 13 (1 / 3) | 37 / 88 | 48 | 7 (3) / 7 | **10** | 1 / `12` / `57` |
| **`ar_merge_products` (A64)** | `leanqbe-arm64` | **896** | **860** | **215** | 36 | **18 / 38** | 12 | 8 / 16 (0 / 0) | 26 / 64 | 31 | 2 (1) / 0 | **0** | 3 / `10` / `16` |
| `ar_merge_products` (x64) | `clang -O3` | 2,672 | 2,578 | 567 | 94 | 61 / 150 | - | - | - | - | - | 6 | 1 / `14` / `62` |
| `ar_merge_products` (x64) | `leanqbe` | 1,216 | 1,203 | 263 | 13 | 44 / 70 | - | - | - | - | - | 0 | 3 / `9` / `16` |
| **`ar_compact` (A64)** | `clang -O3` | 252 | 252 | 63 | 0 | 0 / 0 | 0 | 1 / 1 (1 / 1) | 6 / 11 | 6 | 4 (2) / 5 | **2** | 0 / `3` / `7` |
| **`ar_compact` (A64)** | `leanqbe-arm64` | 272 | 232 | 58 | **40** | 0 / 0 | 0 | 0 / 0 (0 / 0) | 8 / 15 | **12** | **8 (5)** / 0 | **0** | 0 / `2` / `6` |
| **`ar_do_gate` (A64)** | `clang -O3` | 2,820 | 2,820 | 705 | 0 | 7 / 7 | 12 | 47 / 16 (40 / 4) | 40 / 114 | 43 | 43 (5) / 46 | **47** | 30 / `23` / `100` |
| **`ar_do_gate` (A64)** | `leanqbe-arm64` | 6,496 | 6,412 | 1,603 | 84 | **52 / 57** | 12 | 42 / 7 (0 / 0) | **416 / 435** | 11 | 50 (14) / 72 | **0** | 16 / `34` / `86` |

### 5.2 Pinpointed Microarchitectural Gaps in LeanQbe `ar_merge_products` (AArch64)

1. **Unvectorized, unpaired inner copy loop `while (i < e)` (`0x1d30..0x1d5c`, 12 insns / 1 element):**
   ```asm
   1d24..1d2c: nop x3                          ; 12 B fallthrough .p2align 4 NOPs on EVERY entry!
   1d30: ldr w6, [x19, w5, uxtw #2]            ; dm[o] = sm[i]
   1d34: str w6, [x20, w2, uxtw #2]
   1d38..1d4c: 3x { ldr x6, [src, w5, uxtw #3]; str x6, [dst, w2, uxtw #3] } ; ds/dl/dh copies serialized thru x6!
   1d50..1d5c: add w2, #1; add w5, #1; cmp w3, w5; b.hi 0x1d30
   ```
   Every single store reuses `x6` (`RAW`/`WAW` dependency chain across 4 sequential pairs if in-order/narrow rename), uses `[base, w_idx, uxtw #2/#3]` indexed addressing so `IselPair` **cannot** fuse `ldp`/`stp`, and executes **12 instructions per element**.
2. **Why `CopyWiden` + `IselPair` fails on AArch64 even when it *does* unroll (`ar_compact`):**
   Look at `ar_compact` (`0x1620..0x1658`): LeanQbe's 4x scalar unrolling emits `add w4, w1, #1; ldr w6, [x2, w4, uxtw #2]` (`+ #2`, `+ #3`) rather than advancing base pointers `[x2, #0/#4/#8/#12]`. Because `IselPair` requires constant-offset `[base, #imm]` forms, **`0` `ldp`/`stp` instructions are emitted in `ar_compact`** (vs `clang`'s 8-element `ldp q0, q1, [x3, #-0x10]; stp q0, q1, [x2, #-0x10]` at `0.75` loop insns/elem).
3. **Why `clang` pays `576 B` upfront (`0x1ee0..0x2120`):**
   `clang` emits a 144-instruction (`576 B`) pairwise pointer-overlap test checking `(dm, ds, dl, dh) x (sm, ss, sl, sh)` before entering its 4x NEON copy loop (`0x2144..0x2188`, `13` insns per `4` elements = **`3.25 insns/elem`** using `ldp q2, q1, [x12], #32; ldr q0, [x26], #16; stp q2, q0`). Only for large runs `e - cur >= 32` does `clang` take the NEON path; for `< 32` elements it drops to an `11 insn/elem` scalar post-increment loop (`0x1eb0..0x1ed8`).
4. **Outer-loop spill cascade + missing `adds`/`adc`:**
   - Around `bl ar_gallop` (`0x1cbc`) and `bl ar_mcmp` (`0x1da8`), LeanQbe spills/reloads **`56` stack accesses** (`18` spills + `38` reloads — `40%` more than `clang`'s `40`), repeatedly spilling/reloading caller-saved values (`sp+0x00..0x48`) rather than keeping `ar_gallop`/`ar_mcmp` inlined or live in callee-saved regs (recall LeanQbe already keeps `x19..x28` pinned for all 8 stream pointers + `nb`/`k`!).
   - In the inlined `ar_cadd` block (`0x1e28..0x1e38`), LeanQbe lowers 128-bit addition as `add + cmp + cset hi + add + add` (**5 insns**), whereas `clang` (`0x1e08..0x1e10`) uses **`adds + adc` (2 insns, `-3` insns)**.

### 5.3 Quantified Comparison of RACE-6 Variants A, B, and C (Inner Copy Loop + Guards)

| Variant | Per-Element Copy Mechanism (Main Body) | Copy Loop Insns / 4 Elems | Insns / Elem (vs `12.0` Base) | Est. Function Delta vs Base (`896 B`) | Alias-Check Requirement & Microarch Tradeoff |
|---|---|---:|---:|---:|---|
| **Baseline (`leanqbe-arm64`)** | 1x `[base, w_idx, uxtw #2/#3]` scalar | 48 insns | `12.00` | `0 B` (`215` insns) | Zero alias check, but `12 B` entry NOPs + `x6` bottleneck + no `ldp`/`stp` |
| **RACE-6 Variant A:** 128-bit NEON (`ldp`/`stp q0,q1`) | Stream-ordered `ldp q`/`stp q` (16B `sm` + 32B `ss/sl/sh`), `count >= 4` | ~15 insns (`ldp q`/`ldr q`/`stp q` + IVs) | **`3.75`** (`3.2x` fewer) | **`+180 to +280 B`** (+tail + alias check or region disjoint proof) | Matches `clang`'s `3.25 insns/elem` throughput (`+576 B` if runtime C alias checks are needed, or ~`+96 B` if disjointness holds on `tm[sidx]` vs `tm[didx]` via `sidx != didx`!). Highest speedup when `e - cur >= 8`. |
| **RACE-6 Variant B (E2):** Scalar 2x stream-ordered (`ldp`/`stp x`) | Convert 4 ptrs to bumped bases, copy `2` elems/iter: `ldr x` on `u32[2]`, then `ldp x`/`stp x` on each `u64` stream (`ss,sl,sh`) | `28` insns (`14` per 2 elems) | **`7.00`** (`1.71x` fewer; `4` pairs vs `8` scalar) | **`+88 to +132 B`** (2x body + scalar odd tail) | Zero NEON regs needed; halves `u64` memory insns with only a minimal `sidx != didx` (`didx = sidx ^ 1`) aliasing guard, while unaligned `u32` `ldr x` handles 4-byte-aligned `tm` cleanly on ARM64. At **4x** stream-ordered `ldp x`/`stp x`: `~22 insns / 4 elems = 5.50 insns/elem`. |
| **RACE-6 Variant C (E5):** Scalar 2x element-interleaved | Unroll 2x keeping scalar `ldr`/`str` `[base, w5]`/`+ #4/#8` with distinct temp regs (`x6`, `x7`) | `44–46` insns (`22–23` per 2 elems) | **`11.0–11.5`** | **`+84 to +120 B`** | Breaks `x6` serial reuse and halves branch overhead, **but still emits separate `ldr`/`str` instead of `ldp`/`stp`** unless `[base, #imm]` pointer bumping is added! Clearly dominated by **B** on instruction count and **A** on large trips. |

*Prediction for `BLD-3` Neoverse-V2 race:* If `ar_merge_products` sees typical bulk runs `>= 8` elements, **Variant A** (`128-bit` `ldp`/`stp q` guarded by `sidx != didx` or compact disjointness) delivers the maximum `3.2x–3.7x` loop speedup (`3.25–3.75 insns/elem`) and tests whether `ld1`/`st1`/`stp q` has zero VFPU-cross-domain penalty; for short runs `< 8`, **Variant B** (4-stream `ldp`/`stp x` + pointer bump + 0 fallthrough NOPs) wins on low setup overhead and serves double duty fixing `ar_compact` (`CopyWiden` + `IselPair`) globally across all suites!

---

## 6. Ranked Top-5 Remaining Wave-2 x86-64 & AArch64 Compiler Opportunities

Ranked by verified static bloat evidence across all **656 matched functions** on `6f898710a`:

| Rank | Opportunity (Files / Passes) | Target ISA | Quantified Static Footprint Across 8 Suites | Representative Function Impact |
|---:|---|---|---|---|
| **1** | **Suppress Fallthrough `.p2align` NOPs (`BlockLayout` / `PrintATTAlign` / `PrintAlign`)** | **Both (`AArch64` #1)** | **`19,344 B` (`4,836` NOP insns) on AArch64**, of which **`12,856 B` (`66.5%`) are executed on fallthrough edges** (`-15,512 B` `.text` GM **`1.019x -> 0.958x`** with `--no-loop-align`). On x86-64: `4,714 B` fallthrough NOPs (`-10,975 B` total loop align: `.text` GM **`0.929x -> 0.877x`**). | Eliminates all `36 B` NOPs in `ar_merge_products`, `40 B` in `ar_compact`, `12,032 B` in Kissat A64 (`164 B` fallthrough in `kissat_reorder_impl`, `236 B` in `kissat_congruence_forward_subsume`), `-22.8%` Collatz x64. |
| **2** | **Edge-Split Copy-Trampoline Coalescing, `const_ret` Folding & Common-Block Merging (`BlockLayout` + `Rega` + `TailDup`)** | **Both** | **`1,392` copy trampolines (`9,014 B`) + `387 const_ret_trampolines` + `2,908` duplicate blocks (`29,806 B`) + `+4,042` `uncond_br` on x86-64**; **`1,573` copy trampolines (`13,260 B`) + `438 const_ret_trampolines` + `2,649` dup blocks (`28,728 B`) + `+4,010` `uncond_br` on AArch64**. | Attacks `kissat_deduce_first_uip_clause` (`3.45x`/`3.21x`: `24/32` copyTramps + `64/67` dup blocks), `kissat_reorder_impl`, `ar_setup_dynamic` (`62` copyTramps), `bn_zero` (`mov x3, x2; b`), and all `collatz` const-return tails without losing `merge-rets`'s `-53 KB` epilogue savings. |
| **3** | **Cost-Guided Unroll / Inline + Array Scalarization (`ZeroPeel` / `Inline` / `Arisca` & `Cec`) + LE Byte-Gather Coalescing (`Load32LE` for Bitblast)** | **Both** | **Just two bugs add `>11 KB` on x64 & `>7 KB` on A64:** (a) unrolling switch/dense loops without SIMD (`ar_do_gate` `+6,848 B` x64 / `+3,676 B` A64; `cec_sim_chunk` `+992 B` / `+880 B`; `bv_blast_rotl/rotr/ashrc` `+940 B` / `+1,336 B`), and (b) byte-load shifts in `bv_read_u32` (**`312` vs `7` `ext_mov` in Bitblast x64**; `bv_validate_node` `+1,456 B` x64 / `+1,052 B` A64). | Fixing `bv_read_u32` pattern alone shrinks Bitblast x64 **`1.067x -> ~1.017x`**; curbing switch-heavy unrolling + outlining/vectorizing `cx->dense` shrinks Cec **`~1.10x -> ~1.02x`** and brings Arisca toward its non-`do_gate` pace (**`0.835x` x64 / `0.843x` A64**)! |
| **4** | **AArch64 Base-Pointer IV Bumping + `IselPair` + Scratch `x16`/`x17` Elimination (`Arm64/IselCore`, `IselPair`, `Spill`)** | **AArch64** | **`1,810` `add x16` (`3,906` total `x16` insns vs `clang` `550`/`3,019`)**, **`6,065` `x17` insns (`vs 2,478`)**, and **`25.4%` vs `37.8%` `stp`/`ldp` pair slot ratio** (`2,261/2,126` vs `clang` `2,369/3,085`, while single `str`/`ldr` jump **`+3,160 / +3,542`**). Also `imm_mov` **`8,739` vs `4,433`** (`mov w17` re-materialized inside unrolled loops) and `adc_sbb=0` vs `13`. | Unlocks `ldp`/`stp` in `CopyWiden` loops (`ar_compact`, `ar_merge_products` RACE-6 B, `bn_bitwise`), removes `341 add_x16 + 700 x17` in Bitblast (`+472 B` rotl/rotr overhead), `1,206 add_x16 + 4,762 x17` in Kissat, and cuts `ar_cadd` (`5 -> 2` insns). |
| **5** | **Call-Boundary Live-Range Splitting & Caller-Save Allocation (`Rega` / `Spill`)** | **Both (`Kissat` / `Arisca`)** | **Matched `spills + reloads`: `13,242` vs `9,255` (`+3,987`, `+43%`) on x86-64**, and **`7,085` vs `5,441` (`+1,644`, `+30%`) on AArch64**, concentrated overwhelmingly in Kissat (`7,712 -> 11,215` x64; `4,189 -> 5,511` A64) and Arisca (`740 -> 999` x64; `259 -> 434` A64). | Directly attacks `kissat_reorder_impl` (`spills+reloads` `99 -> 503` x64 / `25 -> 153` A64), `kissat_deduce_first_uip_clause` (`31 -> 182` x64 / `20 -> 63` A64), `kissat_walk_pick_literal` (`86 -> 228`), `ar_merge_products` (`40 -> 56` A64), and `ar_do_gate` (`70 -> 310` x64). |
