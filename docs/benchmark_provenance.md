# Benchmark Provenance & Micro-Telemetry

Raw commit pins, methodology notes, and per-pair timings moved from
[LeanQbe-README.md](../LeanQbe-README.md) so the main README stays concise and durable.

---

## Dual-Arch DevRez #6 Post-Wave-8 Benchmark (`05e693bb3`, `2026-12-09`)

- **Base Commit & Date:** `05e693bb3` + full dual-arch certificate refresh (`2026-12-09`; `segs=41`,
  `fns=418`, `heavy=171`, `cross_shards=78`, `fidelity_obj=20`, `detreloc=OK`); full tables and
  per-bucket breakdowns in [reports/devrez6_dual_arch.md](reports/devrez6_dual_arch.md)
- **Architectures Tested:**
  - **AMD EPYC Zen 5** (`x86_64`, `AMD EPYC 9B45`, `128` cores/socket, `clang 23.1.3 -O3`)
  - **Arm Neoverse-V2** (`aarch64`, `Neoverse-V2`, `80` cores/socket, `aarch64-clang -O3`, `0`
    Arm64 `FallNOP` bytes across all `9` suites)
- **Certified `.text` Containment & Verification (`FEmitData` + `AsmV2`, `418` fns, `relocs = []`):**
  - `x86-64` `loopAlign=true` (`fid_x64_obj_sound_aligned`): `305,169 B` (`-4.7%` vs. `644fdcc59`),
    `sha256=81ef8211d0185aacc00f24ddbeafab966de0917faaac1c83c3f2efe70a39189b`
  - `x86-64` `loopAlign=false` (`fid_x64_obj_sound`): `293,903 B` (`-4.7%` vs. `644fdcc59`),
    `sha256=57f1a33d96254e54908ea1ef79e66511aba5f8a5e23378fef6c1817c37306231`
  - `AArch64` `loopAlign=true` (`fid_arm64_obj_sound_aligned`): `267,044 B` (`-8.1%` vs. `644fdcc59`),
    `sha256=f45e4fff38902536c32a30bd9a2f763e6852682710621403bc6bdff4b3422930`
  - `AArch64` `loopAlign=false` (`fid_arm64_obj_sound`): `264,356 B` (`-4.8%` vs. `644fdcc59`),
    `sha256=b5949e3216b0703734f486acc9549d5319ebfe2d6b2a1dc427c82732878f2590`
- **Correctness & Parity:** `0` cross-solver or cross-ISA disagreements across all `1,120` Suite A
  Reconciled CNFs (`512 MiB` adaptive workspace) and `107` landing CNFs (`3×` reps), `100%` 48-key
  telemetry parity (`102/102` on both ISAs), `31/31` (`620/620` runs per ISA) 8-suite + 9th
  `SundanceCheck` C0 parity, and `162/320` identical Sundance `dev` solves (`56/56` verified UNSAT
  CPCP certificates, `0` contradictions).
- **Live Survival SVG:** Generated
  [kissat_dual_arch_survival.svg](../img/kissat_dual_arch_survival.svg) (`30,106 B < 40 KB`,
  `8` curves, `319–321` vertices/curve) via
  [plot_dual_arch_survival.py](../bench/kissat/plot_dual_arch_survival.py).

| Suite (`8+1-Suite C0`, `5×` ABBA) | Workloads | x86-64 Ratio (Med) | x86-64 `.text` Ratio | AArch64 Ratio (Med) | AArch64 `.text` Ratio |
|---|---:|---:|---:|---:|---:|
| **Collatz** | 1 | `0.894×` | `0.958×` | `1.033×` | `1.098×` |
| **LRAT** | 1 | `1.047×` | `1.055×` | `1.018×` | `0.897×` |
| **UnionFind** | 2 | `1.019×` | `0.495×` | `0.912×` | `0.594×` |
| **BigNum** | 4 | `0.705×` | `0.564×` | `0.821×` | `0.706×` |
| **Arisca** | 1 | `1.015×` | `0.977×` | `1.044×` | `0.914×` |
| **Bitblast** | 1 | `0.999×` | `0.760×` | `1.042×` | `0.902×` |
| **Cec** | 1 | `1.004×` | `0.854×` | `1.055×` | `0.979×` |
| **Kissat** | 18 | `1.006×` | `1.026×` | `1.046×` | `1.116×` |
| **8-Suite Geomean** | **29** | **`0.955×`** | **`0.809×`** | **`0.993×`** | **`0.884×`** |
| **SundanceCheck** *(9th)* | 2 | `0.870×` | `0.924×` | `0.886×` | `0.974×` |
| **9-Suite Geomean** | **31** | **`0.945×`** | **`0.821×`** | **`0.981×`** | **`0.893×`** |

- **Sundance `dev` 4-Stage Self-Certifying Proof Overhead (`320` SMT2 + `4` CPC1, `56` certified UNSAT):**
  - **AMD EPYC Zen 5:** `sun_chk_qbe` median check time `0.021 ms` (`32.69 MB/s`, `9.8%` median
    share, `1.369×` geomean `total_certified / solve_only`, total `14.582 ms` vs. `9.508 ms`
    solve-only).
  - **Arm Neoverse-V2:** `sun_chk_qbe` median check time `0.018 ms` (`31.52 MB/s`, `8.5%` median
    share, `1.394×` geomean `total_certified / solve_only`, total `16.315 ms` vs. `10.582 ms`
    solve-only).

---

## Dual-Arch DevRez #5 Post-Wave-7 Benchmark (`644fdcc59`, `2026-12-08`)

- **Base Commit & Date:** `644fdcc59` + refreshed dual-arch certs (`2026-12-08`, post-Wave-6 &
  Wave-7 native codegen merges)
- **Architectures Tested:**
  - **AMD EPYC Zen 5** (`x86_64`, `AMD EPYC 9B45`, `128` cores/socket, `clang 23.1.3 -O3`)
  - **Arm Neoverse-V2** (`aarch64`, `Neoverse-V2`, `80` cores/socket, `aarch64-clang -O3`)
- **Certified `.text` Containment & Verification (`FEmitData` + `AsmV2`, `418` fns, `relocs = []`):**
  - `x86-64` `loopAlign=true` (`fid_x64_obj_sound_aligned`): `320,065 B`,
    `sha256=fb5332c52a904aaf988a6b101d121442f469650f9858a3612fe2272647de26b7`
  - `x86-64` `loopAlign=false` (`fid_x64_obj_sound`): `308,540 B`,
    `sha256=9d869b20284b3307c0ac12f35cabde156174bf95bbc28d0e6ab0ef40cfc3cbd8`
  - `AArch64` `loopAlign=true` (`fid_arm64_obj_sound_aligned`): `290,628 B`,
    `sha256=ef1313eea39f0c34e006f01d0371544d8a7922a8e7475ee8bc53b779a33ed55f`
  - `AArch64` `loopAlign=false` (`fid_arm64_obj_sound`): `277,592 B`,
    `sha256=dcc9baeab49585f3cb4d6b1fb6c98b4b8b6b96705e5b2783ddc0e5d23c3d004e`
- **Correctness & Parity:** `0` cross-solver or cross-ISA disagreements across all `1,120` Suite A
  Reconciled CNFs and `107` landing CNFs, `100%` 36-key telemetry parity (`102/102` on both ISAs),
  and `29/29` (`580/580` runs) 8-suite C0 parity on both ISAs.
- **Historical Survival Dataset & SVG (superseded by `05e693bb3` above):** Exported compact
  `.csv.xz` (`31,132 B`, `1,120` rows, `sha256=4d5ea8eae073`) and generated a `30,130 B` SVG
  (`8` curves, `318–321` vertices/curve) via
  [plot_dual_arch_survival.py](../bench/kissat/plot_dual_arch_survival.py) (superseded by the
  live `30,106 B` `05e693bb3` SVG in
  [kissat_dual_arch_survival.svg](../img/kissat_dual_arch_survival.svg)).

| Suite (`8-Suite C0`, `5×` ABBA) | Workloads | x86-64 Ratio (Med) | x86-64 `.text` Ratio | AArch64 Ratio (Med) | AArch64 `.text` Ratio |
|---|---:|---:|---:|---:|---:|
| **Collatz** | 1 | `0.917×` | `0.958×` | `1.032×` | `1.098×` |
| **LRAT** | 1 | `1.022×` | `1.061×` | `1.003×` | `0.909×` |
| **UnionFind** | 2 | `1.021×` | `0.495×` | `0.917×` | `0.606×` |
| **BigNum** | 4 | `0.732×` | `0.618×` | `0.839×` | `0.795×` |
| **Arisca** | 1 | `1.024×` | `0.993×` | `1.142×` | `0.944×` |
| **Bitblast** | 1 | `1.010×` | `0.849×` | `1.045×` | `1.018×` |
| **Cec** | 1 | `0.990×` | `0.867×` | `1.061×` | `0.994×` |
| **Kissat** | 18 | `1.006×` | `1.081×` | `1.037×` | `1.179×` |
| **8-Suite Geomean** | **29** | **`0.960×`** | **`0.839×`** | **`1.006×`** | **`0.926×`** |

---

## Kissat 4.0.4 B7 Dual-Arch DevRez Benchmark (`obj-certified` vs. `.s` & `C1`, `N = 1,207 @ 30.0 s`)

- **Base Commit & Date:** `4f358198b0e6794fc3174a94d147a17e4bd3d731` (`2026-12-04`)
- **Architectures Tested:**
  - **AMD EPYC Zen 5** (`x86_64`, `AMD EPYC 9B45`, `jobs=64`)
  - **Arm Neoverse-V2** (`aarch64`, `Neoverse-V2`, `jobs=48`)
- **Suite & Methodology:** Suite A (`N = 1,207 @ 30.0 s`: Stage 1 `140 × 3` medians + Stage 3
  `1,067 × 1`) plus Gate-0 Stage-1 PMU profiling (`133` common CNFs, `3×`). Pairwise geomeans
  (`W-GM`, `I-GM`, `cfl_GM`) use the common solved intersection with a `20.0 ms` floor.
- **Correctness, Instruction & `.text` Containment Verification:**
  - `0` cross-solver or cross-ISA disagreements, `0` model/soundness errors, `0` unflagged OOMs,
    `0` unexpected `status=0` exits.
  - `100%` 36-key algorithmic parity (`0` diffs) across `C0-direct`, `LeanQbe.T .s`, and
    `LeanQbe.T obj-certified` (`1,149/1,149` on AMD EPYC Zen 5, `1,146/1,146` on Arm Neoverse-V2,
    plus `39/39` on the 40-canary suite).
  - `objdump -d` confirms `0` non-NOP instruction differences between `.s` and `obj-certified` on
    both ISAs (`92,541` non-NOP instructions on x86-64; `82,976` on AArch64), and both ELF64 static
    binaries embed the exact certified `.text` array verbatim matching `fid_{x64,arm64}_emit_eq`
    and conditional `fid_{x64,arm64}_obj_sound` (`loopAlign = false`, `relocs = []`).

| Target Hardware | Solver | Solved / N (%) | PAR-2 (s) | vs. `C1` `W-GM` | `obj / asm` `W-GM` | Solver `.text` |
|---|---|---:|---:|---:|---:|---:|
| **AMD EPYC Zen 5** (`x86_64`) | `C1` (upstream 4.0.4 `clang -O3`) | `1,161 / 1,207` (`96.19%`) | `3.899` | `1.0000×` | `—` | `1,006,845 B` *(bin)* |
| **AMD EPYC Zen 5** (`x86_64`) | `C0-direct` (`clang -O3`) | `1,149 / 1,207` (`95.19%`) | `4.561` | `1.0279×` | `—` | `327,272 B` |
| **AMD EPYC Zen 5** (`x86_64`) | `LeanQbe.T .s` (`--emit asm`, `loopAlign=true`) | `1,149 / 1,207` (`95.19%`) | `4.608` | `1.0706×` | `1.0000×` | `377,745 B` |
| **AMD EPYC Zen 5** (`x86_64`) | `LeanQbe.T obj-certified` (`--emit obj-certified`, `loopAlign=false`) | `1,149 / 1,207` (`95.19%`) | `4.638` | `1.0805×` | `1.0092×` (`+0.92%`) | `370,368 B` |
| **Arm Neoverse-V2** (`aarch64`) | `C1` (upstream 4.0.4 `clang -O3`) | `1,154 / 1,207` (`95.61%`) | `4.466` | `1.0000×` | `—` | `769,128 B` *(bin)* |
| **Arm Neoverse-V2** (`aarch64`) | `C0-direct` (`clang -O3`) | `1,148 / 1,207` (`95.11%`) | `4.802` | `0.9364×` | `—` | `325,984 B` |
| **Arm Neoverse-V2** (`aarch64`) | `LeanQbe.T .s` (`--emit asm`, `loopAlign=true`) | `1,147 / 1,207` (`95.03%`) | `4.956` | `1.0223×` | `1.0000×` | `342,808 B` |
| **Arm Neoverse-V2** (`aarch64`) | `LeanQbe.T obj-certified` (`--emit obj-certified`, `loopAlign=false`) | `1,146 / 1,207` (`94.95%`) | `4.975` | `1.0190×` | `0.9980×` (`-0.20%`) | `332,096 B` |

- **B7 Gate Verdict (`<= 1.00%` `W-GM` loss vs. `.s`):** **PASS** on both architectures (`+0.92%`
  on AMD EPYC Zen 5; `-0.20%` faster on Arm Neoverse-V2, with `-7,377 B` x86-64 and `-10,712 B`
  AArch64 `.text` reduction).

---

## Kissat 4.0.4 Dual-Architecture Benchmark (`76,239`-CNF Archive, `@ 15 s`)

Verbatim run provenance from the `e618f7d0` archive:

To compare `LeanQbe.T`'s verified optimizing backend against Clang 21 (`-O3`), we benchmarked four
statically linked Kissat 4.0.4 pipelines on `76,239` CNFs (`15 s` timeout, commit `e618f7d0`, zero
within- or cross-ISA disagreements, zero search-conflict differences across the three C0-derived
builds). Standalone CLI benchmark binaries were built with `--allow-uncertified` via `.s` emission
and do not yet carry a standalone emission-equality proof tying them to `fullCert`.

Note on `e618f7d0` figures: Zen 5 Extracted C0 vs. Upstream C is `0.9968× W-GM` in the archived
`survival.csv.xz` (`0.9967× W-GM` in the run summary); the SVG legend prints `62973/76239` for Arm
Extracted C0 (matching `survival.csv.xz`) vs. `62,974` above.

- Harnesses & figure:
  - [run_4way_stage1.py](../bench/kissat/run_4way_stage1.py)
  - [plot_dual_arch_survival.py](../bench/kissat/plot_dual_arch_survival.py)
  - [kissat_dual_arch_survival_76239.svg](../img/kissat_dual_arch_survival_76239.svg)

---

## Experimental `bv_decide_qbe` Tactic

Verbatim measurement provenance from
[BvDecideQbePlugin.lean](../bv_decide_qbe/BvDecideQbePlugin.lean):

- Passes **`59/59`** applicable upstream Lean 4 `bv_decide` tests
  ([run_upstream_suite.py](../bv_decide_qbe/scripts/run_upstream_suite.py); measured at `ae853589`
  with default `arisca := false`) in both `upstream` (`0.881× W-GM / 0.914× W-AM`) and `enhanced`
  (`0.894× W-GM / 0.882× W-AM`, lower is faster) presets vs. upstream `bv_decide`, using pure-Lean
  ELF64 `.o` + `.a` emission (no host `cc`/`as`/`ar`) and optionally dispatching algebraic miters
  (`bv_decide_qbe.arisca`, landed in `20d6703f`) to bundled **`libarisca_qbe.so`** (`baCert` host +
  `T/Wasm`-lowered `arisca_wasm_solve_aig` guest, reusable zero-copy `WasmArena` FFI in
  [AriscaFFI.lean](../bv_decide_qbe/BvDecideQbe/AriscaFFI.lean), audited live via
  [so_layout_audit.sh](../bv_decide_qbe/scripts/so_layout_audit.sh) `--arisca` and
  [AriscaTest.lean](../bv_decide_qbe/BvDecideQbeTest/AriscaTest.lean)).

---

## Combinational Equivalence Checking (`CEC v2`) & Yosys Fuzzing

Verbatim parametric adder scaling and Yosys/ABC fuzzing telemetry:

- *Parametric adder scaling (`bv_decide_qbe.cec`, `8..4096` bits):* Across `13` verified
  `BitVec w` hardware adder families (`<= std3`), the compiled CEC checker (`libcec_qbe.so`)
  solved `9/9` adder pairs cleanly through `w = 512` (`0 ms–11.90 s`), `6/9` at `w = 1024`,
  and `3` pairs (`RCA==BK` `8.95 s`, `CLA==CSel` `9.74 s`, `BKSkip==CLA` `10.34 s`) up to
  `w = 4096` (`8,192` PIs, up to `89,022` AIG gates), and caught `15/15` mutated carry and
  rare-Trojan bugs up to `w = 2048` (`0 ms–3.88 s`, `0–2 ms` checker verification; used as a
  non-minting pre-filter that delegates `UNSAT` theorem certification to `Kissat`/`ARiSCA`).
- *Yosys / ABC logic-optimizer fuzzing:* Differential CEC fuzzing caught `2` real soundness
  bugs in Yosys `0.65` (`opt_muxtree` and `wreduce; arith_tree`), both confirmed fixed upstream
  on Yosys `0.71+` (`3ee14134a`), followed by `5,956` Wave-2 evaluations (`120/120` bug
  calibration, `230` local smoke, `46` hybrid ARiSCA runs, and `5,500` de-aliased circuits on
  compute nodes yielding `4,836` `EQUIV` checks) with `0` upstream soundness bugs,
  `0/1,603` `yosys-abc cec` disagreements, and `0/712` LeanQbe C vs. x86-64 QBE mismatches.
