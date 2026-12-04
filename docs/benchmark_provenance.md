# Benchmark Provenance & Micro-Telemetry

Raw commit pins, methodology notes, and per-pair timings moved from
[LeanQbe-README.md](../LeanQbe-README.md) so the main README stays concise and durable.

---

## Kissat 4.0.4 B7 Dual-Arch DevRez Benchmark (`obj-certified` vs. `.s` & `C1`, `N = 1,207 @ 30.0 s`)

- **Base Commit & Date:** `4f358198b0e6794fc3174a94d147a17e4bd3d731` (`2026-12-04`)
- **Architectures Tested:**
  - **AMD EPYC Zen 5** (`x86_64`, `AMD EPYC 9B45`, `tjbm30.prod.google.com`, `jobs=64`)
  - **Arm Neoverse-V2** (`aarch64`, `Neoverse-V2`, `yscxt5-n1.prod.google.com`, `jobs=48`)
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
