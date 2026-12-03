# Benchmark Provenance & Micro-Telemetry

Raw commit pins, methodology notes, and per-pair timings moved from
[LeanQbe-README.md](../LeanQbe-README.md) so the main README stays concise and durable.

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
