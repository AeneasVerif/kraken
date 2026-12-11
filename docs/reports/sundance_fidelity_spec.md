# Sundance 3-Tier Cross-Lane Fidelity, Lockstep & Proof-Overhead Specification (`SUN-ROAD-8`)

- **Solver & Checker Modules:** [Driver.lean](../../LeanQbe/T/Examples/Sundance/Src/Driver.lean) (`sundanceSolverMod`) and [SubAcCrpLia.lean](../../LeanQbe/T/Examples/Cpc/CheckCore/Src/SubAcCrpLia.lean) (`checkCoreExtMod`, `<= std3`)
- **Lockstep Diff Harness:** [sundance_lockstep_diff.py](../../scripts/perf/sundance_lockstep_diff.py) + [test_sundance_lockstep_diff.py](../../scripts/perf/test_sundance_lockstep_diff.py)
- **Multi-Lane Benchmark & Proof-Overhead Pipeline:** [run_multilane_bench.py](../../bench/sundance/run_multilane_bench.py), [analyze_sundance_bench.py](../../bench/sundance/analyze_sundance_bench.py), [plot_sundance_survival.py](../../bench/sundance/plot_sundance_survival.py), [test_multilane_bench.py](../../bench/sundance/test_multilane_bench.py)

---

## 1. Purpose & Architectural Context

Unlike `Kissat` (where LeanQbe ports upstream Kissat 4.0.4 1-to-1 and enforces event-by-event search lockstep against upstream C via [kissat_lockstep_diff.py](../../scripts/perf/kissat_lockstep_diff.py)), Sundance is an original self-certifying SMT-LIB2 / `CPC1` solver whose `UNSAT` verdicts are gated in-process by the verified 401-function proof checker `cpc_check_sundance_core_bytes` (`checkCoreExtMod`, `<= std3`) and whose `SAT` verdicts are gated by bottom-up `PROB` model evaluation (`sundance_validate_model_bytes`).

External SMT solvers (`z3`, `cvc5`, `bitwuzla`) use completely different search heuristics, clause databases, and Simplex/CDCL(T) data structures, so internal state lockstep against external solvers is neither meaningful nor desirable. Instead, Sundance enforces a **3-tier fidelity contract** separating:

1. **Tier 1 — Exact Cross-Lane FNV-64 Lockstep** across all Sundance compilation and execution lanes (`C0-direct`, `PrintC-ASan`, `LeanQbe-x64`, `LeanQbe-arm64`, plus `FastInterp` and `InterpVM` parity).
2. **Tier 2 — Semantic & Proof-Checked Fidelity** against external SMT solvers, independent zero-trust SAT model checking ([model_checker.py](../../scripts/sundance/model_checker.py)), and verified `cpc_check_sundance_core_bytes == 1` proof checking across native and `FastInterp` (`Pack64`) checker lanes.
3. **Tier 3 — Telemetry & 4-Stage Proof-Overhead Guard** tracking deterministic solver counters and isolating raw solving time from proof emission and standalone certificate verification.

---

## 2. The 3-Tier Fidelity Hierarchy

| Tier | Comparison Pair | Mandatory Invariant | Mechanism & Failure Action |
|---|---|---|---|
| **Tier 1: Exact Cross-Lane Lockstep** | Sundance lanes against each other: `C0-direct == PrintC-ASan == LeanQbe-x64 == LeanQbe-arm64` | Bit-exact `SUN1` event sequence, scalar state fields, FNV-1a 64-bit state hashes, and `"SUND"` output bytes | Zero-perturbation boundary symbol wrapping in [sundance_lockstep_diff.py](../../scripts/perf/sundance_lockstep_diff.py); any 1-bit mismatch pinpoints exact `(seq, ev, field)` and last matching event `seq - 1`. |
| **Tier 2: Semantic & Proof-Checked Fidelity** | Sundance vs `z3` / `cvc5` / `bitwuzla` + zero-trust validators | `0` `SAT` vs `UNSAT` contradictions; `100%` `SAT` models pass `model_checker.py`; `100%` certified `UNSAT` proofs pass `cpc_check_sundance_core_bytes == 1` across `sun_chk_qbe`, `sun_chk_c0`, `sun_chk_fi` | Enforced continuously by [run_multilane_bench.py](../../bench/sundance/run_multilane_bench.py) and [diff_oracle.py](../../scripts/sundance/diff_oracle.py); failures auto-minimize via [ddmin_smt2.py](../../scripts/sundance/ddmin_smt2.py). |
| **Tier 3: Telemetry & Proof-Overhead Guard** | Sundance `HEAD` vs Sundance `BASE` on `manifest_dev.json` | Deterministic telemetry digest (`telem_hash`), `< 2x` counter drift advisory, and explicit 4-stage `solve_only` / `solve_emit` / `check` / `total_certified` accounting | Reported per theory (`Prop`, `QF_UF`, `QF_LRA`, `QF_LIA`, `QF_LIRA`, `QF_DT`, `QF_BV`, `Quant`) by [analyze_sundance_bench.py](../../bench/sundance/analyze_sundance_bench.py). |

---

## 3. Tier 1 Specification: Zero-Perturbation FNV-64 Event-Hash Lockstep

### 3.1 Hash Primitive (`fnv1a_64`)

All cross-lane state digests use standard 64-bit FNV-1a over little-endian byte and `uint64_t` streams:
- Offset basis: `0xcbf29ce484222325ULL` (`14695981039346656037ULL`)
- Prime multiplier: `0x00000100000001b3ULL` (`1099511628211ULL`)
- Byte step: `h = (h ^ byte) * FNV_PRIME`
- `u64` step: 8 little-endian byte steps `b = 0..7` of `(v >> (8 * b)) & 0xFF`

### 3.2 Zero-Perturbation Multi-Lane Boundary Wrapping

To instrument `C0-direct` (`clang -O3 -fwrapv -fno-strict-aliasing`), `PrintC-ASan` (`clang -O1 -fsanitize=address,undefined -fno-sanitize-recover=all`), and `LeanQbe-{x64,arm64}` (`Driver.compileFnsWith` native assembly) **identically without modifying repository `.lean` sources**:

1. `LeanQbe` compiles `sundanceSolverMod` with an `InlinePolicy` that keeps the traced boundary symbols out-of-line (`maxSize = 0` on traced boundary callees, `40` on all internal helpers).
2. In both the `PrintC`-emitted C99 translation unit and the `LeanQbe`-emitted `.s` assembly file (inside an isolated `/tmp` build directory), definitions of each traced symbol `<fn>` are renamed to `__real_<fn>` while all call sites continue invoking `<fn>`.
3. All lanes link against the identical C99 trace shim (`sun_trace_hooks.c`), which calls `__real_<fn>`, inspects read-only memory slices and return values, updates running and per-event FNV-64 hashes, and writes tab-separated `SUN1` records to `SUN_TRACE_OUT` when enabled.

### 3.3 Canonical `SUN1` Event Catalog

Each trace line has the canonical format:
```text
SUN1	seq=<u64>	ev=<NAME>	rc=<u64>	a0=<u64>	a1=<u64>	h_pay=<16hex>	h_run=<16hex>
```
covering all 6 deterministic solver and proof-checker boundaries:

| Boundary Group | Event Name (`ev`) | Wrapped Symbol | `a0` / `a1` Scalars & `h_pay` Digest |
|---|---|---|---|
| **1. Frontend & `PROB` DAG** | `FE_PROB` | `sundance_frontend_query_bytes` | `a0 = theory_mask`, `a1 = prob_len`; `h_pay` = FNV-64 over `FrontendSummary` scalars + serialized `CPC1` `PROB` DAG + DIMACS bytes |
| **2. CDCL Search & LRAT** | `CDCL_DECIDE`, `KISSAT_SOLVE`, `PROP_LRAT` | `kissat_next_decision_variable`, `kissat_solve_bytes`, `capture_binary_lrat_fueled` | Decision variableidx, CNF byte length / verdict, and binary `LRAT` byte length + FNV-64 digest |
| **3. E-Graph & CDCL(T)** | `EG_ASSERT_EQ`, `EG_ASSERT_DISEQ`, `CDCLT_LOAD`, `CDCLT_SOLVE`, `CDCLT_FE` | `eg_assert_equal`, `eg_assert_disequal`, `sundance_cdclt_load_prob_bytes`, `sundance_cdclt_solve`, `sundance_cdclt_solve_fe_bytes` | E-graph term IDs / literal polarities, merge & conflict status, `SCPR` (`CC01` / DT / Quant / `subLrat`) payload FNV-64 |
| **4. Simplex & B&B (`LIRA`)** | `LRA_PIVOT`, `LIRA_BB_VAR`, `LIRA_CHECK`, `LIRA_CONFLICT`, `LIRA_CPCP` | `lra_pivot_and_update`, `lira_find_fractional_var`, `sundance_lira_check_lira`, `sundance_lira_extract_conflict_lits`, `sundance_lira_solve_cpcp` | Tableau `(row_r, entering_nb)` pivot sequence, fractional B&B split variable, conflict literal array FNV-64, and `SCPR` (`LFK1`/`ORD1`/`subLia`) FNV-64 |
| **5. BV Ring & Bitblasting** | `BV_POLY`, `BV_LOWER`, `BV_SOLVE` | `sundance_bvpoly_try_emit`, `sundance_bv_lower_prob`, `bv_solve_bytes` | `BVP1(64)` framed polynomial witness FNV-64, `BVP1(32)` lowered gate count & AIG FNV-64, bitblast verdict |
| **6. Verified Proof & Model Gate** | `CHK_STEP_*`, `CHK_BYTES`, `MDL_VALID`, `SUND_DONE` | `sc_check_{tseitin,dt_quant,sub_cc,sub_lfk,sub_bvp,sub_lia_bb,sub_lrat}`, `cpc_check_sundance_core_bytes`, `sundance_validate_model_bytes`, `sundance_solve_and_check` | Per-step `(step_idx, ok)`, checker `rc`, model validator `mok`, and final `"SUND"` `(verdict, engine_id, flags, prob, cert, model)` FNV-64 |

### 3.4 First-Divergence Bisector & 1-Bit Fault Injection

Given any pair of traces `(ref_lane, cand_lane)`, `find_first_divergence`:
1. Streams both `SUN1` logs in `O(N)` memory, verifying `seq == 1..K` continuity.
2. Pinpoints the smallest `seq` where `ev`, `rc`, `a0`, `a1`, `h_pay`, or `h_run` differs (or where one stream terminates early), recording `last_good_seq = seq - 1` and classifying the subsystem (`FRONTEND`, `CDCL`, `EGRAPH_CDCLT`, `LIRA_SIMPLEX_BB`, `BV`, `CHECKER`, `DRIVER`).
3. Supports deterministic 1-bit fault injection (`SUN_FAULT_SPEC=<ev>:<occ>:<field>:<bit>`) and source/assembly perturbation tests verifying exact event-index localization.

---

## 4. 4-Stage Proof-Emission & Certificate-Checking Overhead Contract

A central requirement of Sundance benchmarking is measuring **how much overhead proof generation and verified certificate checking add** on top of raw solving. Every `UNSAT` benchmark run in [run_multilane_bench.py](../../bench/sundance/run_multilane_bench.py) executes an in-process `CLOCK_MONOTONIC` 4-stage timing harness using `sundanceSolverMod` and unified `checkCoreExtMod` entrypoints:

1. **`solve_only_ms` (Stage 1 — Raw Solver, Proof Logging Disabled):**
   - `ENG_PROP`: `sundance_frontend_query_bytes` + `kissat_solve_bytes` (skips `PropCloseWs` Tseitin replay, `capture_binary_lrat_fueled`, and `CPCP` assembly).
   - `ENG_BV`: `sundance_frontend_query_bytes` + `sundance_bvpoly_try_emit` (if algebraic ring) or `sundance_bv_lower_prob` + `bv_solve_bytes` (skips `sundance_bv_verify_step`, `vmap` extraction, and `CPCP` framing).
   - `ENG_CDCLT`: `sundance_frontend_query_bytes` + `sundance_cdclt_init` + `sundance_cdclt_load_prob_bytes` + `sundance_cdclt_solve` (skips `cd_serialize_out_prob`, `CdLratSt` LRAT proof reconstruction, and `cd_format_lrat_cpcp`).
   - `ENG_LIRA`: `sundance_lira_solve_smt2(..., out_ptr=0, out_cap=0, ...)` (`cpcp_mode = 0`: skips `ws_cpcp_record_theory_conflict`, `LFK1`/`ORD1`/`subLia` serialization, and `sundance_lira_close_cpcp_lrat`).
2. **`solve_emit_ms` (Stage 2 — Solver + `CPCP` Proof Emission, Unchecked):**
   - Runs the full `"SCPR"` proof-emitting entrypoint (`sundance_prop_close_frontend`, `drv_solve_bv_prob_to_scpr`, `sundance_cdclt_solve_fe_bytes`, or `sundance_lira_solve_cpcp`) producing `(prob_bytes, cert_bytes)` prior to `cpc_check_sundance_core_bytes`.
   - **Emission Overhead:**
     $$\text{emit\_overhead\_ms} = \text{solve\_emit\_ms} - \text{solve\_only\_ms}, \qquad \text{emit\_overhead\_pct} = 100 \times \frac{\text{solve\_emit\_ms} - \text{solve\_only\_ms}}{\text{solve\_only\_ms}}$$
3. **`check_ms` (Stage 3 — Standalone Verified `cpc_check_sundance_core_bytes` Certificate Verification):**
   - Measured independently on the emitted `(prob, cert)` pair across all enabled checker lanes:
     - `sun_chk_qbe`: `checkCoreExtMod` compiled to native code by `LeanQbe` (`x86_64` / `aarch64`)
     - `sun_chk_c0`: `checkCoreExtMod` compiled by `clang -O3` (`C0-direct`)
     - `sun_chk_fi`: `checkCoreExtMod` executed by verified `FastInterp` `Pack64VM` (`<= std3`)
   - **Checker Overhead Metrics:**
     $$\text{check\_overhead\_vs\_solve\_pct} = 100 \times \frac{\text{check\_ms}}{\text{solve\_only\_ms}}, \qquad \text{check\_share\_of\_certified\_pct} = 100 \times \frac{\text{check\_ms}}{\text{total\_certified\_ms}}$$
4. **`total_certified_ms` (Stage 4 — End-to-End Certified `UNSAT` Time):**
   - $\text{total\_certified\_ms} = \text{solve\_emit\_ms} + \text{check\_ms}$ (also cross-checked against single-call `sundance_solve_and_check`).
   - **Total Certification Ratio & Overhead:**
     $$\text{total\_certified\_ratio} = \frac{\text{total\_certified\_ms}}{\text{solve\_only\_ms}}, \qquad \text{total\_certified\_overhead\_pct} = 100 \times \left(\frac{\text{total\_certified\_ms}}{\text{solve\_only\_ms}} - 1\right)$$

[analyze_sundance_bench.py](../../bench/sundance/analyze_sundance_bench.py) reports all four stages (aggregate sum, arithmetic mean, median, and geomean ratios) across all **8 canonical theory families** (`Prop`, `QF_UF`, `QF_LRA`, `QF_LIA`, `QF_LIRA`, `QF_DT`, `QF_BV`, `Quant`) and across all **3 checker lanes** (`sun_chk_qbe`, `sun_chk_c0`, `sun_chk_fi`).

---

## 5. Canonical `sundance_bench_v1` JSONL & `< 40 KB` Survival SVG Contract

### 5.1 `sundance_bench_v1` JSONL Record Fields

Every record written by [run_multilane_bench.py](../../bench/sundance/run_multilane_bench.py) validates against `schema == "sundance_bench_v1"` and carries:
- Provenance: `schema`, `run_id`, `git_sha`, `arch`, `cpu_model`, `suite_tier`, `theory` (canonical 8-theory family), `raw_logic`, `instance`, `instance_sha256`, `lane`, `proof_mode`, `rep`, `timeout_s`, `mem_limit_mb`.
- Verdict & 4-stage timings: `verdict` (`"sat" | "unsat" | "unknown" | "timeout" | "oom" | "error"`), `solve_ms` (primary lane wall time), `solve_only_ms`, `solve_emit_ms`, `proof_emit_ms` (`max(0, solve_emit_ms - solve_only_ms)`), `check_ms` (active checker lane), `check_native_ms` (`sun_chk_qbe`), `check_c0_ms` (`sun_chk_c0`), `check_fi_ms` (`sun_chk_fi`), `total_certified_ms`, `e2e_self_cert_ms`.
- Integrity & size metrics: `check_rc`, `model_ok`, `prob_bytes`, `cert_bytes`, `model_bytes`, `cert_steps`, `subcert_kinds`, `peak_rss_kb`, `exit_code`, `telem`, `telem_hash`, `error_tag`.

### 5.2 Survival SVG & Compressed Artifact Budget

[plot_sundance_survival.py](../../bench/sundance/plot_sundance_survival.py) enforces the repository visual and storage invariants:
- Pure-Python deterministic XML SVG generation (`< 40 KB` / `<= 40,959` bytes per SVG, opaque `#ffffff` background `<rect>`, Okabe-Ito colorblind-safe palette, `data-survival-curve="1"` paths decimated to `<= 400` vertices).
- Explicit ratio qualifiers (`W-GM`, `W-AM`, `PAR-2`) with `20.0 ms` floor on solver wall-clock geomeans (`1.0 ms` floor on checker-only microbenchmarks) and standardized CPU labels (`AMD EPYC Zen 5`, `Arm Neoverse-V2`).
- Compact integer-microsecond/millisecond `.csv.xz` + `manifest.json` export (`< 1 MB`) compatible with the `artifacts` branch workflow.
