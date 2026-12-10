# Sundance Algorithmic Fidelity & Deviation Ledger

## Policy Header

- **Scope & Style Model:** Documents Sundance solver/checker root-cause deviations (`SD1a`–`SD8`),
  intentional fail-closed soundness and memory boundaries, and benchmark ground-truth/curation
  rules, modeled structurally on [kissat_deviation_ledger.md](kissat_deviation_ledger.md) and
  aligned with [sundance_fidelity_spec.md](reports/sundance_fidelity_spec.md).
- **Sundance Modules Covered:**
  - Verified native checker (`SundanceCheck`): [Check/Header.lean](../LeanQbe/T/Examples/Sundance/Check/Header.lean),
    [Check/Full.lean](../LeanQbe/T/Examples/Sundance/Check/Full.lean),
    [Check/SubBvpLrat.lean](../LeanQbe/T/Examples/Sundance/Check/SubBvpLrat.lean), and
    [Check/SubCcLfk.lean](../LeanQbe/T/Examples/Sundance/Check/SubCcLfk.lean)
    (`0x0088` `SubArt` consolidated in [Cpc/CheckCore/Src/SubArt.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Src/SubArt.lean)).
  - Native solver & certificate emission (`Sundance/Src`):
    [Src/Header.lean](../LeanQbe/T/Examples/Sundance/Src/Header.lean),
    [Src/Cnf.lean](../LeanQbe/T/Examples/Sundance/Src/Cnf.lean),
    [Src/Driver.lean](../LeanQbe/T/Examples/Sundance/Src/Driver.lean),
    [Src/KissatBridge.lean](../LeanQbe/T/Examples/Sundance/Src/KissatBridge.lean),
    [Src/BvPolyEmit.lean](../LeanQbe/T/Examples/Sundance/Src/BvPolyEmit.lean),
    [Src/FarkasEmit.lean](../LeanQbe/T/Examples/Sundance/Src/FarkasEmit.lean),
    [Src/LiraSmt2.lean](../LeanQbe/T/Examples/Sundance/Src/LiraSmt2.lean),
    [Src/LiraSmt2Base.lean](../LeanQbe/T/Examples/Sundance/Src/LiraSmt2Base.lean), and
    [Src/LiraBb.lean](../LeanQbe/T/Examples/Sundance/Src/LiraBb.lean).
- **Deviation Ledger Policy:**
  1. **Soundness over solve rate (fail-closed default):** Sundance must never accept an
     unverified UNSAT proof step, unvalidated SAT model, or mixed/unhandled sort or logic fragment.
     Whenever proof emission, certificate checking, or model checking cannot establish validity,
     the runtime fails closed (`UNKNOWN` / `0ULL`) and records an explicit failure flag in the
     `SUND` header.
  2. **Reconciled ledger discipline:** Every open solver/checker gap (`SD*`), intentional
     fail-closed boundary, and performance hotspot tracked under Wave-1 remediation must record its
     exact Lean source location, failure mode, and CI regression gate in this document and carry
     matching inline annotations (`// -- intentional deviation:` or `// -- local bugfix:`,
     `<= 100` columns) when touched in `LeanQbe/T/Examples/Sundance/`.
  3. **Audit Baseline ([devrez6_dual_arch.md](reports/devrez6_dual_arch.md)):**
     - `162 / 320` (`50.6%`) solved on `bench/sundance/manifest_dev.json` (`106` SAT, `56` certified
       UNSAT, `158` `UNKNOWN`) identically across `x86_64` (`AMD EPYC Zen 5`) and `aarch64`
       (`Arm Neoverse-V2`), with `0` contradictions, `0` invalid SAT models, and `56/56` (`100%`)
       certified UNSAT CPCP proofs accepted by both `sun_chk_qbe` and `sun_chk_c0`.
     - Four theories are already at `100%` solved & certified on `dev`: `QF_BOOL` (`20/20`),
       `QF_UF` (`26/26`), `QF_IDL` (`33/33`), and `QF_LRA` (`26/26`).

---

## Section 1 — Root-Caused `UNKNOWN` Gaps (`SD1a`–`SD8`, `158 / 320` Audit)

All `158` `UNKNOWN` verdicts observed on `manifest_dev.json` under certified execution map
to `10` localized root causes (`SD1a`–`SD8`). Notice that `108 / 158` (`68.4%`) already solve
internally before failing closed at certificate emission, certificate validation, or model
validation:

| ID | Theory & Bucket (`dev`) | Count (`N`) | Fail-Closed Site & Flag / Mode | Exact Lean Source Root Cause |
| :--- | :--- | ---: | :--- | :--- |
| **`SD1a`** | `QF_BV` (`adder_cla`, `d_qf_bv`, `bvident`, `wp_d`) | `36` U | `ENG_BV` / `SUND_FLAG_CERT_FAILCLOSE` (`1 << 2`) | `Src/KissatBridge.lean:929-932` emits `STEP_OP_SUB_ART` (`0x0088`) on bitblast UNSAT (`bv_solve_bytes == 20`), but legacy `Check/Full.lean:123-125` returns `0ULL` (`0x0088` `cpc_check_sub_art` is dispatched in `Cpc/CheckCore/Src/SubArt.lean`) and Kissat LRAT bytes are not bundled into the step payload. |
| **`SD1b`** | `QF_BV` (`grind_commring_bv_d_*`) | `6` U | `ENG_BV` / `SUND_FLAG_CERT_FAILCLOSE` (`1 << 2`) | `Src/BvPolyEmit.lean:640` (`solve_poly_ideal`) succeeds and emits `STEP_OP_SUB_BVP` (`0x0085`), but `Check/SubBvpLrat.lean:114-121` (`sc_bv_read_monom`) rejects `SC_OP_BV_ADD` / `SC_OP_BV_SUB` nested inside `SC_OP_BV_MUL` (e.g. `(r0 + c)*(r1 + 1)`). *(Note: `2` of these `6` VCs were corrected from `sat` to `unsat` in `SUN-W1-7`; see Section 3.)* |
| **`SD2`** | `QF_RDL` (`d_qf_rdl_*`) | `10` U | `ENG_LIRA` / `SUND_FLAG_CERT_FAILCLOSE` (`1 << 2`) | `Src/FarkasEmit.lean:1263-1276` emits `ORD1` (`flags=1`, `STEP_OP_SUB_LFK \| (1u << 16u)`) for strict Real difference cycles `x - y < c`, while `Check/SubCcLfk.lean:642` (`sc_check_ord_edges`) materializes `tmp_hyp[0] = (3ULL << 8ULL)` (`hkind = 0`, non-strict `<=`), which `sc_match_lfk_atom` (`SubCcLfk.lean:499-501`) rejects when `rel == 1 && is_int_atom == 0`. |
| **`SD3a`** | `QF_UFLIA` + `QF_UFLRA` (SAT) | `20` S | `ENG_LIRA` / `SUND_FLAG_MODEL_FAILCLOSE` (`1 << 3`) | `Src/LiraSmt2.lean:925` (`ws_emit_lrmd_model`) skips symbols with `sym_arity(sy) != 0u`, omitting uninterpreted function tables from `LRMD`; the model validator in `Src/Driver.lean` evaluates `SYM_APP` to unknown and triggers `SUND_FLAG_MODEL_FAILCLOSE` (`Driver.lean:1648-1653`). |
| **`SD3b`** | `QF_UFLIA` + `QF_UFLRA` (UNSAT) | `20` U | `ENG_LIRA` / `UNKNOWN` | `Src/LiraSmt2Base.lean:1343-1400` (`ws_check_uf_congruence`) adds Ackermann congruence clauses via `ws_add_clause` without recording `StepOp.subCc` (`0x0082`) CPCP steps + `ws_cpcp_add_base_cl`, so `sundance_lira_close_cpcp_lrat` (`Src/LiraSmt2.lean:1010`) fails to close the proof. |
| **`SD4`** | `QF_LIRA` (`d_qf_lira_*`) | `10` U | `ENG_LIRA` / `UNKNOWN` | `Src/LiraSmt2.lean:856-857` (`ws_cpcp_record_theory_conflict`) enforces `if (asort != cur_s) { return false; }`, rejecting mixed `Int`/`Real` conflicts even though `Check/SubCcLfk.lean:472` already permits mixed `arith_sort == 1` steps. |
| **`SD5`** | `QF_LIA` (`d_qf_lia` parity + `grind_cutsat_d_005`) | `11` U | `ENG_LIRA` / `UNKNOWN` | `Src/LiraBb.lean:478-521` lacks GCD/parity divisibility cuts (`gcd(c_i) ∤ rhs`), exhausting `max_bb_nodes` on `10` parity instances; `grind_cutsat_d_005` solves internally but exceeds `128` split magnitudes (`LiraSmt2.lean:831-832`) / `65536 B` aux chunk (`LiraSmt2.lean:870`) during CPCP B&B tree emission. |
| **`SD6`** | `QF_LIA` (`wp_d_*` `div`/`mod`) | `5` U | `ENG_LIRA` / `UNKNOWN` | `Src/LiraSmt2Base.lean:926-945, 1072` (`ws_linearize_divmod`) introduces synthetic Euclidean linearization bounds with `atid == WS_NONE_U32`, causing `Src/LiraSmt2.lean:855` (`if (atid == WS_NONE_U32 \|\| node_nch(ar, atid) != 2u) return false;`) to abort CPCP conflict recording. |
| **`SD7`** | `QF_DT` (`d_qf_dt_*`, `IntList`) | `20` (10S/10U) | `ENG_NONE` / `SUND_FLAG_UNSUP_FAILCLOSE` (`1 << 4`) | `IntList` constructors reference `Int`, setting `THEORY_DT \| THEORY_LIA` in `tmask`; `Src/Driver.lean:1755-1767` dispatches `~(THEORY_UF \| THEORY_DT \| THEORY_QUANT) == 0u` to `ENG_CDCLT` and `~(THEORY_LIA \| THEORY_LRA \| THEORY_UF) == 0u` to `ENG_LIRA`, hitting `else -> SUND_FLAG_UNSUP_FAILCLOSE`. |
| **`SD8`** | `Quant` (`d_quant_*`, `UFLIA`) | `20` (10S/10U) | `ENG_NONE` / `SUND_FLAG_UNSUP_FAILCLOSE` (`1 << 4`) | Quantified `UFLIA` formulas combine `THEORY_QUANT \| THEORY_UF \| THEORY_LIA`, hitting the same `else -> SUND_FLAG_UNSUP_FAILCLOSE` guard in `Src/Driver.lean:1755-1767`. |

---

## Section 2 — Intentional Fail-Closed Boundaries, C0 ABI Constraints & Hotspots

### 2A. Intentional Fail-Closed Soundness & Theory Boundaries

| Boundary / Constraint | Exact Location | Rationale |
| :--- | :--- | :--- |
| **Mandatory SAT/UNSAT self-certification gate** | `Src/Driver.lean:1626-1665` (`drv_gate_scpr_core`) | Every `SUND_UNSAT` verdict must return `1ULL` from `sundance_check_bytes`; every `SUND_SAT` verdict must return `1ULL` from `sundance_validate_model_bytes`. Failures write `SUND_FLAG_CERT_FAILCLOSE` / `SUND_FLAG_MODEL_FAILCLOSE` and return `0ULL` (`UNKNOWN`). |
| **Fail-closed unsupported logic & operator masks** | `Src/Driver.lean:1734-1737`, `Src/Cnf.lean:344-422` | Scripts setting `unsup != 0u` (`UNSUP_ARRAY`, `UNSUP_NONLINEAR`, `UNSUP_SEQ_STR`, `UNSUP_LAMBDA`) or `(tmask & THEORY_ARRAY) != 0u` exit cleanly with `SUND_FLAG_UNSUP_FAILCLOSE` and never fall back to heuristics. *(Arrays remain benchmarked separately in `QF_AX`/`QF_ABV`/`QF_AUFLIA` until Nelson-Oppen theory combination lands.)* |
| **`"BVP1"` magic disambiguation rule** | `Check/Header.lean:19-21`, `Check/Full.lean:114-125` | Both `BvPoly` (`SC_STEP_SUB_BVP = 0x0085`) and `Bitblast` (`SC_STEP_SUB_ART = 0x0088`) share magic `0x31505642` (`"BVP1"`). Every checker dispatcher routes strictly by `StepHeader.opc`, never by payload magic sniffing. |
| **Fixed-workspace ABI & bounded-fuel determinism** | `Src/Header.lean`, `Src/Driver.lean:1684-1745` | `sundance_solve_and_check` partitions a single caller-supplied workspace (`work_ptr`, `work_cap`; requires `> pad + 524288ULL`) into `fe_buf`, `scpr_buf`, and `eng_work` using `PageBuddy`-style alignment with zero dynamic heap allocation or OS traps inside solver kernels. |

### 2B. Tracked Performance Hotspots (Wave-1 Checker & Emission)

These non-soundness complexity bottlenecks explain the `dev` proof-overhead profile documented in
[devrez6_dual_arch.md](reports/devrez6_dual_arch.md) (`1.187x` x64 / `1.124x` arm64 live-cert
checking delta; `66.8%` `Prop` check share) and are preserved unmodified in this ledger until their
scheduled Wave-1 fixes land:

1. **`O(N^3)` `sc_check_sub_lrat` (`Check/SubBvpLrat.lean:829-886`):** Performs nested
   `O(n_lits^2)` `LitMap` uniqueness validation plus linear premise and literal scans across
   clauses (`66.8%` of `Prop` total certified runtime on `dev`).
2. **`O(N_steps^2)` `sc_find_step_off` + repeated `sc_check_prob_typed` (`Check/SubCcLfk.lean:666,676,851,861`):** Re-walks step offsets from `step_pos = 0` and re-typechecks the full `PROB` DAG on each `subLfk`/`subLia` step rather than caching typecheck status once per certificate and passing `soff` from `Check/Full.lean`.
3. **Double SMT-LIB2 parsing in `ENG_LIRA` (`Src/LiraSmt2.lean:1036-1037`):** `Driver.lean:1719`
   parses SMT-LIB2 into `fe_buf`, and `Driver.lean:1761` then passes raw `in_ptr` into
   `sundance_lira_solve_cpcp`, which parses the SMT-LIB2 input a second time.

---

## Section 3 — Ground-Truth Audit (`SUN-W1-7`) & Stratified Archive Policy

1. **`commring_bv` ground-truth fix ([export_leanqbe_vcs.py](../bench/sundance/export_leanqbe_vcs.py), [manifest_dev.json](../bench/sundance/manifest_dev.json)):**
   Two `QF_BV` `grind_commring_bv` VCs in `dev` — `grind_commring_bv_d_001` (`vc/19.smt2`, `c=6`)
   and `grind_commring_bv_d_004` (`vc/22.smt2`, `c=15`) — were previously mislabeled
   `expected_status: "sat"`. Because `(r0 + c) * (r1 + 1) = r0*r1 + r0 + c*r1 + c` holds identically
   over `BitVec bw`, asserting `(= (bvadd lhs (_ bv1 bw)) rhs)` simplifies identically to `1 = 0`
   (`unsat`). All `grind_commring_bv` cases (`k % 3 == 1` and `k % 3 != 1`) across `dev`,
   `held-out`, and `full` are now labeled `"unsat"`, giving `manifest_dev.json` exact totals of
   `320` instances (`141` `sat`, `179` `unsat`).
2. **Multi-tier disjoint curation & array strata ([curate_smtlib.py](../bench/sundance/curate_smtlib.py)):**
   - **`dev` (`320` instances):** `240` core SMT-LIB2 (`20` each across the `12` core `THEORIES`) +
     `80` LeanQbe VCs (`grind`, `bv_decide`, `wp_framecalc`), compact manifest `< 100 KB`.
   - **`held-out` (`2,400` instances):** `1,800` core SMT-LIB2 (`150` x `12`) + `300` array-theory
     SMT-LIB2 (`100` each across `ARRAY_THEORIES = ("QF_AX", "QF_ABV", "QF_AUFLIA")`) + `300`
     LeanQbe VCs.
   - **`full` (`5,200` instances):** `4,800` SMT-LIB2 (`320` across all `15` `ALL_THEORIES`) + `400`
     LeanQbe VCs.
   - All three splits enforce pairwise empty intersection under both exact `smt2_sha256` and
     comment/alpha-normalized `ast_sha256`.
3. **Dual-arch `< 40 KB` survival SVGs ([plot_sundance_survival.py](../bench/sundance/plot_sundance_survival.py)):**
   Enforces `bytes <= 40,959 B` (`< 40 KB`), `<= 400` vertices per curve with adaptive vertex
   budgeting/decimation across up to `6` solvers x `2` architectures, deterministic XML rendering,
   opaque `#ffffff` background, explicit `W-GM` / `W-AM` / `PAR-2` labels, and `< 1 MB`
   `survival.csv.xz` round-trips via `--check-invariants`.

---

## Section 4 — Maintenance & CI Verification Rules

1. **Cross-lane & cross-ISA FNV-64 trajectory lockstep ([sundance_lockstep_diff.py](../scripts/perf/sundance_lockstep_diff.py)):**
   Every solver/driver/frontend change must preserve `0` FNV-64 event divergences between `C0`
   (`clang -O3`), `ASan` (`clang -O1 -fsanitize=address,undefined`), and `LeanQbe` native lanes
   (`qbe_x64` / `qbe_arm64`) under the fast (`< 5 s`) 12-theory Tier-1 CI sentinel
   (`python3 -B scripts/perf/sundance_lockstep_diff.py --tier1`), covering `1` SAT + `1` UNSAT
   instance across all `12` core `THEORIES` (`24` cases).
2. **Offline benchmark curation & plotting gates:**
   - `python3 -B -m unittest bench/sundance/test_suite_curation.py bench/sundance/test_multilane_bench.py scripts/perf/test_sundance_lockstep_diff.py`
   - `python3 -B bench/sundance/plot_sundance_survival.py --mode overall --check-invariants`
   - `python3 -B bench/sundance/plot_sundance_survival.py --mode per-theory --check-invariants`
3. **Ledger synchronization:** Any Wave-1 or Wave-2 PR resolving or modifying an `SD*` entry or
   intentional boundary in `LeanQbe/T/Examples/Sundance/` must update Section 1 or Section 2 of
   this ledger and pass `python3 -B scripts/check_readme_claims.py --fast --verify-headlines`,
   `python3 -B scripts/sync_hubs.py --strict --check`, and
   `python3 -B scripts/check_firewall.py --require-isa --data-proof --purity-ref --modsys`.

---

## Section 5 — Upstream-Parity Gate (`strat10k` Baseline `cfdae29e3`, `511 -> 0` Ratchet)

### 5A. Required Frontmatter & Hard Gate Thresholds

```yaml
schema: sundance_deviation_ledger_v1
baseline_sha: cfdae29e3
target_suite: strat10k_x86_64
baseline_summary:
  sundance_upstream_solved: 2961
  sun_qbe_x64_solved: 1514
  upstream_solved_missed_baseline: 511
  upstream_solved_missed_by_pillar:
    UFDTLIA: 99
    QF_LIA_UFIDL_IDL_UFLIA: 246   # QF_LIA(91) + QF_UFIDL(69) + QF_IDL(43) + QF_UFLIA(43)
    QF_UF: 106
    other: 60                     # QF_BOOL(26) + UFLIA(18) + QF_NIA(8) + AUFLIA(6) + LIA(2)
hard_gates:
  verdict_contradictions: 0          # SAT vs UNSAT against sundance_upstream / z3 / cvc5
  cert_check_failed: 0               # UNSAT emitted by solve-emit failing cpc_check_sundance_core_bytes
  model_failclose_false_sat: 0       # solve-only SAT rejected by sundance_validate_model_bytes
  solve_only_vs_emit_anomalies: 0    # instances with so > 100ms and so/se > 2.0x
  chk_qbe_vs_c0_ratio_max: 1.05      # sum(check_ms) / sum(check_c0_ms) <= 1.05 (target <= 1.00)
  total_cert_over_so_max: 1.20       # global total_certified_ms / solve_only_ms <= 1.20 (target ~1.15)
  upstream_solved_missed_max: 398    # monotonically ratcheted: 511 -> 471 -> 417 -> 398 -> 294 -> 211 -> 144 -> 0
```

### 5B. Per-Deviation Upstream-Parity Tracking Table (`511` Baseline + Policy/Perf Gates)

Every remaining cluster where `sun_qbe_x64` differs from `sundance_upstream` (missed verdict,
`> 2.0x` `solve_only_ms` anomaly, or intentional fail-closed rejection) is tracked below. The
upstream-missed buckets sum to **`511 / 511`** (`113` `CLOSED`: `40` at base `d6e7ef20a` + `54`
`UFDTLIA` in `SUN-FID-1a` + `19` `QF_BOOL` in `SUN-PERF-3`; `398` `OPEN`):

| `dev_id` | `category` | `raw_logic` | `count` | `sentinel_ids` | `code_anchor` | `owner_pr` | `status` |
| :--- | :--- | :--- | ---: | :--- | :--- | :--- | :--- |
| `SD-001` | `INTENTIONAL_FAILCLOSE` | `QF_UF`, `QF_LIA` | `2` | `local_diag_run_inc_uf_q0`, `local_diag_run_inc_lira_q0` | `Src/Driver.lean:2194-2201`, `Src/LiraSmt2.lean:741-754`, `stage_sundance_static.py:466-471,581-586` (single-shot `q_enc == 0 && n_check_sats > 1` fail-closes to `unknown`; `--query Q` preserves incremental queries) | `SUN-PERF-1` | `PERMANENT_POLICY` |
| `SD-002` | `PERF_GAP` | `QF_AUFLIA`, `QF_UFLRA` (+11 logics) | `185` | `swap_t3_pp_nf_ai_00010_007`, `swap_t1_pp_sf_ai_00008_004`, `pb_real_40_80_60_86` | `stage_sundance_static.py:511-537`, `run_multilane_bench.py:664-685`, `Src/LiraSmt2.lean:1819-1910`, `Src/LiraSmt2Base.lean:808-945` (`ENG_CDCLT` 4x `cap_t` parity + `ENG_LIRA` `cpcp_mode=2` zero-emission solve-only parity) | `SUN-PERF-1` | `CLOSED` |
| `SD-003a` | `MISSING_THEORY` | `UFDTLIA` | `54` | `20241211-verus/*` (`54/99` certified UNSAT, `check_rc=1`, `0` `cert_check_failed`, `0` contradictions; plus `20/20` `dev QF_DT` `10` SAT `DTMD` + `10` UNSAT) | `Src/Driver.lean:2250`, `Src/NopCombineBase.lean`, `Src/NopCombine.lean` (`THEORY_DT` + certified `0x00D0..0x00D8` DT rules, `DTMD` models, VSIDS heap, multi-group E-matching, `nv <= 72`) | `SUN-FID-1a` | `CLOSED` |
| `SD-003b` | `EMITTER_GAP` | `UFDTLIA` | `45` | `20241211-verus/*` (`45/99` remaining fail-closed `unknown`: `8` `> 64` DT decls `CPC_MAX_DT_DECLS`, `~15` `>= 2^64` bignum `LFK1`, `~22` nested-quant/Skolem) | `Cpc/CheckCore/Src/{Header,ValidateExt,SubCcLfk,Rules}.lean` (fail-closed in `NopCombine` for `0` `cert_check_failed`) | `SUN-FID-1b` / `1d` | `OPEN` |
| `SD-004` | `EMITTER_GAP` | `QF_UF` | `16` | `QG`/`SEQ`/`Goel` `cert_check_failed` | `Src/CdclT.lean:586-594` (`0x0040` `cnfAndPos` `n_prem=1` fixed in `953101510`) | `SUN-FID-1a` | `CLOSED` |
| `SD-005` | `MISSING_THEORY` | `QF_UF` | `48` | `2018-Goel-hwbench` (48 fast `<200ms` unk) | `Src/CdclT.lean:511-521`, `Src/CdclTBase.lean:653-676` (non-Bool `OP_ITE`, pooled `OP_DISTINCT` `cpcp_failed=1`, `distinct <= 32` cap) | `SUN-FID-1c` | `OPEN` |
| `SD-006` | `SOLVER_BUG` | `QF_UF` | `7` | `eq_diamond12`, `SEQ015_size3`, `NEQ023_size4`, `PEQ012_size3` | `Src/CdclT.lean:71-75,218-221`, `Src/CdclTBase.lean:1229-1234,1637-1658` (partial `ext_lits` import & incomplete model diseq check) | `SUN-FID-1c` | `OPEN` |
| `SD-007` | `EMITTER_GAP` | `QF_UF` | `3` | `z3.1184147`, `z3.1184163`, `z3.1184131` | `Src/ProofForest.lean`, `Cpc/CheckCore/Src/SubCcLfk.lean:273,290` (UF `arity > 2` in `CC01`) | `SUN-FID-1c` | `OPEN` |
| `SD-008` | `SEARCH_CAP` | `QF_UF` | `7` | `micro_egraph_chain_8k`, `micro_egraph_chain_20k`, `diamond_4k`, `gensys_brn*` | `bench/sundance/remote_sundance_runner.c:2347` (DevRez default `work_mb=64` starvation) | `SUN-FID-1a` | `OPEN` |
| `SD-009` | `PERF_GAP` | `QF_UF` | `25` | `pgm_protocol`, `firewire_tree` | `Src/CdclT.lean:253,287-291` (`O(n_vars)` linear decision scan + `max_iters = 100,000`) | `SUN-FID-1c` | `OPEN` |
| `SD-010` | `EMITTER_GAP` | `QF_UFLIA` | `23` | `bao1x` / `sundance_no` (`RC-2` `cert_check_failed`) | `Src/FarkasEmit.lean`, `Src/LiraSmt2.lean` (fixed in `7fd7c049e` / `d6e7ef20a`) | `SUN-FID-1a` | `CLOSED` |
| `SD-011` | `EMITTER_GAP` | `QF_UFLIA` | `10` | `hash_uns_*` (9 UNSAT + 1 SAT `so=OK/se=unk`) | `Src/LiraSmt2Base.lean:1091-1102,1921`, `Src/LiraSmt2.lean:966` (arith ITE `BV_GUARD`, UF `arity > 2`, B&B `n_fn > 1024`) | `SUN-FID-1d` | `OPEN` |
| `SD-012` | `PERF_GAP` | `QF_UFLIA` | `10` | `mathsat`, `Certora` | `Src/LiraSmt2.lean:520-536`, `Src/LiraSmt2Base.lean:1898-1907` (`O(N)` `ws_pick_decision`, no restarts, `O(N^3)` Ackermann) | `SUN-FID-1e` | `OPEN` |
| `SD-013` | `SEARCH_CAP` | `QF_LIA` | `15` | `problem__032`, `problem__034`, `SIMPLEBITADDER`, `fig9` | `bench/sundance/remote_sundance_runner.c:1633,2347` (`work_mb=64` / `out_mb=16` starvation) | `SUN-FID-1a` | `OPEN` |
| `SD-014` | `EMITTER_GAP` | `QF_LIA` | `25` | `g063`, `g064`, `fuzz_lira_big_*`, `p7` | `Src/LiraSmt2Base.lean:1091-1122,1207-1215,1254-1298` (arith `ITE`/`abs` `BV_GUARD`, `>= 2^52` bignum consts) | `SUN-FID-1d` | `OPEN` |
| `SD-015` | `SEARCH_CAP` | `QF_LIA` | `21` | `tightrhombus-*`, `mod-neg-rewrite` | `Src/LiraBb.lean`, `Src/LiraSmt2Base.lean:1126-1128` (Gomory/Hermite cuts + negative-divisor `mod` rewrite) | `SUN-FID-1e` | `OPEN` |
| `SD-016` | `PERF_GAP` | `QF_LIA` | `30` | `RF-*`, `ezsmt`, `SMPT`, `Dartagnan`, `ParallelPrefixSum_006` | `Src/LiraSmt2.lean:520-635`, `Src/LraSimplex.lean:561` (`O(N)` decision scan, no restarts, eager `lra_materialize_model`) | `SUN-FID-1e` | `OPEN` |
| `SD-017` | `EMITTER_GAP` | `QF_UFIDL` | `21` | `c6_s`, `c8n_s`, `c9n_s`, `set_union5`, `OOO2`, `reverse_acyclic4` | `Src/LiraSmt2Base.lean:1091-1102,1921,2239` (UF `arity > 2`, arith ITE `BV_GUARD`, `usort_ites`) | `SUN-FID-1d` | `OPEN` |
| `SD-018` | `PERF_GAP` | `QF_UFIDL` | `48` | `vlsat3_l*` (38 Bouvier), `RDS`, `vhard5`, `vhard7` | `Src/LiraSmt2.lean:520-536`, `Src/LiraSmt2Base.lean:1898` (`O(N)` scan over 38K-216K nodes, `O(N^3)` Ackermann, no IDL fast-path) | `SUN-FID-1e` | `OPEN` |
| `SD-019` | `EMITTER_GAP` | `QF_IDL` | `1` | `maze-generation` (`cert_check_failed`) | `Src/KissatBridgeBase.lean:1087-1097` (`0x0040` `cnfAndPos` `n_prem=1` fixed in `953101510`) | `SUN-FID-1a` | `CLOSED` |
| `SD-020` | `SEARCH_CAP` | `QF_IDL` | `8` | `09.300.graph`, `SelectionSort`, `diamonds.11.2`, `FISCHER14` | `bench/sundance/remote_sundance_runner.c:2347` (`work_mb=64` starvation) | `SUN-FID-1a` | `OPEN` |
| `SD-021` | `EMITTER_GAP` | `QF_IDL` | `11` | `cache_neg.1step`, `bignum_idl1`, `inf-bakery-mutex-16` | `Src/LiraSmt2Base.lean:1091-1102,1254-1298`, `Src/LiraSmt2.lean:966` (`>= 2^52` consts, arith ITE, B&B `n_fn > 1024`) | `SUN-FID-1d` | `OPEN` |
| `SD-022` | `PERF_GAP` | `QF_IDL` | `23` | `CELAR*`, `*.300.graph`, `vlsat3_c03`, `sal`, `qlock` | `Src/LiraSmt2.lean:520-536` (`O(N)` scan, no restarts, `BigRat` simplex vs `i64` Bellman-Ford IDL fast-path) | `SUN-FID-1e` | `OPEN` |
| `SD-023a` | `PERF_GAP` | `QF_BOOL` | `11` | `hgen_05199`, `clustered-random_02475`, `coloring_00375`, `pigeon-hole_00611`, `xorsat_00870`, `bmc_03615`, `sgen_01330`, `mutilated-chessboard_09915`, `graph-coloring_17997`, `sudoku-php_18097`, `curated-hard24-extra_75736` (`11/11` `CheckCoreExt` `check_rc=1`) | `Src/KissatLrat.lean`, `Src/KissatBridgeBase.lean`, `Src/KissatBridge.lean` (single-pass streaming CDCL+LRAT + failed-literal probing; eliminates double-solve & triple `lrat_check_bytes`) | `SUN-PERF-3` | `CLOSED` |
| `SD-023b` | `PERF_GAP` | `QF_BOOL` | `2` | `random-graph-xorsat_00938`, `bounded-model-checking_03744` | `Src/KissatLrat.lean` (remaining hard XOR-SAT / large-BMC CDCL+LRAT emitters `> 10s` or proof-buffer cap) | `SUN-FID-1e` | `OPEN` |
| `SD-024a` | `SEARCH_CAP` | `QF_BOOL` | `8` | `clustered-random_02470`, `clustered-random_02488`, `pigeon-hole_00560`, `2d-strip-packing_03726`, `automata-synchronization_01370`, `belpyramid-puzzle_15770`, `stable-semantics_17878`, `cryptography_19424` (`4` UNSAT `check_rc=1` + `4` SAT) | `Src/KissatLrat.lean` (`LRAT_DEFAULT_CONFLS = 2,000,000` single-pass solver replaces `DEFAULT_SOLVE_FUEL = 4M` pre-solve) | `SUN-PERF-3` | `CLOSED` |
| `SD-024b` | `SEARCH_CAP` | `QF_BOOL` | `5` | `clustered-random_02498`, `random-graph-xorsat_00865`, `agile_08939`, `hgen_13360`, `hgen_20805` | `Src/KissatLrat.lean` (remaining XOR-SAT / hard SAT instances needing Gaussian/walk inprocessing) | `SUN-FID-1e` | `OPEN` |
| `SD-025` | `EMITTER_GAP` | `UFLIA` | `18` | `simplify2`, `sledgehammer`, `boogie`, `spec_sharp` | `Src/NopCombine.lean` (`11` `subOrd`/`subLfk`/tautology `cert_check_failed` + `7` E-matching/SAT search) | `SUN-FID-1a` / `SUN-FID-1e` | `OPEN` |
| `SD-026` | `MISSING_THEORY` | `QF_NIA` | `8` | `cpc_probe` `idm-*` (const-divisor `div`/`mod`) | `Src/Parser.lean` (`UNSUP_NONLINEAR` set on `QF_NIA` linear const-divisor `div`/`mod`) | `SUN-FID-1a` | `OPEN` |
| `SD-027` | `EMITTER_GAP` | `AUFLIA` | `6` | `Rodin` (2 `subOrd` `cert_check_failed` + 4 quant/array) | `Src/NopCombine.lean`, `Src/CdclT.lean` (`2` `NopCombine` `subOrd` cert fail + `4` quant/array E-matching/Skolem) | `SUN-FID-1a` / `SUN-FID-1e` | `OPEN` |
| `SD-028` | `MISSING_THEORY` | `LIA` | `2` | `g032`, `ARI572_1` | `Src/NopCombine.lean` (missing Skolemization of top-level `not (forall ...)` / `exists`) | `SUN-FID-1a` | `OPEN` |

### 5C. Automated Ratchet Rule

On every DevRez `strat10k` run (`results.jsonl`), the upstream-parity ratchet enforces:
1. Zero regression on any hard gate (`verdict_contradictions == 0`, `cert_check_failed == 0`,
   `model_failclose_false_sat == 0`, `solve_only_vs_emit_anomalies == 0`, `chk_qbe / chk_c0`,
   `total_certified / solve_only`).
2. For every `raw_logic`, `upstream_solved_missed` MUST NOT exceed the sum of `OPEN` + `IN_FLIGHT`
   + `PERMANENT_POLICY` counts in Section 5B for that logic (no silent regressions).
3. Every `CLOSED` entry's `sentinel_ids` must return the exact expected certified verdict within
   `2.0x` of `sundance_upstream` (and every `PERMANENT_POLICY` entry must return fail-closed
   `unknown` in single-shot mode while preserving explicit `--query Q` execution).
