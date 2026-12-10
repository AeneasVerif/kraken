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
