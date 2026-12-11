# Sundance Algorithmic Fidelity & Deviation Ledger

## Policy Header

- **Scope & Style Model:** Documents Sundance solver/checker root-cause deviations (`SD1a`–`SD8`),
  intentional fail-closed soundness and memory boundaries, and benchmark ground-truth/curation
  rules, modeled structurally on [kissat_deviation_ledger.md](kissat_deviation_ledger.md) and
  aligned with [sundance_fidelity_spec.md](reports/sundance_fidelity_spec.md).
- **Sundance Modules Covered:**
  - Verified native checker (`CheckCoreExt`): [Cpc/CheckCore/Src/Header.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Src/Header.lean),
    [Cpc/CheckCore/Src/SubAcCrpLia.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Src/SubAcCrpLia.lean),
    [Cpc/CheckCore/Src/SubBvpLrat.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Src/SubBvpLrat.lean),
    [Cpc/CheckCore/Src/SubCcLfk.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Src/SubCcLfk.lean), and
    [Cpc/CheckCore/Src/SubArt.lean](../LeanQbe/T/Examples/Cpc/CheckCore/Src/SubArt.lean).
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
| **Mandatory SAT/UNSAT self-certification gate** | `Src/Driver.lean:1626-1665` (`drv_gate_scpr_core`) | Every `SUND_UNSAT` verdict must return `1ULL` from `cpc_check_sundance_core_bytes`; every `SUND_SAT` verdict must return `1ULL` from `sundance_validate_model_bytes`. Failures write `SUND_FLAG_CERT_FAILCLOSE` / `SUND_FLAG_MODEL_FAILCLOSE` and return `0ULL` (`UNKNOWN`). |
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
  # Note: cfdae29e3 baseline labels corrected (sun_qbe_x64 solved 2,961 vs upstream 1,514;
  # the two integers were transposed in the initial YAML block).
  sun_qbe_x64_solved: 2961
  sundance_upstream_solved: 1514
  upstream_solved_missed_baseline: 511
  upstream_solved_missed_by_pillar:
    UFDTLIA: 99
    QF_LIA_UFIDL_IDL_UFLIA: 246   # QF_LIA(91) + QF_UFIDL(69) + QF_IDL(43) + QF_UFLIA(43)
    QF_UF: 106
    other: 60                     # QF_BOOL(26) + UFLIA(18) + QF_NIA(8) + AUFLIA(6) + LIA(2)
latest_verified_sweep:
  commit_sha: 9cc1c2e37
  date_utc: 2026-12-11
  host: tjbp32.prod.google.com    # DevRez AMD EPYC 9B45 (Zen 5, 128c/socket)
  sun_qbe_x64_solved: 3383        # 1,704 SAT + 1,679 certified UNSAT (+422 vs cfdae29e3; 2.22x upstream)
  sun_c0_x64_solved: 3387         # 1,708 SAT + 1,679 certified UNSAT (W-GM 20ms QBE/C0 = 1.0128x)
  sundance_upstream_solved: 1527  # 654 SAT + 873 UNSAT
  sun_qbe_beat_upstream: 2275     # instances solved certified by sun_qbe_x64 that upstream missed
  upstream_solved_missed: 419     # 1,108/1,527 common solved; strictly post-R64 PROB.ASSERTS-clean
  upstream_solved_missed_by_pillar:
    UFDTLIA: 64                   # 35/99 PROB.ASSERTS-clean certified UNSAT (down from 99 missed)
    QF_LIA_UFIDL_IDL_UFLIA: 276   # QF_LIA(108) + QF_UFIDL(72) + QF_UFLIA(67) + QF_IDL(29) [167 solve UNSAT in so, fail-closed post-R64]
    QF_UF: 36                     # down from 106 (-70, -66.0%) after SUN-FID-1c
    other: 43                     # QF_BOOL(12) + AUFLIA(9) + QF_NIA(8) + UFLIA(8) + QF_AUFLIA(4) + LIA(2)
  certified_overhead_unsat_qbe: 1.3717   # (se+chk_qbe)/so over 1,679 UNSAT (gm 1.362x; 1.2480x excl. 3 outliers)
  certified_overhead_unsat_c0: 1.3395    # (se+chk_c0)/so over 1,679 UNSAT (gm 1.308x)
  certified_overhead_all_solved: 1.2740  # (se+chk_qbe)/so over all 3,383 solved (1.2540x on sun_c0_x64)
  chk_qbe_vs_c0_ratio: 1.4866            # 8,587.0 / 5,776.4 ms (1.1023x excl. 2 QF_UFBV bv_pouring.2 subArt outliers)
hard_gates:
  verdict_contradictions: 0          # SAT vs UNSAT against sundance_upstream / z3 / cvc5 / bitwuzla (0/60,000 + 0/10,000 certified)
  cert_check_failed: 0               # UNSAT emitted by solve-emit failing cpc_check_sundance_core_bytes (0/1,679 qbe, 0/1,679 c0)
  standalone_checker_failures: 0     # dual-check sun_chk_qbe & sun_chk_c0 check_rc=1 on 1,679/1,679 UNSAT
  accepted_false_sat: 0              # 0 accepted FALSE-SAT (53 raw-SAT models fail-closed by check-model, incl. 4 QF + 48 Quant)
  solve_only_vs_emit_anomalies: 0    # target 0 (15 QF_BOOL/QF_BV/QF_ABV where KissatLrat solve-emit is 2.0-7.1x faster than solve-only; 0 LIRA/CDCLT)
  chk_qbe_vs_c0_ratio_max: 1.05      # target <= 1.05 (currently 1.4866x overall / 1.1023x excl. 2 bv_pouring.2 subArt outliers)
  total_cert_over_so_max: 1.20       # target <= 1.20 (currently 1.3717x UNSAT / 1.2740x all-solved / 1.2480x excl. 3 outliers)
  upstream_solved_missed_max: 419    # ratchet trail: 511 (cfdae29e3) -> 471 -> 417 -> 398 (pre-R64 est.) -> 419 (9cc1c2e37 post-R64 DevRez verified) -> 240 -> 150 -> 0
```

### 5B. Per-Deviation Upstream-Parity Tracking Table (`9cc1c2e37`, `419` Post-R64 `OPEN` + `PERMANENT_POLICY`)

Every remaining cluster where `sun_qbe_x64` differs from `sundance_upstream` on `strat10k` at
`9cc1c2e37` (strictly `PROB.ASSERTS`-clean post-Audit R64) is tracked below. Active `OPEN` +
`PERMANENT_POLICY` buckets sum to **`419 / 419`** with exact per-`raw_logic` reconciliation
(matching Rule 5C.2): `QF_LIA` (`108`), `QF_UFIDL` (`72`), `QF_UFLIA` (`67`), `UFDTLIA` (`64`),
`QF_UF` (`36`), `QF_IDL` (`29`), `QF_BOOL` (`12`), `AUFLIA` (`9`), `QF_NIA` (`8`), `UFLIA` (`8`),
`QF_AUFLIA` (`4`), `LIA` (`2`).

| `dev_id` | `category` | `raw_logic` | `count` | `sentinel_ids` | `code_anchor` | `owner_pr` | `status` |
| :--- | :--- | :--- | ---: | :--- | :--- | :--- | :--- |
| `SD-001` | `INTENTIONAL_FAILCLOSE` | `QF_UF`, `QF_LIA` | `2` | `local_diag_run_inc_uf_q0` (`1` `QF_UF`), `local_diag_run_inc_lira_q0` (`1` `QF_LIA`) | `Src/Driver.lean`, `Src/LiraSmt2.lean`, `stage_sundance_static.py` (single-shot `q_enc == 0 && n_check_sats > 1` fail-closes to `unknown`; `--query Q` preserves incremental queries) | `SUN-PERF-1` | `PERMANENT_POLICY` |
| `SD-002` | `PERF_GAP` | `QF_AUFLIA`, `QF_UFLRA` (+11 logics) | `185` | `swap_t3_pp_nf_ai_00010_007`, `pb_real_40_80_60_86` (`0` LIRA/CDCLT `so/se` anomalies at `9cc1c2e37`) | `stage_sundance_static.py`, `run_multilane_bench.py`, `Src/LiraSmt2.lean` (`ENG_CDCLT` `cap_t` parity + `ENG_LIRA` `cpcp_mode=2`) | `SUN-PERF-1` | `CLOSED` |
| `SD-003a` | `MISSING_THEORY` | `UFDTLIA` | `35` | `20241211-verus/*` (`35/99` genuinely `PROB.ASSERTS`-clean certified UNSAT at `9cc1c2e37`, `check_rc=1`, `0` `cert_check_failed`; `19` of earlier `54/99` fail-closed post-R64) | `Src/Driver.lean`, `Src/NopCombineBase.lean`, `Src/NopCombine.lean` (`THEORY_DT` + certified `0x00D0..0x00D8` DT rules, `DTMD` models, VSIDS heap) | `SUN-FID-1a` / `R64` | `CLOSED` |
| `SD-003b` | `EMITTER_GAP` | `UFDTLIA` | `64` | `20241211-verus/*` (`64/99` fail-closed `unknown`: `64/64` have `>= 2^64` bignums, `55/64` `ITE`, `8/64` `> 64` DT decls `max=145`, `19` newly fail-closed after R64 removed `arena_add_assert`) | `Cpc/CheckCore/Src/{Header,ValidateExt,SubCcLfk,Rules}.lean`, `Src/NopCombine.lean` | `SUN-FID-2` | `OPEN` |
| `SD-004` | `EMITTER_GAP` | `QF_UF` | `16` | `QG`/`SEQ`/`Goel` `cert_check_failed` (`0` at `9cc1c2e37`) | `Src/CdclT.lean` (`0x0040` `cnfAndPos` `n_prem=1` fixed in `953101510`) | `SUN-FID-1a` | `CLOSED` |
| `SD-005` | `MISSING_THEORY` | `QF_UF` | `22` | `2018-Goel-hwbench` (`20` `ite+distinct>=3`: `13` UNSAT + `7` SAT) + `2` `NEQ` (`distinct>=3+arity>2`) *(slashed from `48 -> 22` in `SUN-FID-1c`)* | `Src/CdclT.lean`, `Src/CdclTBase.lean`, `Cpc/CheckCore/Src/Rules.lean` (missing verified CheckCore rules for non-Bool `OP_ITE` & `>=3`-arg `OP_DISTINCT`) | `SUN-FID-2` | `OPEN` |
| `SD-006` | `SOLVER_BUG` | `QF_UF` | `7` | `eq_diamond12` (`27ms`), `SEQ015_size3` (`21ms`), `NEQ023_size4`, `PEQ012_size3` (`0/7` missed at `9cc1c2e37`) | `Src/CdclT.lean`, `Src/CdclTBase.lean` (binary VSIDS max-heap + Luby restarts + `STEP_SUB_ART`/`STEP_SUB_CC`/`PUSH`/`POP` in `07b3a9225`) | `SUN-FID-1c` | `CLOSED` |
| `SD-007` | `EMITTER_GAP` | `QF_UF` | `3` | `z3.1184147`, `z3.1184163`, `z3.1184131` (`TypeSafe`) | `Src/ProofForest.lean`, `Cpc/CheckCore/Src/SubCcLfk.lean` (UF `arity > 2` in `CC01`) | `SUN-FID-2` | `OPEN` |
| `SD-008` | `SEARCH_CAP` | `QF_UF` | `9` | `micro_egraph_chain`, `micro_egraph_diamond`, `2018-Goel-hwbench` (`5` SAT), `PEQ`, `QG` (`9/9` pass certified at `work_mb=512`) | `bench/sundance/remote_sundance_runner.c:2347` (default `work_mb=64` arena cap) | `SUN-PERF-4` | `OPEN` |
| `SD-009` | `PERF_GAP` | `QF_UF` | `1` | `QG-classification` (`1` remaining SAT timeout; `pgm_protocol`/`firewire_tree` slashed from `25 -> 1` in `SUN-FID-1c`) | `Src/CdclT.lean` (remaining search cap on hard `QG-classification` SAT) | `SUN-FID-2` | `OPEN` |
| `SD-010` | `EMITTER_GAP` | `QF_UFLIA` | `23` | `bao1x` / `sundance_no` `RC-2` `cert_check_failed` (`0` cert failures at `9cc1c2e37`; post-R64 trichotomy fail-close tracked in `SD-029a`) | `Src/FarkasEmit.lean`, `Src/LiraSmt2.lean` (fixed in `7fd7c049e` / `d6e7ef20a`) | `SUN-FID-1a` | `CLOSED` |
| `SD-011` | `EMITTER_GAP` | `QF_UFLIA` | `10` | `mathsat` `hash_uns_*` (`10` UNSAT `solve-only=UNSAT`, fail-closed on arith `ITE`/`distinct>=3`/UF `arity > 2`) | `Src/LiraSmt2Base.lean`, `Src/LiraSmt2.lean`, `Cpc/CheckCore/Src/Rules.lean` | `SUN-FID-2` | `OPEN` |
| `SD-012` | `PERF_GAP` | `QF_UFLIA` | `5` | `mathsat` (`3`), `Certora` (`2`) *(slashed from `10 -> 5` by `SUN-FID-1e`/`1f`)* | `Src/LiraSmt2.lean` (restarts + `O(n_apps^2 * n_ack)` `ack_pairs` dedup scan) | `SUN-FID-2` | `OPEN` |
| `SD-029a` | `EMITTER_GAP` | `QF_UFLIA` | `52` | `heldout_smt_qf_uflia` (`12`), `bao1x_keyslot_acl_uflia` (`12`), `sundance_no_uflia_split` (`11`), `framecalc_uf_memframe` (`10`), `fuzz_no_nonconvex_lia_split` (`7`) — `52/52` solve UNSAT in `solve-only` (`0-3 ms`)! | `Src/LiraSmt2.lean`, `Cpc/CheckCore/Src/Rules.lean` (post-Audit R64 `PROB.ASSERTS` lockdown removed `arena_add_assert`; missing verified `CheckCoreExt` arithmetic trichotomy rule `(= a b) \/ (< a b) \/ (> a b)`) | `SUN-FID-2` | `OPEN` |
| `SD-013` | `SEARCH_CAP` | `QF_LIA` | `13` | `20220307-SMPT` (`6`), `pb2010` (`3`), `2019-ezsmt` (`1`), `CAV_2009` (`1`), `2` `so=SOLVED` (`13/13` pass certified at `work_mb=512`) | `bench/sundance/remote_sundance_runner.c:1633,2347` (`work_mb=64` / `out_mb=16` cap) | `SUN-PERF-4` | `OPEN` |
| `SD-014` | `EMITTER_GAP` | `QF_LIA` | `69` | `cpc_grind_goals` (`20`), `cpc_tactic_accepted` (`9`), `2019-ezsmt` (`7`), `CIRC` (`6`), `cpc_scale_scopes` (`5`), `calypto` (`4`), `cpc_scale_chain` (`3`), `rings_preprocessed` (`3`), `heldout_wp_qf_lia` (`3`), `local_r1` (`2`), `7` other (`69/69` solve in `solve-only`; `48` trichotomy, `21` arith `ITE`, `15` `div`/`mod`/`abs`, `3` `>= 2^52` bignum) | `Src/LiraSmt2.lean`, `Src/LiraSmt2Base.lean`, `Cpc/CheckCore/Src/Rules.lean` (post-Audit R64 fail-closed on missing verified trichotomy / `ITE` / `div`/`mod`/`abs` / `>= 2^52` bignum rules) | `SUN-FID-2` | `OPEN` |
| `SD-015` | `SEARCH_CAP` | `QF_LIA` | `10` | `framecalc_align_divmod` (`3`), `cut_lemmas` (`2`), `tightrhombus-*` (`2`), `cpc_mutations`/`cpc_scale_chain`/`CIRC` (`3`) | `Src/LiraBb.lean`, `Src/LiraSmt2Base.lean` (Gomory/Hermite/GCD cuts + `div`/`mod` linearization) | `SUN-FID-2` | `OPEN` |
| `SD-016` | `PERF_GAP` | `QF_LIA` | `15` | `convert` (`4`), `2019-cmodelsdiff` (`2`), `Dartagnan` (`1`), `slacks` (`1`), `7` other *(slashed from `30 -> 15` by `SUN-FID-1e`/`1f`)* | `Src/LiraSmt2.lean`, `Src/LraSimplex.lean` (restarts, clause DB reduction, `BigRat` overhead) | `SUN-FID-2` | `OPEN` |
| `SD-017` | `EMITTER_GAP` | `QF_UFIDL` | `22` | `UCLID-pred` (`7`), `pete2` (`5`: `c8b_s`, `c9n_s`), `TwoSquares` (`4`), `RDS` (`3`: `set_union5`), `mathsat` (`2`), `uclid` (`1`) — `22/22` solve in `solve-only` (`18` `ITE`, `17` trichotomy)! | `Src/LiraSmt2Base.lean`, `Src/LiraSmt2.lean`, `Cpc/CheckCore/Src/Rules.lean` (post-R64 fail-closed on `ITE` / trichotomy / UF `arity > 2`) | `SUN-FID-2` | `OPEN` |
| `SD-018` | `PERF_GAP` | `QF_UFIDL` | `50` | `20210312-Bouvier` `vlsat3_l*` (`39`: `35` `so=unknown` + `4` `timeout`, `22K-217K` nodes, `1` UF sym), `RDS` `sorted_list_insert_noalloc*` (`6`), `5` other | `Src/LiraSmt2.lean` (`O(n_apps^2 * n_ack)` Ackermann dedup scan, no restarts, no `i64` Bellman-Ford IDL fast-path, large-DAG search cap) | `SUN-FID-2` | `OPEN` |
| `SD-019` | `EMITTER_GAP` | `QF_IDL` | `1` | `maze-generation` (`cert_check_failed` fixed in `953101510`) | `Src/KissatBridgeBase.lean` | `SUN-FID-1a` | `CLOSED` |
| `SD-020` | `SEARCH_CAP` | `QF_IDL` | `5` | `parity` + `4` `so=SOLVED` (`5/5` pass certified at `work_mb=512`) | `bench/sundance/remote_sundance_runner.c:2347` (`work_mb=64` cap) | `SUN-PERF-4` | `OPEN` |
| `SD-021` | `EMITTER_GAP` | `QF_IDL` | `15` | `queens_bench` (`5`), `qlock` (`4`), `job_shop` (`3`), `check` (`2`: `bignum_idl1`, `int_incompleteness1`), `1` other (`15/15` solve in `solve-only`; trichotomy/`ITE`/`>= 2^52` bignum; `cache_neg.1step` & `inf-bakery-mutex-16` now PASS certified!) | `Src/LiraSmt2.lean`, `Cpc/CheckCore/Src/Rules.lean` (post-R64 trichotomy / `ITE` / bignum fail-close) | `SUN-FID-2` | `OPEN` |
| `SD-022` | `PERF_GAP` | `QF_IDL` | `9` | `20210312-Bouvier` `vlsat3_i*` (`5`), `parity` `*.300.graph` (`3`), `Averest` `SelectionSort` (`1`) *(slashed from `23 -> 9`; `CELAR*` now PASS certified!)* | `Src/LiraSmt2.lean` (restarts + `i64` Bellman-Ford IDL fast-path) | `SUN-FID-2` | `OPEN` |
| `SD-023a` | `PERF_GAP` | `QF_BOOL` | `11` | `hgen_05199`, `clustered-random_02475`, `coloring_00375`, `pigeon-hole_00611`, `xorsat_00870`, `sgen_01330`, `mutilated-chessboard_09915`, `graph-coloring_17997`, `curated-hard24-extra_75736` (`SUN-PERF-3`) | `Src/KissatLrat.lean`, `Src/KissatBridge.lean` (single-pass streaming CDCL+LRAT) | `SUN-PERF-3` | `CLOSED` |
| `SD-023b` | `PERF_GAP` | `QF_BOOL` | `7` | `bounded-model-checking_{03615,03744}`, `random-graph-xorsat_00938`, `agile_08939`, `2d-strip-packing`, `sudoku-php`, `random` (`5` `timeout_emit` + `2` `work_mb=64` solved at `512MB`) | `Src/KissatLrat.lean` (large-BMC proof-buffer cap + hard XOR-SAT emit time) | `SUN-PERF-4` | `OPEN` |
| `SD-024a` | `SEARCH_CAP` | `QF_BOOL` | `8` | `clustered-random_{02470,02488}`, `pigeon-hole_00560`, `automata-synchronization_01370`, `belpyramid-puzzle_15770`, `stable-semantics_17878`, `cryptography_19424` | `Src/KissatLrat.lean` (`LRAT_DEFAULT_CONFLS = 2,000,000` single-pass solver) | `SUN-PERF-3` | `CLOSED` |
| `SD-024b` | `SEARCH_CAP` | `QF_BOOL` | `5` | `hgen_{13360,13361}`, `clustered-random_02498`, `random-graph-xorsat_00865`, `gbd_untracked_hgen` | `Src/KissatLrat.lean` (hard XOR-SAT / random SAT needing Gaussian/walk inprocessing) | `SUN-FID-2` | `OPEN` |
| `SD-025` | `EMITTER_GAP` | `UFLIA` | `8` | `boogie` (`5`), `simplify` (`1`), `sledgehammer` (`1`), `spec_sharp` (`1`) *(slashed from `18 -> 8`, `0` cert failures!)* | `Src/NopCombine.lean` (E-matching/Skolem + post-R64 fail-closed rules) | `SUN-FID-2` | `OPEN` |
| `SD-026` | `MISSING_THEORY` | `QF_NIA` | `8` | `cpc_probe` `idm-*` (`7`) + `cpc_tactic_largest` (`1`) (linear const-divisor `div`/`mod`) | `Src/Parser.lean` (`UNSUP_NONLINEAR` set on `QF_NIA` linear const-divisor `div`/`mod`) | `SUN-FID-2` | `OPEN` |
| `SD-027` | `EMITTER_GAP` | `AUFLIA` | `9` | `20170829-Rodin` (`9` UNSAT `unknown`; `0` cert failures!) | `Src/NopCombine.lean` (quant/array E-matching/Skolem + trichotomy) | `SUN-FID-2` | `OPEN` |
| `SD-029c` | `EMITTER_GAP` | `QF_AUFLIA` | `4` | `20170829-Rodin` (`4/4` solve UNSAT in `solve-only` in `0 ms`, fail-closed post-R64 on trichotomy) | `Src/NopCombine.lean`, `Cpc/CheckCore/Src/Rules.lean` (post-R64 trichotomy rule gap) | `SUN-FID-2` | `OPEN` |
| `SD-028` | `MISSING_THEORY` | `LIA` | `2` | `repo_cpc_grind_goals_g032`, `ARI572_1` | `Src/NopCombine.lean` (missing Skolemization of top-level `not (forall ...)` / `exists`) | `SUN-FID-2` | `OPEN` |

### 5C. Automated Ratchet Rule

On every DevRez `strat10k` run (`results.jsonl`), the upstream-parity ratchet enforces:
1. Zero regression on any hard gate (`verdict_contradictions == 0`, `cert_check_failed == 0`,
   `standalone_checker_failures == 0`, `accepted_false_sat == 0`, `chk_qbe / chk_c0`,
   `total_certified / solve_only`).
2. For every `raw_logic`, `upstream_solved_missed` MUST NOT exceed the sum of `OPEN` + `IN_FLIGHT`
   + `PERMANENT_POLICY` counts in Section 5B for that logic (no silent regressions).
3. Every `CLOSED` entry's `sentinel_ids` must return the exact expected certified verdict within
   `2.0x` of `sundance_upstream` (and every `PERMANENT_POLICY` entry must return fail-closed
   `unknown` in single-shot mode while preserving explicit `--query Q` execution).

---

### 5D. Post-Landing `strat10k` DevRez Certified Sweep (`9cc1c2e37`, `2026-12-11`)

Authoritative full `strat10k` (`10,000` SMT-LIB2 instances across all `41` logics, `@ 10.0 s`)
measurement after landing `SUN-FID-1d` (`aad4e38b0`), Audit R64 `PROB.ASSERTS` lockdown
(`8eb42fb15`), `SUN-FID-1e-simplex` (`96dbfb5bd`), Audit R66 `FarkasEmit` bounds (`99806918a`),
`SUN-FID-1f` (`cc7a48183`), `SUN-FID-1c` (`07b3a9225`), and `fix/r72-sundance-oom-cleanup`
(`35fbdcb30`):

- **Commit & Hardware:** `9cc1c2e37` on DevRez **AMD EPYC 9B45** (`Zen 5`, `tjbp32.prod.google.com`, `128` cores/socket, `2` sockets, `clang 23.1.3 -O3`, `0` `PT_INTERP` static ELF64 binaries verified; DevRez lease `2026-12-10_16:32:24-andreser-10943290938162681437` released cleanly with `POST_AUDIT matched=0`).
- **Commands Executed:**
  1. **Build & stage:** `scripts/beam_bounded.sh stop || true`, `scripts/build_bounded.sh -j 12 -m 16G -t 1200 --wfail ...`, and `scripts/perf/stage_sundance_static.py --arch x86_64 --tier smoke --skip-build --jobs 12 --external-dir ~/.cache/lean-qbe/sundance_archive/ref_solvers --out-dir $SCRATCH/bundle_x64` *(note: an out-of-tree scratch wrapper patched only the unused-on-x64 `lowerPopcnt64Expr` match template in memory to add the 3 new `Expr.{roAddr,callTable,stackalloc}` arms post-`SA-1`/`RO-1`/`IC-1` without modifying repo `.py`/`.lean` files).*
  2. **DevRez 6-lane 4-stage + dual-check sweep (`60,000` tasks, `1,067.5 s`):**
     ```bash
     bash bench/sundance/run_devrez.sh --tier strat10k --arch x86_64 \
       --bundle-dir "$SCRATCH/bundle_x64" --full-4stage --dual-check \
       --timeout 10 --duration 1h --out-dir "$SCRATCH/devrez_strat10k"
     ```
  3. **Full `10,000`-instance single-call `--mode certified` (`sundance_solve_and_check`) + `--mode solve-only` audit (`1,286.3 s`):** verified `0` contradictions, `0` `SUND_FLAG_CERT_FAILCLOSE`, `1,633/1,633` UNSAT with `check_rc=1`, `1,625/1,625` SAT with `model_ok=1` *(the `-125` solved delta vs DevRez `3,383` comes solely from single-call `sundance_solve_and_check` carving `scpr_buf` inside `work_mb=64` rather than separate `out_mb` plus local `nice 19` timeouts)*.
- **Zero-Tolerance Soundness Audit (`60,000` DevRez tasks + `10,000` `certified`-mode runs):**
  - **`0` cert failures** (`cert_check_failed = 0`, `subart_failclosed = 0`, `missing_emitted_cert = 0`, `SUND_FLAG_CERT_FAILCLOSE = 0`).
  - **`0` standalone checker failures** (`1,679/1,679` UNSAT proofs accepted `check_rc = 1` by BOTH `sun_chk_qbe` AND `sun_chk_c0` on both `sun_qbe_x64` and `sun_c0_x64`).
  - **`0` accepted FALSE-SAT** (`1,704/1,704` SAT models on `sun_qbe_x64` and `1,708/1,708` on `sun_c0_x64` passed `sundance_validate_model_bytes == 1`; `53` raw-SAT models were caught and fail-closed by `check-model`: `48` quantified `UF`/`UFDT`/`AUFLIA` finite-ground models + `5` quantifier-free cases including `4` real solver-internal raw-SAT bugs on `z3/cvc5=unsat`: `NEQ016_size6`, `PEQ011_size7`, `PEQ019_size7` in `ENG_CDCLT` and `swap_t3_pp_sf_ai_00005_004.cvc` in `ENG_NOP`, plus `array_incompleteness1` in `solve-only`).
  - **`0` contradictions** across all `6` lanes (`sun_qbe_x64`, `sun_c0_x64`, `sundance_upstream`, `z3`, `cvc5`, `bitwuzla`), **`0` `expected_status` mismatches**, **`0` OOMs**, **`0` crashes/errors** (`err = 0`, `integrity_failures = 0`).

#### Multi-Lane `strat10k` Overall Summary (`N = 10,000 @ 10.0 s`, `AMD EPYC 9B45` Zen 5)

| Lane | Solved / 10,000 (%) | SAT | UNSAT | UNK | TO | PAR-2 (s) | Common vs `sun_c0_x64` | `W-GM` (20ms) | `W-AM` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`sun_qbe_x64`** | **`3,383`** (`33.8%`) | `1,704` | **`1,679`** | `5,888` | `729` | `13.2680` | `3,383` | `1.0128x` | `1.1368x` |
| **`sun_c0_x64`** | **`3,387`** (`33.9%`) | `1,708` | **`1,679`** | `5,913` | `700` | `13.2592` | `3,387` | `1.0000x` | `1.0000x` |
| `sundance_upstream` | `1,527` (`15.3%`) | `654` | `873` | `7,452` | `1,021` | `17.0559` | `1,108` | `1.9170x` | `5.3497x` |
| `bitwuzla` | `2,204` (`22.0%`) | `954` | `1,250` | `7,233` | `563` | `15.6939` | `1,026` | `1.1233x` | `1.9796x` |
| `cvc5` | `6,576` (`65.8%`) | `2,639` | `3,937` | `1,240` | `2,184` | `7.2064` | `3,217` | `1.1854x` | `1.6495x` |
| `z3` | `7,423` (`74.2%`) | `3,277` | `4,146` | `351` | `2,226` | `5.4395` | `3,258` | `0.9686x` | `0.9272x` |

#### Complete Per-Theory (`raw_logic`) Breakdown (`35` Active Logics + `6` Unsupported = `10,000`)

*Note: Six unsupported logics (`822` instances: `BV` `390`, `ABV` `194`, `UFBV` `178`, `QF_UFBVDT` `58`, `QF_SLIA` `1`, `AUFBVFPDTNIRA` `1`) have `0` solves on both `sun_qbe_x64` and `sundance_upstream`.*

| `raw_logic` | `N` | `UP` | `QBE` | `C0` | `MISS` | `BEAT` | `QBE SAT` | `QBE UNSAT` | UNSAT `so_ms` | UNSAT `(se+chk_q)` | `(se+chk)/so` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `QF_BV` | `633` | `1` | `420` | `420` | `0` | `419` | `117` | `303` | `7,272.8` | `15,374.4` | `2.114x` |
| `QF_BOOL` | `428` | `288` | `286` | `286` | `12` | `10` | `144` | `142` | `14,028.6` | `20,131.2` | `1.435x` |
| `QF_LIA` | `538` | `312` | `220` | `220` | `108` | `16` | `95` | `125` | `6,414.2` | `6,728.8` | `1.049x` |
| `QF_UF` | `368` | `221` | `218` | `218` | `36` | `33` | `130` | `88` | `9,242.4` | `13,448.2` | `1.455x` |
| `QF_IDL` | `415` | `199` | `201` | `201` | `29` | `31` | `99` | `102` | `26,511.5` | `30,889.4` | `1.165x` |
| `QF_UFLRA` | `294` | `1` | `197` | `198` | `0` | `196` | `147` | `50` | `1,844.7` | `3,744.0` | `2.030x` |
| `QF_DT` | `405` | `0` | `184` | `184` | `0` | `184` | `121` | `63` | `59.9` | `71.3` | `1.191x` |
| `QF_LRA` | `423` | `0` | `178` | `181` | `0` | `178` | `111` | `67` | `2,270.2` | `2,614.4` | `1.152x` |
| `QF_RDL` | `294` | `0` | `151` | `151` | `0` | `151` | `84` | `67` | `12,785.5` | `14,414.2` | `1.127x` |
| `QF_ABV` | `407` | `0` | `150` | `150` | `0` | `150` | `81` | `69` | `1,855.7` | `2,117.6` | `1.141x` |
| `QF_AX` | `186` | `0` | `140` | `140` | `0` | `140` | `61` | `79` | `308.7` | `368.9` | `1.195x` |
| `QF_AUFLIA` | `182` | `36` | `127` | `127` | `4` | `95` | `71` | `56` | `576.1` | `644.8` | `1.119x` |
| `QF_UFDTLIRA` | `133` | `0` | `124` | `124` | `0` | `124` | `69` | `55` | `37.3` | `99.6` | `2.666x` |
| `QF_UFBV` | `386` | `0` | `118` | `118` | `0` | `118` | `69` | `49` | `1,106.3` | `5,616.5` | `5.077x` |
| `QF_LIRA` | `119` | `0` | `111` | `111` | `0` | `111` | `55` | `56` | `25.9` | `26.6` | `1.025x` |
| `QF_UFLIA` | `275` | `147` | `100` | `100` | `67` | `20` | `85` | `15` | `7.4` | `7.2` | `0.971x` |
| `QF_UFIDL` | `292` | `144` | `79` | `79` | `72` | `7` | `70` | `9` | `4.1` | `4.5` | `1.095x` |
| `QF_AUFBV` | `125` | `0` | `66` | `66` | `0` | `66` | `31` | `35` | `430.6` | `613.2` | `1.424x` |
| `UF` | `345` | `0` | `54` | `54` | `0` | `54` | `20` | `34` | `1,547.9` | `1,597.9` | `1.032x` |
| `UFLIA` | `288` | `43` | `43` | `43` | `8` | `8` | `0` | `43` | `122.9` | `173.1` | `1.409x` |
| `LRA` | `401` | `0` | `38` | `38` | `0` | `38` | `0` | `38` | `30.6` | `68.2` | `2.229x` |
| `UFDTLIA` | `217` | `99` | `35` | `35` | `64` | `0` | `0` | `35` | `226.4` | `273.9` | `1.210x` |
| `AUFLIA` | `349` | `26` | `34` | `34` | `9` | `17` | `16` | `18` | `15.0` | `33.6` | `2.241x` |
| `UFIDL` | `65` | `0` | `17` | `17` | `0` | `17` | `0` | `17` | `14.6` | `32.8` | `2.243x` |
| `QF_ALIA` | `164` | `0` | `15` | `15` | `0` | `15` | `1` | `14` | `91.3` | `112.7` | `1.235x` |
| `QF_UFDT` | `123` | `0` | `14` | `14` | `0` | `14` | `12` | `2` | `1.9` | `1.7` | `0.875x` |
| `QF_UFLIRA` | `25` | `0` | `13` | `13` | `0` | `13` | `13` | `0` | `0.0` | `0.0` | `-` |
| `AUFLIRA` | `310` | `0` | `10` | `10` | `0` | `10` | `0` | `10` | `7.5` | `17.6` | `2.363x` |
| `UFDT` | `233` | `0` | `10` | `10` | `0` | `10` | `0` | `10` | `371.3` | `375.1` | `1.010x` |
| `LIA` | `212` | `2` | `9` | `9` | `2` | `9` | `0` | `9` | `6.0` | `15.9` | `2.645x` |
| `UFDTLIRA` | `202` | `0` | `8` | `8` | `0` | `8` | `0` | `8` | `7.0` | `16.6` | `2.365x` |
| `UFLRA` | `15` | `0` | `8` | `8` | `0` | `8` | `0` | `8` | `5.9` | `14.3` | `2.420x` |
| `ALIA` | `250` | `0` | `4` | `4` | `0` | `4` | `1` | `3` | `2.5` | `5.3` | `2.141x` |
| `QF_UFDTLIA` | `64` | `0` | `1` | `1` | `0` | `1` | `1` | `0` | `0.0` | `0.0` | `-` |
| `QF_NIA` | `12` | `8` | `0` | `0` | `8` | `0` | `0` | `0` | `0.0` | `0.0` | `-` |
| **6 Unsup. Logics** | `822` | `0` | `0` | `0` | `0` | `0` | `0` | `0` | `0.0` | `0.0` | `-` |
| **TOTAL (`41` Logics)** | **`10,000`** | **`1,527`** | **`3,383`** | **`3,387`** | **`419`** | **`2,275`** | **`1,704`** | **`1,679`** | **`87,232.6`** | **`119,653.4`** | **`1.372x`** |

#### 4-Stage Certified Overhead & Checker Diagnostics (`1,679` Certified UNSAT / `3,383` Total Solved)

- **Certified UNSAT (`N = 1,679`):** `sum(so) = 87,232.64 ms` (`median 1.568 ms`), `sum(se) = 111,066.33 ms` (`se/so = 1.2732x`, `+27.3%`), `sum(chk_qbe) = 8,587.02 ms` (`+9.8%` vs `so`, `7.2%` of total certified, `73.93 MB/s`), `sum(chk_c0) = 5,776.41 ms` (`+6.6%` vs `so`, `4.9%` of total certified, `109.90 MB/s`).
  - **`(se+chk_qbe)/so = 1.3717x`** (`geomean 1.362x`), **`(se+chk_c0)/so = 1.3395x`** (`geomean 1.308x`).
  - **All `3,383` Certified Solved (`1,704` SAT + `1,679` UNSAT):** `sum(so) = 340,236.90 ms`, `sum(se) = 424,866.06 ms`, `sum(se+chk_qbe) = 433,453.08 ms` -> **`(se+chk_qbe)/so = 1.2740x`** (`sun_c0_x64`: **`1.2540x`**).
- **Outlier Localization (3 certificates dominate the overhead gap):**
  1. **`chk_qbe / chk_c0 = 1.4866x` (`8,587.0 ms` vs `5,776.4 ms`):** just `2` `QF_UFBV` `subArt` certificates (`bv_pouring.2.prop1_ab_reg_max` × 2: `1,968.7 vs 770.0 ms` and `1,942.9 vs 765.0 ms`, `2.55x`) account for **`85.5%` (`2,376.6 / 2,810.6 ms`)** of the entire `chk_qbe - chk_c0` delta. Across the other `1,677` certificates, `chk_qbe / chk_c0 = 1.1023x` (`1.007x` `QF_LRA`, `1.020x` `QF_LIA`, `1.028x` `QF_IDL`, `1.031x` `QF_BV`).
  2. **`se / so = 1.2732x`:** `1` single `QF_BV` instance (`soft_float_4_true.c.cil.c.17`: `so = 448.7 ms`, `se = 7,140.2 ms`, `144.3 MB` cert) accounts for **`28.1%` (`+6,691.5 / +23,833.7 ms`)** of the global emission delta. Excluding all `3` outliers (`N = 1,676`), `se/so = 1.1983x`, **`(se+chk_qbe)/so = 1.2480x`**, and `(se+chk_c0)/so = 1.2431x`.
  3. **`so > 100 ms & so/se > 2.0x` (`15` cases):** `100%` (`7` `QF_BOOL`, `7` `QF_BV`, `1` `QF_ABV`) are instances where `SUN-PERF-3`'s single-pass `KissatLrat` in `solve-emit` is `2.0x–7.1x` faster than `kissat_solve_bytes`/`bv_solve_bytes` in `solve-only` (`0` LIRA/CDCLT anomalies).

---

### 5E. Top 3 Highest-Leverage Next Ratchet Targets (`419 -> < 150`)

Empirical classification of all `419` upstream-missed instances (plus all `426` global `strat10k`
`solve-only = UNSAT` instances that currently fail closed in `solve-emit`) ranks the next three
highest-ROI milestones:

1. **Rank #1 — Verified `CheckCoreExt` Rule Pack (`QF_UF` & LIRA Rules: Arithmetic Trichotomy, Non-Bool `ITE`, `>=3`-Arg `DISTINCT`, Arity `> 2` UF Congruence) — `~170–195` upstream-missed unlocks (`+380+` global `strat10k` certified UNSATs):**
   - **`177 / 419` (`42.2%`)** of upstream-missed instances (and **`426`** instances globally across `strat10k`!) *already solve UNSAT in `solve-only`* and fail closed solely because Audit R64 outlawed solver `arena_add_assert` injection without yet adding the corresponding verified `CheckCoreExt` proof rules:
     - **Arithmetic trichotomy (`(= a b) \/ (< a b) \/ (> a b)`):** **`81`** immediate pure wins (`QF_LIA`, `QF_UFLIA`, `QF_IDL`, `QF_AUFLIA` `Rodin`) plus unlocks **`48`** combined instances (`129` touched).
     - **`QF_UF` & LIRA `ITE` / `>=3`-arg `DISTINCT` / `arity > 2` UF congruence:** closes **`25 / 36`** remaining `QF_UF` misses (`20` `2018-Goel-hwbench` `ite+distinct>=3`, `3` `TypeSafe` `arity > 2`, `2` `NEQ` `distinct>=3+arity>2`) plus **`60`** `QF_LIA`/`QF_UFLIA`/`QF_UFIDL` `ITE`/`DISTINCT`/`arity > 2` misses (`~85` total).
   - Companion soundness hygiene: fix the `4` raw-SAT solver bugs (`NEQ016_size6`, `PEQ011_size7`, `PEQ019_size7` in `ENG_CDCLT`; `swap_t3_pp_sf_ai_00005_004.cvc` in `ENG_NOP`) currently caught by `sundance_validate_model_bytes`.
2. **Rank #2 — `BigNum` (`>= 2^64` `LFK1` + Euclidean `gcd`/`div`/`mod`) & `UFDTLIA` `NopCombine` Parity — `~87` upstream-missed unlocks:**
   - **`UFDTLIA` (`64` missed `20241211-verus`):** `64/64` contain `>= 2^64` integer literals (`BigNum` `LFK1`), `55/64` use `ITE`, `8/64` exceed `CPC_MAX_DT_DECLS = 64` (`max = 145`), and `~22` require nested-quant/Skolem support.
   - **Euclidean `div`/`mod`/`abs` + `BigNum` `>= 2^52` + `QF_NIA` const-divisor `div`/`mod` (`SD-026`):** **`15`** `QF_LIA` (`framecalc_align_divmod`, `heldout_wp_qf_lia`, `cpc_*`) + **`8`** `QF_NIA` (`cpc_probe` `idm-*`) + **`4`** `>= 2^52` `QF_LIA`/`QF_IDL` (`bignum_idl1`, `g064`) = **`27`** wins once verified in `CheckCoreExt` + `Parser.lean`.
3. **Rank #3 — `LIRA` / `QF_UFIDL` Cuts, Large-DAG Scaling & Adaptive `work_mb` — `~85–105` upstream-missed unlocks (+ overhead gate closure):**
   - **Large-DAG `QF_UFIDL`/`QF_IDL` scaling (`52` missed):** `39` `20210312-Bouvier` `vlsat3_l*` (`22K–217K` nodes, `1` UF sym, `35` `so=unknown` + `4` `timeout`) + `6` `RDS` `sorted_list_insert_noalloc*` + `4` `QF_IDL` `Bouvier` + `3` `parity` — eliminate `O(n_apps^2 * n_ack)` `ack_pairs` linear dedup in `LiraSmt2.lean:234`, add Luby restarts, and add an `i64` Bellman-Ford IDL fast-path.
   - **Adaptive `work_mb` (`29` immediate wins):** `29` missed instances (`13` `QF_LIA`, `9` `QF_UF`, `5` `QF_IDL`, `2` `QF_BOOL`) already pass certified verbatim at `work_mb = 512` (currently starved by default `work_mb = 64`).
   - **`LIRA` Gomory/Hermite/GCD cuts (`~15–20` missed):** `tightrhombus-*`, `cut_lemmas`, `SMPT`, `convert`, `ezsmt`.
   - **Companion overhead cleanup (`(se+chk)/so <= 1.20x`, `chk_qbe/chk_c0 <= 1.05x`):** optimize `CheckCoreExt` `subArt` hot loop (`bv_pouring.2` `2.55x`), shrink `QF_BV` `soft_float` `144 MB` cert, and wire `KissatLrat` into `solve-only` (clearing all `15` `so/se` anomalies).
