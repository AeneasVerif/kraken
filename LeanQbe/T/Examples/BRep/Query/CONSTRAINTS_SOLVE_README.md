# Verified C0 Exact 2D Constraint Solver & Sturm Root-Isolation Core (`ConstraintsSolve`)

100% pure-GPR, arbitrary-precision verified C0 kernel (`49` functions = `40` `Std.BigNum`
`BigInt`/`BigRat` + `9` exact `bq_*` 2D geometry & Sturm `#validRange` kernels, `0` externs,
`0` exits, `0` `malloc`, `0` recursion, `0` Float/SIMD) compiling to **dual-arch SysV x86-64
(`Amd64`) and AAPCS64 (`Arm64`) `Realization byteSem`** (`<= std3`, `0` `sorry`, FrameCalc V2.8
with `0` `bv_omega`/`sep_ac`, `100%` `#assert_std3` across all `169` theorems).

## Module Inventory

| Layer | Files | LOC | Verified Guarantees |
|---|---|---:|---|
| C0 Source & Spec | `Query/Src/ConstraintsSolve.lean`, `Query/Spec/ConstraintsSolve.lean` | 1,062 | 9 pure-GPR C0 fns (`bq_quad_sgn_rat`, `bq_solve_line_line_rat`, `bq_solve_line_circle_rat`, `bq_solve_circle_circle_rat`, `bq_eval_line_sgn_quad_rat`, `bq_poly_eval_rat`, `bq_poly_neg_rem_rat`, `bq_sturm_variations_rat`, `bq_iso_bisect_step_rat`) + 6 LP64 `_Static_assert` structs + `[P-Spec]`-clean `Spec.XFree` contracts |
| Pure `CReal` & Sturm Math | `Query/Proofs/ConstraintsSolveMath.lean` | 1,615 | `47/47` `#assert_std3`: exact quadratic-radical sign (`quadSgnRat_sound`), line-line / line-circle / circle-circle `CReal` & `Pred2D.holds` soundness & completeness, linear halfspace / `orient2d` sign at `Q(sqrt(d))` points, Sturm negative-remainder identity & sign-variation equivalence (`qSturmVarList_eq_sturmVarList_ofZPoly`), constructive `CReal` IVT (`evalQPolyCReal_ivt`), and exact root-isolation bisection soundness |
| FrameCalc V2.8 WP & `QbeUnit` | `Query/Proofs/ConstraintsSolve{Helpers,GeomWp,SturmWp,Wp,Unit}.lean` | 6,157 | `122/122` `#assert_std3` (`0` `bv_omega`/`sep_ac`): full WP proofs for all 9 `bq_*` kernels composed with `fmpqMatBigNumOomSegCert` into closed `49`-fn `bqConstraintsSolveMod_ok : ModuleOk` + `bqConstraintsSolveUnit : QbeUnit` |
| Dual-Arch Machine Code | `scripts/manifests/brep_query_native.json`, `Query/Build/ConstraintsSolve/Flat.lean`, `Query/{Amd64,Arm64}/NativeConstraintsSolve{/**,.lean}` | 53 files | Strategy-A sharded `Amd64` (`17,632` bytes `.text`, `26` exported symbols) + `Arm64` `bqSolveReal : Realization byteSem bqConstraintsSolveUnit` (`#assert_std3`) |
| Live x86-64 Silicon Smoke Test | `Query/test/test_verified_constraints_solve.c` | 387 | C11 `clang -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` (`ASAN_OPTIONS=detect_leaks=1`) exercising `bqSolveImg` live on real silicon: irrational `Q(sqrt(2))`/`Q(sqrt(3))` intersections, cubic Sturm chain (`x^3 - 3x + 1`), malformed stride rejection, exact rational snap, and 80-step bisection of `x^2 - 2` promoting into `4,648` `BiPool` words (`0` errors, `0` leaks) |

## Verification Commands

```bash
scripts/build_bounded.sh --stop-beam -j 4 -m 32G -t 1200 --wfail \
  LeanQbe.T.Examples.BRep.Query.Amd64.NativeConstraintsSolve \
  LeanQbe.T.Examples.BRep.Query.Arm64.NativeConstraintsSolve
python3 scripts/gen_native_sharded.py --manifest scripts/manifests/brep_query_native.json --check
python3 scripts/check_firewall.py --require-isa --data-proof --purity-ref --purity-spec --modsys
```

## Trust Boundary

- **Proved End-to-End to Dual-Arch Machine Code (`<= std3`, `0` `sorry`, `byteSem`):**
  - All `49` functions (`40` `Std.BigNum` arbitrary-precision `BigInt`/`BigRat` + `9` `bq_*` exact 2D constraint-solving and Sturm `#validRange` kernels) are verified from C0 source through FrameCalc V2.8 WP, closed `ModuleOk` + `QbeUnit`, and dual-arch `Amd64` + `Arm64` `Realization byteSem`, paired with pure `CReal` algebraic/Sturm/IVT mathematical soundness & completeness (`ConstraintsSolveMath`).
  - Verified caller-owned `BiPool` arena memory safety and fail-closed `BREP_ERR_OOM` / `BREP_ERR_CERT_FAIL` handling on malformed strides or pool exhaustion.
- **Explicit Scope Limits (Outside `ConstraintsSolve` Kernel):**
  1. **Runtime Driver Glue:** The existing C11 driver `Query/runtime/constraints_solve.c` (multi-constraint orchestration, square-free basis preparation, `bq_valid_range_1d` interval formatting, and `double` display previews) remains outside this module's formal proof; its core algebraic and Sturm primitives are what this kernel replaces with machine-checked code.
  2. **Test Harness & Emitter Glue:** The C11 live execution test `Query/test/test_verified_constraints_solve.c` and `.S` byte emitter glue validate runtime ABI integration under ASan/UBSan/LSan and are not part of the Lean proof base.
  3. **Query Evaluator Soundness:** Connecting the verified query evaluator to `BRep.Query.Ref.Semantics.wp` (including v0.2 `theSolve`/`forEachSolve`) is tracked separately in Wave 2 (`BRep/Query/Proofs/EvalSound.lean`).
