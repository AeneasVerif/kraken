# Verified v0.2 PHOAS Geometry Evaluator Soundness (`EvalSound` + `EvalSoundWitness`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `46/46` `#assert_std3`, zero parametricity axioms,
`[M4]`-clean, `0/18` firewall) end-to-end soundness connecting a total fail-closed v0.2 PHOAS
geometry evaluator `eval` to `BRep.Query.Ref.Semantics.wp` (`Wp`), `DecomposeSound`,
`ValidRangeBridge`, and our kernel-verified C0 `ConstraintsSolve` solver math — paired with a
concrete kernel-checked `EvalOracle.Sound` non-vacuity witness.

## Modules (`3,239` LOC total, `46/46` `#assert_std3`)

### 1. `LeanQbe/T/Examples/BRep/Query/Proofs/EvalSound.lean` (`1,896` LOC, `31/31` `#assert_std3`)
- **Total Fail-Closed Evaluator (`25/25` v0.1 + v0.2 `GExpr` Constructors):** Evaluates every
  constructor of `GExpr (ValRep R S) t`, including v0.2 `theSolve` and `forEachSolve` over
  `gVecR k` / `PolySystem`, returning `EvalResult.ok v` or failing closed with `EvalResult.fail`.
- **Master Soundness (`eval_sound`, `eval_sound_Wp`, `eval_closed_sound`, `eval_param_sound`,
  `eval_param_rat_validAt`):** Proves `eval prog p = .ok B → wp (prog p) (Represents B)` using
  Chlipala PHOAS relational well-formedness (`GExprRel`, zero parametricity axioms).
- **`DecomposeSound` Integration (`eval_theSolve_decompose_sound`,
  `eval_forEachSolve_decompose_sound`):** Composes `eval_sound` directly with
  `wp_theSolve_decompose_iff` and `wp_forEachSolve_decompose_iff`.
- **`#validRange` Cell-Wide Lifting (`eval_validRange_cell_{empty,left,mid,mid_midpoint,right}`):**
  Lifts single-sample evaluator success across entire sign-invariant parameter cells via
  `ValidRangeBridge`.
- **Verified C0 `ConstraintsSolve` Backend Bridges (`eval_lineLineSolRat_thePoint2D_sound`,
  `eval_lineCircleSolRat_forEachPoint2D_sound`, `eval_circleCircleSolRat_forEachPoint2D_sound`,
  `filterQuadPts_sound`, `filterQuadPts_unique_sound`):** Discharges 2D line-line, line-circle,
  circle-circle, and linear/orientation halfspace-filter obligations directly from
  `ConstraintsSolveMath` (linked to the dual-arch verified C0 `bqConstraintsSolveUnit` kernel).
- **Canonical Demo Instantiations:** Proves `ClosedGExprWf` / `ParamGExprWf` for all `4` v0.1
  demos (`bracketParamProg`, `bracketDemo`, `flangeDemo`, `kissingPipesDemo`,
  `tightClearanceDemo`), a v0.2 `theSolve` linear-2D demo (`v02Linear2DSolveDemo`), and
  `bracket_eval_validRange_open_0_20`.

### 2. `LeanQbe/T/Examples/BRep/Query/Proofs/EvalSoundWitness.lean` (`1,343` LOC, `15/15` `#assert_std3`)
- **`ListRel (EvalPred2D.Rel ratRepR)` Bridges (`6` theorems):** Lifts `lineLineSolRat`,
  `lineCircleSolRat` (both `.lineEq :: .circleEq` and `.circleEq :: .lineEq` orders),
  `circleCircleSolRat`, and `evalLineSgnQuadRat` halfspace/`leftOf` filters across relational
  `EvalPred2D.Rel` lists (handling arbitrary `RealExpr GTy.denote` evaluating to `CReal.ofRat q`,
  including `.neg (.var p)`).
- **Concrete Non-Vacuity Witness (`5` theorems):** Instantiates computable
  `ratConstraintsOracle : EvalOracle Rat ConcreteSolid` (wiring `lineLineSolRat` +
  `evalLineSgnQuadRat` in `solveThePoint2D`, rational witness-ball `hasNonEmptyInterior`, and
  `.posZ` box `findTopFace`, failing closed on unsupported ops), proves
  `ratConstraintsOracle_sound`, and discharges concrete evaluations of BOTH `tightClearanceDemo`
  (`tightClearanceDemo_eval_sound_wp`) AND `bracketParamProg` at `10` end-to-end through
  `bracket_eval_validRange_open_0_20_concrete`.
- **`PolySystemRel` Preservation Through `Decompose` (`4` theorems):** Proves
  `polySystemRel_decompose_reconstructSys` (lifting `PolySystemRel` through `elimLinear` +
  `dmDecomposeEqs` + `DecompPlan.reconstructSys`) and tightened
  `eval_theSolve_decompose_sound_of_rel` / `eval_forEachSolve_decompose_sound_of_rel` taking
  only `hSysRel : PolySystemRel ... sysV sysD`.

## Verification Commands

```bash
scripts/build_bounded.sh --stop-beam -j 4 -m 32G -t 900 --wfail \
  LeanQbe.T.Examples.BRep.Query.Proofs.EvalSound \
  LeanQbe.T.Examples.BRep.Query.Proofs.EvalSoundWitness
python3 scripts/check_firewall.py --require-isa --data-proof --purity-ref --purity-spec --modsys
```

## Trust Boundary

- **Formally Proved (`<= std3`, `0` `sorry`, zero parametricity axioms):** Every `GExpr`
  constructor's evaluation step preserves exact `wp` / `Wp` semantics (`Represents`); the concrete
  2D rational line-line, line-circle (both orders), circle-circle, and halfspace/`leftOf` filter
  obligations are bridged across `ListRel (EvalPred2D.Rel ratRepR)` directly from verified
  `ConstraintsSolveMath`; `ratConstraintsOracle_sound` proves non-vacuity of `EvalOracle.Sound`
  and discharges concrete `tightClearanceDemo` and `bracketParamProg` (`0 < p < 20`) end-to-end.
- **Explicit Scope Limits (Parametric `EvalOracle` Boundary):**
  1. `eval_sound` is parametric over an abstract `EvalOracle R S` carrying `EvalOracle.Sound`
     obligations for primitive solid builders, CSG Booleans, contact queries, and general 0-D
     `PolySystem` solving (`ratConstraintsOracle` proves non-vacuity on box/line-line/filter
     fragments and fails closed on unsupported ops).
  2. The C11 code generator (`Query/Ref/EmitC.lean`), C11 B-Rep solid producer
     (`BRep/runtime/brep_exact_core.c`), and unverified C11 driver glue (`Query/runtime/constraints_solve.c`
     and `Query/runtime/flint_valid_range.c`) remain outside `EvalSound`'s proof base (checked
     fail-closed at runtime; Tier-1 2D constraint and Sturm cores are separately verified in
     `ConstraintsSolve`).
