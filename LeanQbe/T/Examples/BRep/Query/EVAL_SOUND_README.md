# Verified v0.2 PHOAS Geometry Evaluator Soundness (`EvalSound.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `31/31` `#assert_std3`, zero parametricity axioms,
`[M4]`-clean, `0/18` firewall) end-to-end soundness connecting a total fail-closed v0.2 PHOAS
geometry evaluator `eval` to `BRep.Query.Ref.Semantics.wp` (`Wp`), `DecomposeSound`,
`ValidRangeBridge`, and our kernel-verified C0 `ConstraintsSolve` solver math.

## Module (`LeanQbe/T/Examples/BRep/Query/Proofs/EvalSound.lean`, `1,896` LOC, `31/31` `#assert_std3`)

- **Total Fail-Closed Evaluator (`24/24` v0.1 + v0.2 `GExpr` Constructors):** Evaluates every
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

## Verification Commands

```bash
scripts/build_bounded.sh --stop-beam -j 4 -m 32G -t 900 --wfail \
  LeanQbe.T.Examples.BRep.Query.Proofs.EvalSound
python3 scripts/check_firewall.py --require-isa --data-proof --purity-ref --purity-spec --modsys
```

## Trust Boundary

- **Formally Proved (`<= std3`, `0` `sorry`, zero parametricity axioms):** Every `GExpr`
  constructor's evaluation step preserves exact `wp` / `Wp` semantics (`Represents`), and the
  concrete 2D rational line-line, line-circle, circle-circle, and halfspace/`leftOf` filter
  obligations are discharged directly from verified `ConstraintsSolveMath`.
- **Explicit Scope Limits (Parametric `EvalOracle` Boundary):**
  1. `eval_sound` is parametric over an abstract `EvalOracle R S` carrying `EvalOracle.Sound`
     obligations for primitive solid builders, CSG Booleans, contact queries, and general 0-D
     `PolySystem` solving.
  2. The C11 code generator (`Query/Ref/EmitC.lean`), C11 B-Rep solid producer
     (`BRep/runtime/brep_exact_core.c`), and general multi-variable FLINT solver driver
     (`flint_solve.c`) remain outside `EvalSound.lean`'s proof base (checked fail-closed at
     runtime; Tier-1 2D constraint and Sturm cores are separately verified in `ConstraintsSolve`).
