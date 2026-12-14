/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
public import LeanQbe.T.Examples.BRep.Query.Spec.ConstraintsSolve
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Examples.BRep.Query.Proofs.ConstraintsSolveGeomWp
import LeanQbe.T.Examples.BRep.Query.Proofs.ConstraintsSolveSturmWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Composed FrameCalc V2.8 `SegCert` for `ConstraintsSolve` (`9` Local / `49` Total Functions)
  (`BRep/Query/Proofs/ConstraintsSolveWp.lean`)

Composes the `5` exact 2D geometric constraint-solver WP proofs (`ConstraintsSolveGeomWp`) and
the `4` exact Sturm `#validRange` root-isolation WP proofs (`ConstraintsSolveSturmWp`) with the
`40`-function `Std.BigNum` OOM certificate (`fmpqMatBigNumOomSegCert`):
* `bqConstraintsSolveLocalSegCert`: `SegCert fmpqMatBigNumOomSpecs bqConstraintsSolveLocal_fns`
  `bqConstraintsSolveLocalSpecs`
* `bqConstraintsSolveSegCert`: closed `49`-function `SegCert [] bqConstraintsSolveMod.fns`
  `bqConstraintsSolveSpecs`
* `bqConstraintsSolveLocal_allFns_wf`, `bqConstraintsSolve_allFns_wf`,
  `bqConstraintsSolveLocalSpecs_sigs`, `bqConstraintsSolveSpecs_sigs`.

Zero `sorry`, zero `bv_omega`, zero `sep_ac`, `[M4]`-clean, `100%` `#assert_std3` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
open LeanQbe.T.Examples.BRep.Query.Spec

public theorem bqConstraintsSolveLocal_allFns_wf :
    AllFns Fn.Wf bqConstraintsSolveLocal_fns := by
  simp only [AllFns, bqConstraintsSolveLocal_fns]
  exact ⟨bq_quad_sgn_rat_wf, bq_solve_line_line_rat_wf, bq_solve_line_circle_rat_wf,
    bq_solve_circle_circle_rat_wf, bq_eval_line_sgn_quad_rat_wf, bq_poly_eval_rat_wf,
    bq_poly_neg_rem_rat_wf, bq_sturm_variations_rat_wf, bq_iso_bisect_step_rat_wf, trivial⟩

public theorem bqConstraintsSolve_allFns_wf :
    AllFns Fn.Wf bqConstraintsSolveMod.fns :=
  AllFns.append bigNumMod_allFns_wf bqConstraintsSolveLocal_allFns_wf

public theorem bqConstraintsSolveLocalSpecs_sigs :
    bqConstraintsSolveLocalSpecs.map SpecEntry.sig =
      bqConstraintsSolveLocal_fns.map Fn.sig := rfl

public theorem bqConstraintsSolveSpecs_sigs :
    bqConstraintsSolveSpecs.map SpecEntry.sig = bqConstraintsSolveMod.fns.map Fn.sig := by
  simp only [bqConstraintsSolveSpecs, bqConstraintsSolveMod, List.map_append,
    fmpqMatBigNumOomSpecs_sigs, bqConstraintsSolveLocalSpecs_sigs]

/-- `Γ`-parametric segment certificate for all `9` local `ConstraintsSolve` functions over
`fmpqMatBigNumOomSpecs` (`<= std3`, `0 sorry`). -/
public theorem bqConstraintsSolveLocalSegCert :
    SegCert fmpqMatBigNumOomSpecs bqConstraintsSolveLocal_fns bqConstraintsSolveLocalSpecs := by
  intro Γ hBnMat hOwn
  have hBnOom : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBnOrig : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBnOom
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_bigNumSpecs hBnOrig
  have hIsNeg := has_bi_is_neg hBi
  have hBrAdd := has_br_add_oom_alias hBnMat
  have hBrSub := has_br_sub_oom_alias hBnMat
  have hBrMul := has_br_mul_oom_alias hBnMat
  have hBrDiv := has_br_div_oom_alias hBnMat
  have hQuadSgn : Γ.Has "bq_quad_sgn_rat" bqQuadSgnRatSpec :=
    hOwn.has
      (e := ⟨"bq_quad_sgn_rat", [i64, i64, i64, i64, i64, i64], [i64], bqQuadSgnRatSpec, false⟩)
      (by simp [bqConstraintsSolveLocalSpecs]) (by xfree)
  have hLineCirc : Γ.Has "bq_solve_line_circle_rat" bqSolveLineCircleRatSpec :=
    hOwn.has
      (e := ⟨"bq_solve_line_circle_rat", [i64, i64, i64, i64, i64], [i64],
        bqSolveLineCircleRatSpec, false⟩)
      (by simp [bqConstraintsSolveLocalSpecs]) (by xfree)
  have hPolyEval : Γ.Has "bq_poly_eval_rat" bqPolyEvalRatSpec :=
    hOwn.has
      (e := ⟨"bq_poly_eval_rat", [i64, i64, i64, i64, i64, i64], [i64],
        bqPolyEvalRatSpec, false⟩)
      (by simp [bqConstraintsSolveLocalSpecs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, bq_quad_sgn_rat_wp Γ hIsNeg hBrSub hBrMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, bq_solve_line_line_rat_wp Γ hBrSub hBrMul hBrDiv⟩,
         ⟨⟨rfl, rfl, rfl⟩, bq_solve_line_circle_rat_wp Γ hIsNeg hBrAdd hBrSub hBrMul hBrDiv⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           bq_solve_circle_circle_rat_wp Γ hIsNeg hBrAdd hBrSub hBrMul hLineCirc⟩,
         ⟨⟨rfl, rfl, rfl⟩, bq_eval_line_sgn_quad_rat_wp Γ hIsNeg hBrAdd hBrMul hQuadSgn⟩,
         ⟨⟨rfl, rfl, rfl⟩, bq_poly_eval_rat_wp Γ hBrAdd hBrMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, bq_poly_neg_rem_rat_wp Γ hBrSub hBrMul hBrDiv⟩,
         ⟨⟨rfl, rfl, rfl⟩, bq_sturm_variations_rat_wp Γ hIsNeg hPolyEval⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           bq_iso_bisect_step_rat_wp Γ hIsNeg hBrAdd hBrSub hBrDiv hPolyEval⟩,
         trivial⟩

/-- Closed `49`-function segment certificate for `bqConstraintsSolveMod` (`<= std3`, `0 sorry`). -/
public theorem bqConstraintsSolveSegCert :
    SegCert [] bqConstraintsSolveMod.fns bqConstraintsSolveSpecs := by
  intro Γ _ hAll
  have hBn : Γ.Sat fmpqMatBigNumOomSpecs := fun e he => hAll e (List.mem_append_left _ he)
  have hLoc : Γ.Sat bqConstraintsSolveLocalSpecs := fun e he => hAll e (List.mem_append_right _ he)
  exact TableImpl.append_sigs
    (fmpqMatBigNumOomSegCert Γ (Env.Sat.nil Γ) hBn)
    fmpqMatBigNumOomSpecs_sigs
    (bqConstraintsSolveLocalSegCert Γ hBn hLoc)

#assert_std3 bqConstraintsSolveLocal_allFns_wf
#assert_std3 bqConstraintsSolve_allFns_wf
#assert_std3 bqConstraintsSolveLocalSpecs_sigs
#assert_std3 bqConstraintsSolveSpecs_sigs
#assert_std3 bqConstraintsSolveLocalSegCert
#assert_std3 bqConstraintsSolveSegCert

end LeanQbe.T.Examples.BRep.Query.Proofs
