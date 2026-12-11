/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarGeom
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRefine
public import LeanQbe.T.Examples.Flint.Proofs.QqbarScale
public import LeanQbe.T.Examples.Flint.Proofs.QqbarDepsBridge
public import LeanQbe.T.Examples.Flint.Proofs.AcbMath
public import LeanQbe.T.Examples.Flint.Proofs.RealTrans
import LeanQbe.T.Examples.Flint.Proofs.QqbarCore
import LeanQbe.T.Examples.Flint.Proofs.QqbarEval
import LeanQbe.T.Examples.Flint.Proofs.QqbarBasic
import LeanQbe.T.Examples.Flint.Proofs.QqbarRoot
import LeanQbe.T.Examples.Flint.Proofs.QqbarUnary
import LeanQbe.T.Examples.Flint.Proofs.QqbarPowUi
import LeanQbe.T.Examples.Flint.Proofs.QqbarOps
import LeanQbe.T.Examples.Flint.Proofs.QqbarPowRat
import LeanQbe.T.Examples.Flint.Proofs.QqbarBinop
import LeanQbe.T.Examples.Flint.Proofs.QqbarComposed
import LeanQbe.T.Examples.Flint.Proofs.QqbarCmp
import LeanQbe.T.Examples.Flint.Proofs.ArfOom
import LeanQbe.T.Examples.Flint.Proofs.ArbModule
import LeanQbe.T.Examples.Flint.Proofs.AcbModule
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyModule
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module FrameCalc Proof for FLINT `qqbar` (`293` Fns) (`Proofs/QqbarModule.lean`)

Assembles all `75` FLINT `qqbar` C0 FrameCalc WP proofs together with `fmpqMatBigNumOomSegCert`
(`44` fns), `flintMagSegCert_pub` (`30` fns), `flintArfOomSegCert` (`32` fns),
`flintArbSegCert` (`44` fns), `flintAcbSegCert` (`32` fns), and `flintFmpzPoly` (`36` fns):
* `qqbarTrigLaws_of_ref : RealRefSpec → QqbarTrigLaws` (`#assert_std3`)
* `flintQqbarSegCert : QqbarTrigLaws → SegCert ... flintQqbar_fns flintQqbarModuleSpecs`
  (`#assert_std3`, all `75` `qqbar_*` functions in exact declaration order)
* `flintQqbarMod_checkAcyclicTrie : flintQqbarMod.checkAcyclicTrie = true` (`decide +kernel`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec

@[expose] public section

/-- Full `75`-row `qqbar` spec table extending `flintQqbarFullSpecs` via `Spec.or` on the `5`
functions with strengthened internal contracts (`qqbar_alloc_zp`, `qqbar_arb_intersect`,
`qqbar_acb_intersect`, `qqbar_refine_enclosure`, `qqbar_bi_strip`). -/
def flintQqbarModuleSpecs : List SpecEntry :=
  [ ⟨"qqbar_clamp_prec", [i64], [i64], qqbarClampPrecSpec, false⟩
  , ⟨"qqbar_set_mid_point", [i64, i64, i64], [], qqbarSetMidPointSpec, false⟩
  , ⟨"qqbar_u64_gcd", [i64, i64], [i64], qqbarU64GcdSpec, false⟩
  , ⟨"qqbar_u64_isqrt", [i64], [i64], qqbarU64IsqrtSpec, false⟩
  , ⟨"qqbar_alloc_zp", [i64, i64], [i64], qqbarAllocZpSpec.or qqbarAllocZpWideSpecMod, false⟩
  , ⟨"qqbar_alloc_qp", [i64, i64], [i64], qqbarAllocQpSpec, false⟩
  , ⟨"qqbar_poly_commit", [i64, i64, i64, i64], [i64], qqbarPolyCommitFullSpec, false⟩
  , ⟨"qqbar_arf_set_mag", [i64, i64, i64], [i64], qqbarArfSetMagSpec, false⟩
  , ⟨"qqbar_arb_contains", [i64, i64, i64], [i64], qqbarArbContainsSpec, false⟩
  , ⟨"qqbar_acb_contains", [i64, i64, i64], [i64], qqbarAcbContainsSpec, false⟩
  , ⟨"qqbar_arb_hull", [i64, i64, i64, i64, i64], [i64], qqbarArbHullSpec, false⟩
  , ⟨"qqbar_acb_hull", [i64, i64, i64, i64, i64], [i64], qqbarAcbHullSpec, false⟩
  , ⟨"qqbar_arb_intersect", [i64, i64, i64, i64, i64], [i64],
      qqbarArbIntersectSpec.or qqbarArbIntersectFinSpec, false⟩
  , ⟨"qqbar_acb_intersect", [i64, i64, i64, i64, i64], [i64],
      qqbarAcbIntersectSpec.or qqbarAcbIntersectFinSpec, false⟩
  , ⟨"qqbar_eval_poly_core", [i64, i64, i64, i64, i64, i64], [i64], qqbarEvalPolyCoreSpec, false⟩
  , ⟨"qqbar_eval_poly_acb", [i64, i64, i64, i64, i64], [i64], qqbarEvalPolyAcbFullSpec, false⟩
  , ⟨"qqbar_eval_poly_deriv_acb", [i64, i64, i64, i64, i64], [i64],
      qqbarEvalPolyDerivAcbFullSpec, false⟩
  , ⟨"qqbar_poly_max_bits", [i64, i64], [i64], qqbarPolyMaxBitsSpec, false⟩
  , ⟨"qqbar_krawczyk_cert", [i64, i64, i64, i64, i64], [i64], qqbarKrawczykCertSpec, false⟩
  , ⟨"qqbar_point_newton_to_box", [i64, i64, i64, i64, i64], [i64],
      qqbarPointNewtonToBoxSpec, false⟩
  , ⟨"qqbar_refine_enclosure", [i64, i64, i64, i64], [i64],
      qqbarRefineEnclosureFullSpec.or qqbarRefineEnclosurePresZSpec, false⟩
  , ⟨"qqbar_init", [i64], [], qqbarInitSpec, false⟩
  , ⟨"qqbar_set_lin_poly", [i64, i64, i64, i64], [i64], qqbarSetLinPolySpec, false⟩
  , ⟨"qqbar_zero", [i64, i64], [i64], qqbarZeroFullSpec, false⟩
  , ⟨"qqbar_one", [i64, i64], [i64], qqbarOneFullSpec, false⟩
  , ⟨"qqbar_i", [i64, i64], [i64], qqbarIFullSpec, false⟩
  , ⟨"qqbar_set", [i64, i64, i64], [i64], qqbarSetFullSpec, false⟩
  , ⟨"qqbar_set_si", [i64, i64, i64], [i64], qqbarSetSiFullSpec, false⟩
  , ⟨"qqbar_set_fmpz", [i64, i64, i64], [i64], qqbarSetFmpzFullSpec, false⟩
  , ⟨"qqbar_set_fmpq", [i64, i64, i64], [i64], qqbarSetFmpqFullSpec, false⟩
  , ⟨"qqbar_degree", [i64], [i64], qqbarDegreeSpec, false⟩
  , ⟨"qqbar_is_rational", [i64], [i64], qqbarIsRationalSpec, false⟩
  , ⟨"qqbar_is_zero", [i64], [i64], qqbarIsZeroSpec, false⟩
  , ⟨"qqbar_is_one", [i64], [i64], qqbarIsOneSpec, false⟩
  , ⟨"qqbar_get_fmpq", [i64, i64, i64], [i64], qqbarGetFmpqFullSpec, false⟩
  , ⟨"qqbar_get_acb", [i64, i64, i64, i64], [i64], qqbarGetAcbSpec, false⟩
  , ⟨"qqbar_get_arb_re", [i64, i64, i64, i64], [i64], qqbarGetArbReSpec, false⟩
  , ⟨"qqbar_get_arb_im", [i64, i64, i64, i64], [i64], qqbarGetArbImSpec, false⟩
  , ⟨"qqbar_poly_cert_real", [i64, i64, i64], [i64], qqbarPolyCertRealSpec, false⟩
  , ⟨"qqbar_is_real", [i64, i64], [i64], qqbarIsRealFullSpec, false⟩
  , ⟨"qqbar_select_sqfree_factor", [i64, i64, i64, i64], [i64], qqbarSelectSqfreeFactorSpec, false⟩
  , ⟨"qqbar_verify_factor_div", [i64, i64, i64, i64, i64], [i64], qqbarVerifyFactorDivSpec, false⟩
  , ⟨"qqbar_find_exact_rat_root", [i64, i64, i64, i64, i64], [i64],
      qqbarFindExactRatRootSpec, false⟩
  , ⟨"qqbar_try_rat_root", [i64, i64, i64], [i64], qqbarTryFactorSpec, false⟩
  , ⟨"qqbar_try_even_quad_factor", [i64, i64, i64], [i64], qqbarTryFactorSpec, false⟩
  , ⟨"qqbar_try_complex_quad_factor", [i64, i64, i64], [i64], qqbarTryFactorSpec, false⟩
  , ⟨"qqbar_simplify_poly", [i64, i64], [i64], qqbarSimplifyPolyFullSpec, false⟩
  , ⟨"qqbar_equal", [i64, i64, i64], [i64], qqbarEqualFullSpec, false⟩
  , ⟨"qqbar_root_of_unity", [i64, i64, i64, i64], [i64], qqbarRootOfUnityFullSpec, false⟩
  , ⟨"qqbar_sqrt_ui", [i64, i64, i64], [i64], qqbarSqrtUiFullSpec, false⟩
  , ⟨"qqbar_neg", [i64, i64, i64], [i64], qqbarNegFullSpec, false⟩
  , ⟨"qqbar_conj", [i64, i64, i64], [i64], qqbarConjFullSpec, false⟩
  , ⟨"qqbar_inv", [i64, i64, i64], [i64], qqbarInvFullSpec, false⟩
  , ⟨"qqbar_sqrt", [i64, i64, i64], [i64], qqbarSqrtFullSpec, false⟩
  , ⟨"qqbar_bi_strip", [i64, i64, i64, i64], [i64, i64],
      qqbarBiStripSpec.or qqbarBiStripOomSpec, false⟩
  , ⟨"qqbar_poly_smart_scale", [i64, i64], [i64], qqbarPolySmartScaleSpec, false⟩
  , ⟨"qqbar_poly_make_monic_scaled", [i64, i64, i64, i64], [i64],
      qqbarPolyMakeMonicScaledSpec, false⟩
  , ⟨"qqbar_poly_unscale", [i64, i64, i64, i64], [i64], qqbarPolyUnscaleSpec, false⟩
  , ⟨"qqbar_rz_to_rad", [i64, i64, i64], [i64], qqbarRzToRadSpec, false⟩
  , ⟨"qqbar_pow_ui", [i64, i64, i64, i64], [i64], qqbarPowUiFullSpec, false⟩
  , ⟨"qqbar_add_rat", [i64, i64, i64, i64], [i64], qqbarAddRatSpec, false⟩
  , ⟨"qqbar_mul_rat", [i64, i64, i64, i64], [i64], qqbarMulRatSpec, false⟩
  , ⟨"qqbar_composed_op", [i64, i64, i64, i64, i64], [i64], qqbarBinopTagSpec, false⟩
  , ⟨"qqbar_binop", [i64, i64, i64, i64, i64], [i64], qqbarBinopTagSpec, false⟩
  , ⟨"qqbar_add", [i64, i64, i64, i64], [i64], qqbarAddFullSpec, false⟩
  , ⟨"qqbar_mul", [i64, i64, i64, i64], [i64], qqbarMulFullSpec, false⟩
  , ⟨"qqbar_derived_binop", [i64, i64, i64, i64, i64], [i64], qqbarDerivedBinopSpec, false⟩
  , ⟨"qqbar_sub", [i64, i64, i64, i64], [i64], qqbarSubFullSpec, false⟩
  , ⟨"qqbar_div", [i64, i64, i64, i64], [i64], qqbarDivFullSpec, false⟩
  , ⟨"qqbar_abs2", [i64, i64, i64], [i64], qqbarAbs2FullSpec, false⟩
  , ⟨"qqbar_abs", [i64, i64, i64], [i64], qqbarAbsFullSpec, false⟩
  , ⟨"qqbar_part_equal_exact", [i64, i64, i64, i64], [i64], qqbarPartEqualExactSpec, false⟩
  , ⟨"qqbar_cmp_part", [i64, i64, i64, i64], [i64], qqbarCmpPartSpec, false⟩
  , ⟨"qqbar_cmp_re", [i64, i64, i64], [i64], qqbarCmpReFullSpec, false⟩
  , ⟨"qqbar_cmp_im", [i64, i64, i64], [i64], qqbarCmpImFullSpec, false⟩
  ]

/-- Closed `293`-row specification table for `flintQqbarMod`. -/
def flintQqbarModSpecs : List SpecEntry :=
  fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
    flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs ++ flintQqbarModuleSpecs

/-- Closed `293`-function specification environment for `flintQqbarMod`. -/
abbrev flintQqbarModEnv : Env := Env.ofTable flintQqbarModSpecs

end

private theorem has_of_mem_mag {Γ : Env} (h : Γ.Sat flintMagSpecs)
    {name : Sym} {as rs : List Ty} {S : Spec as rs}
    (he : ⟨name, as, rs, S, true⟩ ∈ flintMagSpecs) (hX : Spec.XFree S) : Γ.Has name S :=
  h.has he hX

public section

/-- Construct `QqbarTrigLaws` directly from `RealRefSpec` (`<= std3`, zero `sorry`). -/
theorem qqbarTrigLaws_of_ref (hRef : RealRefSpec) : QqbarTrigLaws := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := rt_all_qqbarTrigLaws hRef
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem sat_qqbarFullSpecs_of_module {Γ : Env} (h : Γ.Sat flintQqbarModuleSpecs) :
    Γ.Sat flintQqbarFullSpecs := by
  intro e he
  simp only [flintQqbarFullSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_alloc_zp", [i64, i64], [i64],
          qqbarAllocZpSpec.or qqbarAllocZpWideSpecMod, false⟩ ∈
            flintQqbarModuleSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_arb_intersect", [i64, i64, i64, i64, i64], [i64],
          qqbarArbIntersectSpec.or qqbarArbIntersectFinSpec, false⟩ ∈
            flintQqbarModuleSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_acb_intersect", [i64, i64, i64, i64, i64], [i64],
          qqbarAcbIntersectSpec.or qqbarAcbIntersectFinSpec, false⟩ ∈
            flintQqbarModuleSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_refine_enclosure", [i64, i64, i64, i64], [i64],
          qqbarRefineEnclosureFullSpec.or qqbarRefineEnclosurePresZSpec, false⟩ ∈
            flintQqbarModuleSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_bi_strip", [i64, i64, i64, i64], [i64, i64],
          qqbarBiStripSpec.or qqbarBiStripOomSpec, false⟩ ∈
            flintQqbarModuleSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])
  · exact h _ (by simp [flintQqbarModuleSpecs])

theorem flintQqbar_allFns_wf : AllFns Fn.Wf flintQqbar_fns := by
  simp only [AllFns, flintQqbar_fns]
  exact ⟨qqbar_clamp_prec_wf, qqbar_set_mid_point_wf, qqbar_u64_gcd_wf, qqbar_u64_isqrt_wf,
    qqbar_alloc_zp_wf, qqbar_alloc_qp_wf, qqbar_poly_commit_wf, qqbar_arf_set_mag_wf,
    qqbar_arb_contains_wf, qqbar_acb_contains_wf, qqbar_arb_hull_wf, qqbar_acb_hull_wf,
    qqbar_arb_intersect_wf, qqbar_acb_intersect_wf, qqbar_eval_poly_core_wf,
    qqbar_eval_poly_acb_wf, qqbar_eval_poly_deriv_acb_wf, qqbar_poly_max_bits_wf,
    qqbar_krawczyk_cert_wf, qqbar_point_newton_to_box_wf, qqbar_refine_enclosure_wf,
    qqbar_init_wf, qqbar_set_lin_poly_wf, qqbar_zero_wf, qqbar_one_wf, qqbar_i_wf, qqbar_set_wf,
    qqbar_set_si_wf, qqbar_set_fmpz_wf, qqbar_set_fmpq_wf, qqbar_degree_wf, qqbar_is_rational_wf,
    qqbar_is_zero_wf, qqbar_is_one_wf, qqbar_get_fmpq_wf, qqbar_get_acb_wf, qqbar_get_arb_re_wf,
    qqbar_get_arb_im_wf, qqbar_poly_cert_real_wf, qqbar_is_real_wf, qqbar_select_sqfree_factor_wf,
    qqbar_verify_factor_div_wf, qqbar_find_exact_rat_root_wf, qqbar_try_rat_root_wf,
    qqbar_try_even_quad_factor_wf, qqbar_try_complex_quad_factor_wf, qqbar_simplify_poly_wf,
    qqbar_equal_wf, qqbar_root_of_unity_wf, qqbar_sqrt_ui_wf, qqbar_neg_wf, qqbar_conj_wf,
    qqbar_inv_wf, qqbar_sqrt_wf, qqbar_bi_strip_wf, qqbar_poly_smart_scale_wf,
    qqbar_poly_make_monic_scaled_wf, qqbar_poly_unscale_wf, qqbar_rz_to_rad_wf, qqbar_pow_ui_wf,
    qqbar_add_rat_wf, qqbar_mul_rat_wf, qqbar_composed_op_wf, qqbar_binop_wf, qqbar_add_wf,
    qqbar_mul_wf, qqbar_derived_binop_wf, qqbar_sub_wf, qqbar_div_wf, qqbar_abs2_wf, qqbar_abs_wf,
    qqbar_part_equal_exact_wf, qqbar_cmp_part_wf, qqbar_cmp_re_wf, qqbar_cmp_im_wf, trivial⟩

theorem flintQqbarMod_allFns_wf : AllFns Fn.Wf flintQqbarMod.fns :=
  AllFns.append (AllFns.append flintAcbMod_allFns_wf flintFmpzPoly_allFns_wf) flintQqbar_allFns_wf

theorem flintQqbarModuleSpecs_sigs :
    flintQqbarModuleSpecs.map SpecEntry.sig = flintQqbar_fns.map Fn.sig := rfl

theorem flintQqbarMod_checkAcyclicTrie : flintQqbarMod.checkAcyclicTrie = true := by
  decide +kernel

/-- Reusable `Γ`-parametric segment certificate for all `75` FLINT `qqbar` C0 functions in exact
`flintQqbar_fns` declaration order (`<= std3`, zero `sorry`). -/
theorem flintQqbarSegCert (hTrig : QqbarTrigLaws) :
    SegCert (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
      flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs) flintQqbar_fns flintQqbarModuleSpecs := by
  intro Γ hDeps hOwn
  have hOwnFull : Γ.Sat flintQqbarFullSpecs := sat_qqbarFullSpecs_of_module hOwn
  have hBmaaAcb : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++
      flintArbFullSpecs ++ flintAcbFullSpecs) := hDeps.left
  have hPoly : Γ.Sat flintFmpzPolyQqbarSpecs := hDeps.right
  have hPolyFull : Γ.Sat flintFmpzPolyFullSpecs := sat_fmpzPolyFullSpecs_of_qqbar hPoly
  have hBmaa : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++
      flintArbFullSpecs) := hBmaaAcb.left
  have hAcb : Γ.Sat flintAcbFullSpecs := hBmaaAcb.right
  have hBma : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs) := hBmaa.left
  have hArb : Γ.Sat flintArbFullSpecs := hBmaa.right
  have hBm : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs) := hBma.left
  have hArf : Γ.Sat flintArfOomSpecs := hBma.right
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := hBm.left
  have hMag : Γ.Sat flintMagSpecs := hBm.right
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBi := sat_biSpecs_of_bigNumSpecs (sat_bigNumSpecs_of_oom hBn)
  have h_acb_add := has_acb_add hAcb
  have h_acb_conj := has_acb_conj hAcb
  have h_acb_contains_zero := has_acb_contains_zero hAcb
  have h_acb_div := has_acb_div hAcb
  have h_acb_exp := has_acb_exp hAcb
  have h_acb_indeterminate := has_acb_indeterminate hAcb
  have h_acb_inv := has_acb_inv hAcb
  have h_acb_is_finite := has_acb_is_finite hAcb
  have h_acb_is_real := has_acb_is_real hAcb
  have h_acb_mul := has_acb_mul hAcb
  have h_acb_mul_arb := has_acb_mul_arb hAcb
  have h_acb_neg := has_acb_neg hAcb
  have h_acb_one := has_acb_one hAcb
  have h_acb_onei := has_acb_onei hAcb
  have h_acb_overlaps := has_acb_overlaps hAcb
  have h_acb_pow_ui := has_acb_pow_ui hAcb
  have h_acb_set := has_acb_set hAcb
  have h_acb_set_fmpq := has_acb_set_fmpq hAcb
  have h_acb_set_round := has_acb_set_round hAcb
  have h_acb_set_si := has_acb_set_si hAcb
  have h_acb_sqrt := has_acb_sqrt hAcb
  have h_acb_sub := has_acb_sub hAcb
  have h_acb_zero := has_acb_zero hAcb
  have h_arb_add := has_arb_add hArb
  have h_arb_const_pi := has_arb_const_pi hArb
  have h_arb_contains_zero := has_arb_contains_zero hArb
  have h_arb_ctx_alloc := has_arb_ctx_alloc hArf
  have h_arb_get_unique_fmpz := has_arb_get_unique_fmpz hArb
  have h_arb_gt := has_arb_gt hArb
  have h_arb_indeterminate := has_arb_indeterminate hArb
  have h_arb_is_finite := has_arb_is_finite hArb
  have h_arb_is_negative := has_arb_is_negative hArb
  have h_arb_is_positive := has_arb_is_positive hArb
  have h_arb_lt := has_arb_lt hArb
  have h_arb_mul := has_arb_mul hArb
  have h_arb_mul_2exp_si := has_arb_mul_2exp_si hArb
  have h_arb_overlaps := has_arb_overlaps hArb
  have h_arb_set := has_arb_set hArb
  have h_arb_set_fmpq := has_arb_set_fmpq hArb
  have h_arb_set_fmpz := has_arb_set_fmpz hArb
  have h_arb_sqr := has_arb_sqr hArb
  have h_arb_sqrt := has_arb_sqrt hArb
  have h_arb_zero := has_arb_zero hArb
  have h_arf_add_err := has_arf_add_err_oom hArf
  have h_arf_bi_bitlen := has_arf_bi_bitlen hArf
  have h_arf_cmp := has_arf_cmp_oom hArf
  have h_arf_get_mag := has_arf_get_mag_reads hArf
  have h_arf_set := has_arf_set_alias hArf
  have h_arf_sub_err := has_arf_sub_err_oom hArf
  have h_arf_zero := has_arf_zero hArf
  have h_bi_cmp := has_bi_cmp hBi
  have h_bi_divmod := has_bi_divmod_oom hBn
  have h_bi_from_i64 := has_bi_from_i64_oom hBn
  have h_bi_from_mag1 := has_bi_from_mag1_oom hBn
  have h_bi_gcd := has_bi_gcd_oom hBn
  have h_bi_mul := has_bi_mul_oom hBn
  have h_bi_neg := has_bi_neg_oom hBn
  have h_br_add := (has_br_add_oom_alias hBnMat).of_le brAddOomAliasSpec_le_qqbar
  have h_br_mul := (has_br_mul_oom_alias hBnMat).of_le brMulOomAliasSpec_le_qqbar
  have h_br_normalize := has_br_normalize_oom hBn
  have h_fmpz_poly_add : Γ.Has "fmpz_poly_add" QqbarDeps.fmpzPolyAddCapSpec :=
    (Env.Sat.has_of_noExit_false hPoly
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_add", [i64, i64, i64, i64], [i64],
          fmpzPolyAddSpec.or QqbarDeps.fmpzPolyAddCapSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le
      Spec.le_or_right
  have h_fmpz_poly_arena_alloc := has_fmpz_poly_arena_alloc hPolyFull
  have h_fmpz_poly_composed_op_monic :
      Γ.Has "fmpz_poly_composed_op_monic" QqbarDeps.fmpzPolyComposedOpMonicPtrsSpec :=
    (Env.Sat.has_of_noExit_false hPoly
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_composed_op_monic", [i64, i64, i64, i64, i64], [i64],
          fmpzPolyComposedOpMonicSpec.or QqbarDeps.fmpzPolyComposedOpMonicPtrsSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le
      Spec.le_or_right
  have h_fmpz_poly_composed_pow_monic :
      Γ.Has "fmpz_poly_composed_pow_monic" QqbarDeps.fmpzPolyComposedPowMonicPtrsSpec :=
    (Env.Sat.has_of_noExit_false hPoly
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_composed_pow_monic", [i64, i64, i64, i64], [i64],
          fmpzPolyComposedPowMonicSpec.or QqbarDeps.fmpzPolyComposedPowMonicPtrsSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le
      Spec.le_or_right
  have h_fmpz_poly_cyclotomic : Γ.Has "fmpz_poly_cyclotomic" QqbarDeps.fmpzPolyCyclotomicPtrsSpec :=
    (Env.Sat.has_of_noExit_false hPoly
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_cyclotomic", [i64, i64, i64], [i64],
          fmpzPolyCyclotomicSpec.or QqbarDeps.fmpzPolyCyclotomicPtrsSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le
      Spec.le_or_right
  have h_fmpz_poly_derivative : Γ.Has "fmpz_poly_derivative" QqbarDeps.fmpzPolyDerivativeCapSpec :=
    (Env.Sat.has_of_noExit_false hPoly
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64],
          fmpzPolyDerivativeSpec.or QqbarDeps.fmpzPolyDerivativeCapSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le
      Spec.le_or_right
  have h_fmpz_poly_divexact := has_fmpz_poly_divexact_cap hPolyFull
  have h_fmpz_poly_equal : Γ.Has "fmpz_poly_equal" fmpzPolyEqualSpec :=
    Env.Sat.has_of_noExit_false hPolyFull
      (by simp [flintFmpzPolyFullSpecs] :
        ⟨"fmpz_poly_equal", [i64, i64, i64], [i64],
          fmpzPolyEqualSpec, false⟩ ∈ flintFmpzPolyFullSpecs) rfl
  have h_fmpz_poly_evaluate_fmpq : Γ.Has "fmpz_poly_evaluate_fmpq" fmpzPolyEvaluateFmpqCapSpecMod :=
    (Env.Sat.has_of_noExit_false hPoly
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_evaluate_fmpq", [i64, i64, i64, i64], [i64],
          fmpzPolyEvaluateFmpqSpec.or fmpzPolyEvaluateFmpqCapSpecMod, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le
      Spec.le_or_right
  have h_fmpz_poly_fit_length := has_fmpz_poly_fit_length hPolyFull
  have h_fmpz_poly_gcd : Γ.Has "fmpz_poly_gcd" QqbarDeps.fmpzPolyGcdCapSpec :=
    (Env.Sat.has_of_noExit_false hPoly
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_gcd", [i64, i64, i64, i64], [i64],
          fmpzPolyGcdSpec.or QqbarDeps.fmpzPolyGcdCapSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le
      Spec.le_or_right
  have h_fmpz_poly_inflate := has_fmpz_poly_inflate_cap hPolyFull
  have h_fmpz_poly_mul : Γ.Has "fmpz_poly_mul" QqbarDeps.fmpzPolyMulCapSpec :=
    (Env.Sat.has_of_noExit_false hPoly
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_mul", [i64, i64, i64, i64], [i64],
          fmpzPolyMulSpec.or QqbarDeps.fmpzPolyMulCapSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le
      Spec.le_or_right
  have h_fmpz_poly_normalise := has_fmpz_poly_normalise_cap hPolyFull
  have h_fmpz_poly_pow_bi := has_fmpz_poly_pow_bi hPolyFull
  have h_fmpz_poly_primitive_part := has_fmpz_poly_primitive_part_cap hPolyFull
  have h_fmpz_poly_set := has_fmpz_poly_set_cap hPolyFull
  have h_mag_add : Γ.Has "mag_add" magAddSpec :=
    has_of_mem_mag hMag (by simp [flintMagSpecs]) (by xfree)
  have h_mag_cmp : Γ.Has "mag_cmp" magCmpSpec :=
    has_of_mem_mag hMag (by simp [flintMagSpecs]) (by xfree)
  have h_mag_is_finite : Γ.Has "mag_is_finite" magIsFiniteSpec :=
    has_of_mem_mag hMag (by simp [flintMagSpecs]) (by xfree)
  have h_mag_max : Γ.Has "mag_max" magMaxSpec :=
    has_of_mem_mag hMag (by simp [flintMagSpecs]) (by xfree)
  have h_mag_mul_2exp_si : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec :=
    has_of_mem_mag hMag (by simp [flintMagSpecs]) (by xfree)
  have h_mag_set : Γ.Has "mag_set" magSetSpec :=
    has_of_mem_mag hMag (by simp [flintMagSpecs]) (by xfree)
  have h_mag_set_ui_2exp_si : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec :=
    has_of_mem_mag hMag (by simp [flintMagSpecs]) (by xfree)
  have h_mag_zero : Γ.Has "mag_zero" magZeroSpec :=
    has_of_mem_mag hMag (by simp [flintMagSpecs]) (by xfree)
  have h_qqbar_abs2 := has_qqbar_abs2 hOwnFull
  have h_qqbar_acb_contains := has_qqbar_acb_contains hOwnFull
  have h_qqbar_acb_hull := has_qqbar_acb_hull hOwnFull
  have h_qqbar_acb_intersect_fin : Γ.Has "qqbar_acb_intersect" qqbarAcbIntersectFinSpec :=
    (Env.Sat.has_of_noExit_false hOwn
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_acb_intersect", [i64, i64, i64, i64, i64], [i64],
          qqbarAcbIntersectSpec.or qqbarAcbIntersectFinSpec, false⟩ ∈
            flintQqbarModuleSpecs) rfl).of_le
      Spec.le_or_right
  have h_qqbar_add := has_qqbar_add hOwnFull
  have h_qqbar_add_rat := has_qqbar_add_rat hOwnFull
  have h_qqbar_alloc_zp_wide : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecMod :=
    (Env.Sat.has_of_noExit_false hOwn
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_alloc_zp", [i64, i64], [i64],
          qqbarAllocZpSpec.or qqbarAllocZpWideSpecMod, false⟩ ∈ flintQqbarModuleSpecs) rfl).of_le
      Spec.le_or_right
  have h_qqbar_arb_contains := has_qqbar_arb_contains hOwnFull
  have h_qqbar_arb_hull := has_qqbar_arb_hull hOwnFull
  have h_qqbar_arb_intersect_fin : Γ.Has "qqbar_arb_intersect" qqbarArbIntersectFinSpec :=
    (Env.Sat.has_of_noExit_false hOwn
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_arb_intersect", [i64, i64, i64, i64, i64], [i64],
          qqbarArbIntersectSpec.or qqbarArbIntersectFinSpec, false⟩ ∈
            flintQqbarModuleSpecs) rfl).of_le
      Spec.le_or_right
  have h_qqbar_arb_intersect := has_qqbar_arb_intersect hOwnFull
  have h_qqbar_arf_set_mag := has_qqbar_arf_set_mag hOwnFull
  have h_qqbar_bi_strip_oom : Γ.Has "qqbar_bi_strip" qqbarBiStripOomSpec :=
    (Env.Sat.has_of_noExit_false hOwn
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_bi_strip", [i64, i64, i64, i64], [i64, i64],
          qqbarBiStripSpec.or qqbarBiStripOomSpec, false⟩ ∈ flintQqbarModuleSpecs) rfl).of_le
      Spec.le_or_right
  have h_qqbar_binop := has_qqbar_binop hOwnFull
  have h_qqbar_clamp_prec := has_qqbar_clamp_prec hOwnFull
  have h_qqbar_cmp_part := has_qqbar_cmp_part hOwnFull
  have h_qqbar_composed_op := has_qqbar_composed_op hOwnFull
  have h_qqbar_conj := has_qqbar_conj hOwnFull
  have h_qqbar_derived_binop := has_qqbar_derived_binop hOwnFull
  have h_qqbar_equal := has_qqbar_equal hOwnFull
  have h_qqbar_eval_poly_acb := has_qqbar_eval_poly_acb hOwnFull
  have h_qqbar_eval_poly_core := has_qqbar_eval_poly_core hOwnFull
  have h_qqbar_eval_poly_deriv_acb := has_qqbar_eval_poly_deriv_acb hOwnFull
  have h_qqbar_find_exact_rat_root := has_qqbar_find_exact_rat_root hOwnFull
  have h_qqbar_get_acb := has_qqbar_get_acb hOwnFull
  have h_qqbar_get_fmpq := has_qqbar_get_fmpq hOwnFull
  have h_qqbar_i := has_qqbar_i hOwnFull
  have h_qqbar_init := has_qqbar_init hOwnFull
  have h_qqbar_inv := has_qqbar_inv hOwnFull
  have h_qqbar_is_one := has_qqbar_is_one hOwnFull
  have h_qqbar_is_real := has_qqbar_is_real hOwnFull
  have h_qqbar_is_zero := has_qqbar_is_zero hOwnFull
  have h_qqbar_krawczyk_cert := has_qqbar_krawczyk_cert hOwnFull
  have h_qqbar_mul := has_qqbar_mul hOwnFull
  have h_qqbar_mul_rat := has_qqbar_mul_rat hOwnFull
  have h_qqbar_neg := has_qqbar_neg hOwnFull
  have h_qqbar_one := has_qqbar_one hOwnFull
  have h_qqbar_part_equal_exact := has_qqbar_part_equal_exact hOwnFull
  have h_qqbar_point_newton_to_box := has_qqbar_point_newton_to_box hOwnFull
  have h_qqbar_poly_cert_real := has_qqbar_poly_cert_real hOwnFull
  have h_qqbar_poly_commit := has_qqbar_poly_commit hOwnFull
  have h_qqbar_poly_make_monic_scaled := has_qqbar_poly_make_monic_scaled hOwnFull
  have h_qqbar_poly_max_bits := has_qqbar_poly_max_bits hOwnFull
  have h_qqbar_poly_smart_scale := has_qqbar_poly_smart_scale hOwnFull
  have h_qqbar_poly_unscale := has_qqbar_poly_unscale hOwnFull
  have h_qqbar_pow_ui := has_qqbar_pow_ui hOwnFull
  have h_qqbar_refine_enclosure := has_qqbar_refine_enclosure hOwnFull
  have h_qqbar_refine_enclosure_presZ :
      Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosurePresZSpec :=
    (Env.Sat.has_of_noExit_false hOwn
      (by simp [flintQqbarModuleSpecs] :
        ⟨"qqbar_refine_enclosure", [i64, i64, i64, i64], [i64],
          qqbarRefineEnclosureFullSpec.or qqbarRefineEnclosurePresZSpec, false⟩ ∈
            flintQqbarModuleSpecs) rfl).of_le
      Spec.le_or_right
  have h_qqbar_rz_to_rad := has_qqbar_rz_to_rad hOwnFull
  have h_qqbar_select_sqfree_factor := has_qqbar_select_sqfree_factor hOwnFull
  have h_qqbar_set := has_qqbar_set hOwnFull
  have h_qqbar_set_fmpq := has_qqbar_set_fmpq hOwnFull
  have h_qqbar_set_lin_poly := has_qqbar_set_lin_poly hOwnFull
  have h_qqbar_set_mid_point := has_qqbar_set_mid_point hOwnFull
  have h_qqbar_set_si := has_qqbar_set_si hOwnFull
  have h_qqbar_simplify_poly := has_qqbar_simplify_poly hOwnFull
  have h_qqbar_sqrt := has_qqbar_sqrt hOwnFull
  have h_qqbar_sub := has_qqbar_sub hOwnFull
  have h_qqbar_try_complex_quad_factor := has_qqbar_try_complex_quad_factor hOwnFull
  have h_qqbar_try_even_quad_factor := has_qqbar_try_even_quad_factor hOwnFull
  have h_qqbar_try_rat_root := has_qqbar_try_rat_root hOwnFull
  have h_qqbar_u64_gcd := has_qqbar_u64_gcd hOwnFull
  have h_qqbar_u64_isqrt := has_qqbar_u64_isqrt hOwnFull
  have h_qqbar_verify_factor_div := has_qqbar_verify_factor_div hOwnFull
  have h_qqbar_zero := has_qqbar_zero hOwnFull
  simp only [TableImpl, flintQqbar_fns, flintQqbarModuleSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, qqbar_clamp_prec_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_set_mid_point_wp Γ h_arf_set h_mag_zero h_arb_zero⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_u64_gcd_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_u64_isqrt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (qqbar_alloc_zp_wp Γ h_fmpz_poly_arena_alloc)
      (qqbar_alloc_zp_wide_mod_wp Γ h_fmpz_poly_arena_alloc)⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_alloc_qp_wp Γ h_fmpz_poly_arena_alloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_poly_commit_wp Γ h_arb_ctx_alloc h_fmpz_poly_fit_length⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_arf_set_mag_wp Γ h_mag_is_finite h_arf_zero h_bi_from_i64⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_arb_contains_wp Γ h_arb_is_finite h_arb_ctx_alloc h_arf_sub_err
      h_arf_get_mag h_mag_add h_mag_cmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_acb_contains_wp Γ h_qqbar_arb_contains⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_arb_hull_wp Γ h_arb_is_finite h_arb_indeterminate h_arb_ctx_alloc
      h_arf_add_err h_arf_sub_err h_arf_get_mag h_mag_add h_mag_mul_2exp_si h_mag_max h_arf_set
      h_mag_zero h_arb_mul_2exp_si h_mag_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_acb_hull_wp Γ h_qqbar_arb_hull⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (qqbar_arb_intersect_wp Γ h_arb_is_finite h_arb_set
      h_qqbar_arb_contains h_arb_overlaps h_arb_ctx_alloc h_qqbar_arf_set_mag h_mag_cmp
      h_arf_add_err h_arf_sub_err h_arf_cmp h_mag_max h_arf_set h_mag_zero h_arb_mul_2exp_si
      h_arf_get_mag h_mag_add h_mag_mul_2exp_si) (qqbar_arb_intersect_fin_wp Γ h_arb_is_finite
      h_arb_set h_qqbar_arb_contains h_arb_overlaps h_arb_ctx_alloc h_qqbar_arf_set_mag h_mag_cmp
      h_arf_add_err h_arf_sub_err h_arf_cmp h_mag_max h_arf_set h_mag_zero h_arb_mul_2exp_si
      h_arf_get_mag h_mag_add h_mag_mul_2exp_si)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (qqbar_acb_intersect_wp Γ h_qqbar_arb_intersect)
      (qqbar_acb_intersect_fin_wp Γ h_qqbar_arb_intersect_fin)⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_eval_poly_core_wp Γ h_acb_zero h_acb_is_finite h_acb_indeterminate
      h_arb_ctx_alloc h_acb_set h_bi_from_i64 h_bi_mul h_arb_set_fmpz h_arb_zero h_acb_mul
      h_arb_add⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_eval_poly_acb_wp Γ h_qqbar_eval_poly_core⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_eval_poly_deriv_acb_wp Γ h_qqbar_eval_poly_core⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_poly_max_bits_wp Γ h_arf_bi_bitlen⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_krawczyk_cert_wp Γ h_acb_is_finite h_arb_ctx_alloc h_acb_is_real
      h_qqbar_poly_max_bits h_qqbar_clamp_prec h_qqbar_set_mid_point h_qqbar_eval_poly_acb
      h_qqbar_eval_poly_deriv_acb h_acb_contains_zero h_acb_div h_arf_get_mag h_mag_add
      h_mag_mul_2exp_si h_mag_set_ui_2exp_si h_arf_set h_mag_set h_arf_zero h_arb_zero h_acb_one
      h_acb_sub h_acb_mul h_acb_add h_qqbar_acb_contains h_acb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_point_newton_to_box_wp Γ h_arb_ctx_alloc h_acb_is_real
      h_qqbar_poly_max_bits h_qqbar_clamp_prec h_qqbar_set_mid_point h_qqbar_krawczyk_cert
      h_qqbar_acb_contains h_acb_set h_qqbar_eval_poly_acb h_qqbar_eval_poly_deriv_acb
      h_acb_contains_zero h_acb_div h_acb_sub h_mag_zero h_arb_zero⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (qqbar_refine_enclosure_fin_wp Γ h_acb_is_finite
      h_arb_ctx_alloc h_bi_neg h_br_normalize h_acb_set_fmpq h_acb_set h_acb_is_real
      h_qqbar_poly_max_bits h_qqbar_clamp_prec h_qqbar_eval_poly_deriv_acb h_acb_contains_zero
      h_qqbar_point_newton_to_box h_arb_zero h_arf_get_mag h_mag_max h_qqbar_set_mid_point
      h_qqbar_eval_poly_acb h_acb_div h_acb_sub h_qqbar_acb_intersect_fin h_mag_cmp
      h_qqbar_acb_contains) (qqbar_refine_enclosure_pres_z_wp Γ h_acb_is_finite h_arb_ctx_alloc
      h_bi_neg h_br_normalize h_acb_set_fmpq h_acb_set h_acb_is_real h_qqbar_poly_max_bits
      h_qqbar_clamp_prec h_qqbar_eval_poly_deriv_acb h_acb_contains_zero
      h_qqbar_point_newton_to_box h_arb_zero h_arf_get_mag h_mag_max h_qqbar_set_mid_point
      h_qqbar_eval_poly_acb h_acb_div h_acb_sub h_qqbar_acb_intersect_fin h_mag_cmp
      h_qqbar_acb_contains)⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_init_wp Γ h_acb_zero⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_set_lin_poly_wp Γ h_fmpz_poly_fit_length⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_zero_wp Γ h_qqbar_set_lin_poly h_acb_zero⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_one_wp Γ h_qqbar_set_lin_poly h_acb_one⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_i_wp Γ h_fmpz_poly_fit_length h_acb_onei⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_set_wp Γ h_fmpz_poly_set h_acb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_set_si_wp Γ h_bi_from_i64 h_bi_neg h_qqbar_set_lin_poly h_acb_set_si⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_set_fmpz_wp Γ h_bi_neg h_qqbar_set_lin_poly h_arb_zero
      h_arb_set_fmpz⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_set_fmpq_wp Γ h_arb_ctx_alloc h_br_normalize h_bi_neg
      h_qqbar_set_lin_poly h_acb_set_fmpq⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_degree_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_is_rational_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_is_one_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_get_fmpq_wp Γ h_bi_neg h_br_normalize⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_get_acb_wp Γ h_acb_set h_qqbar_refine_enclosure h_acb_set_round⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_get_arb_re_wp Γ h_arb_ctx_alloc h_qqbar_get_acb h_arb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_get_arb_im_wp Γ h_acb_is_real h_arb_zero h_arb_ctx_alloc
      h_qqbar_get_acb h_arb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_poly_cert_real_wp Γ h_acb_is_real h_arb_zero h_arb_contains_zero
      h_arb_ctx_alloc h_acb_set h_qqbar_poly_max_bits h_arb_set h_arf_get_mag h_mag_add h_arf_zero
      h_mag_set h_qqbar_clamp_prec h_qqbar_eval_poly_deriv_acb h_acb_contains_zero
      h_qqbar_refine_enclosure⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_is_real_wp Γ h_acb_is_real h_arb_contains_zero h_arb_ctx_alloc
      h_acb_set h_qqbar_poly_cert_real⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_select_sqfree_factor_mod_wp Γ h_qqbar_alloc_zp_wide
      h_fmpz_poly_arena_alloc h_fmpz_poly_derivative h_fmpz_poly_gcd h_fmpz_poly_primitive_part
      h_qqbar_poly_commit h_fmpz_poly_divexact h_fmpz_poly_set h_arb_ctx_alloc
      h_qqbar_poly_max_bits h_qqbar_clamp_prec h_qqbar_eval_poly_acb h_acb_contains_zero
      h_qqbar_refine_enclosure_presZ⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_verify_factor_div_mod_wp Γ h_qqbar_alloc_zp_wide h_arb_ctx_alloc
      h_fmpz_poly_divexact h_qqbar_poly_max_bits h_qqbar_eval_poly_acb h_acb_contains_zero⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_find_exact_rat_root_mod_wp Γ h_arb_ctx_alloc h_arb_set_fmpz h_arb_mul
      h_arb_get_unique_fmpz h_br_normalize h_fmpz_poly_evaluate_fmpq⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_try_rat_root_mod_wp Γ h_arb_contains_zero h_arf_bi_bitlen
      h_qqbar_refine_enclosure h_arb_ctx_alloc h_qqbar_find_exact_rat_root h_qqbar_alloc_zp_wide
      h_bi_neg h_qqbar_set_lin_poly h_qqbar_verify_factor_div h_qqbar_poly_commit h_acb_set_fmpq⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_try_even_quad_factor_mod_wp Γ h_qqbar_alloc_zp_wide h_arf_bi_bitlen
      h_arb_ctx_alloc h_acb_mul h_arb_contains_zero h_qqbar_find_exact_rat_root h_bi_neg
      h_qqbar_verify_factor_div h_qqbar_poly_commit⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_try_complex_quad_factor_mod_wp Γ h_arb_contains_zero h_arf_bi_bitlen
      h_qqbar_alloc_zp_wide h_arb_ctx_alloc h_arb_set_fmpz h_arb_sqr h_arb_add h_arb_mul
      h_arb_mul_2exp_si h_arb_get_unique_fmpz h_bi_neg h_fmpz_poly_primitive_part
      h_qqbar_verify_factor_div h_qqbar_poly_commit⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_simplify_poly_mod_wp Γ h_fmpz_poly_primitive_part
      h_qqbar_refine_enclosure h_qqbar_select_sqfree_factor h_arb_contains_zero h_acb_is_real
      h_qqbar_poly_cert_real h_qqbar_try_rat_root h_qqbar_try_even_quad_factor
      h_qqbar_try_complex_quad_factor⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_equal_mod_wp Γ h_fmpz_poly_equal h_acb_overlaps h_qqbar_alloc_zp_wide
      h_fmpz_poly_gcd h_fmpz_poly_primitive_part h_fmpz_poly_divexact h_arb_ctx_alloc h_acb_set
      h_qqbar_poly_max_bits h_qqbar_clamp_prec h_qqbar_eval_poly_acb h_acb_contains_zero
      h_qqbar_acb_hull h_qqbar_eval_poly_deriv_acb h_qqbar_refine_enclosure⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_root_of_unity_wp Γ hTrig h_qqbar_u64_gcd h_qqbar_one h_qqbar_set_si
      h_qqbar_i h_acb_neg h_fmpz_poly_cyclotomic h_arb_ctx_alloc h_bi_from_mag1
      h_qqbar_poly_max_bits h_br_normalize h_qqbar_clamp_prec h_arb_const_pi h_arb_set_fmpq
      h_arb_mul_2exp_si h_arb_mul h_arb_zero h_acb_exp h_qqbar_eval_poly_deriv_acb
      h_acb_contains_zero h_qqbar_refine_enclosure⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_sqrt_ui_wp Γ h_qqbar_u64_isqrt h_qqbar_set_si h_bi_from_mag1
      h_fmpz_poly_fit_length h_arb_ctx_alloc h_arb_set_fmpz h_arb_sqrt h_arb_is_positive
      h_arb_zero⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_neg_wp Γ h_fmpz_poly_set h_bi_neg h_acb_neg⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_conj_wp Γ h_fmpz_poly_set h_acb_conj⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_inv_wp Γ h_qqbar_is_zero h_arb_ctx_alloc h_acb_set
      h_qqbar_alloc_zp_wide h_fmpz_poly_normalise h_fmpz_poly_primitive_part h_qqbar_poly_max_bits
      h_acb_contains_zero h_acb_inv h_qqbar_clamp_prec h_qqbar_eval_poly_deriv_acb
      h_qqbar_refine_enclosure h_qqbar_poly_commit⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_sqrt_wp Γ h_qqbar_is_zero h_qqbar_zero h_qqbar_is_one h_qqbar_one
      h_arb_ctx_alloc h_qqbar_alloc_zp_wide h_fmpz_poly_inflate h_acb_set h_qqbar_poly_cert_real
      h_qqbar_poly_max_bits h_arb_contains_zero h_acb_sqrt h_qqbar_clamp_prec
      h_qqbar_eval_poly_deriv_acb h_acb_contains_zero h_qqbar_refine_enclosure h_qqbar_poly_commit
      h_qqbar_simplify_poly⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (qqbar_bi_strip_wp Γ h_bi_divmod) (qqbar_bi_strip_oom_wp Γ
      h_bi_divmod)⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_poly_smart_scale_wp Γ h_fmpz_poly_arena_alloc h_bi_from_i64 h_bi_mul
      h_bi_cmp h_qqbar_bi_strip_oom h_bi_gcd h_bi_divmod h_fmpz_poly_pow_bi⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_poly_make_monic_scaled_wp Γ h_fmpz_poly_fit_length h_bi_mul
      h_bi_divmod⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_poly_unscale_wp Γ h_fmpz_poly_primitive_part h_fmpz_poly_fit_length
      h_bi_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_rz_to_rad_wp Γ h_qqbar_alloc_zp_wide h_fmpz_poly_derivative
      h_fmpz_poly_gcd h_fmpz_poly_divexact h_fmpz_poly_primitive_part⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_pow_ui_wp Γ h_qqbar_is_one h_qqbar_set h_qqbar_one h_qqbar_is_zero
      h_qqbar_zero h_arb_ctx_alloc h_qqbar_get_fmpq h_fmpz_poly_pow_bi h_br_normalize
      h_qqbar_set_fmpq h_qqbar_poly_smart_scale h_qqbar_alloc_zp_wide
      h_qqbar_poly_make_monic_scaled h_fmpz_poly_composed_pow_monic h_qqbar_rz_to_rad
      h_arb_set_fmpz h_acb_set h_qqbar_poly_max_bits h_qqbar_clamp_prec h_acb_pow_ui h_acb_mul_arb
      h_qqbar_eval_poly_deriv_acb h_acb_contains_zero h_qqbar_refine_enclosure
      h_qqbar_select_sqfree_factor h_qqbar_poly_unscale h_qqbar_poly_commit
      h_qqbar_simplify_poly⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_add_rat_wp Γ h_qqbar_set h_qqbar_alloc_zp_wide h_bi_neg h_bi_mul
      h_fmpz_poly_mul h_fmpz_poly_add h_fmpz_poly_primitive_part h_arb_ctx_alloc h_acb_set
      h_qqbar_poly_max_bits h_acb_set_fmpq h_acb_add h_qqbar_clamp_prec
      h_qqbar_eval_poly_deriv_acb h_acb_contains_zero h_qqbar_refine_enclosure
      h_qqbar_poly_commit⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_mul_rat_wp Γ h_qqbar_zero h_qqbar_alloc_zp_wide h_fmpz_poly_pow_bi
      h_bi_mul h_fmpz_poly_primitive_part h_arb_ctx_alloc h_acb_set h_qqbar_poly_max_bits
      h_arb_set_fmpq h_acb_mul_arb h_qqbar_clamp_prec h_qqbar_eval_poly_deriv_acb
      h_acb_contains_zero h_qqbar_refine_enclosure h_qqbar_poly_commit⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_composed_op_wp Γ h_qqbar_poly_smart_scale h_bi_mul h_bi_gcd
      h_bi_divmod h_qqbar_alloc_zp_wide h_qqbar_poly_make_monic_scaled
      h_fmpz_poly_composed_op_monic h_qqbar_rz_to_rad h_arb_ctx_alloc h_arb_set_fmpz h_acb_set
      h_qqbar_poly_max_bits h_qqbar_clamp_prec h_acb_mul h_acb_add h_acb_mul_arb
      h_qqbar_eval_poly_deriv_acb h_acb_contains_zero h_qqbar_refine_enclosure
      h_qqbar_select_sqfree_factor h_qqbar_poly_unscale h_qqbar_poly_commit
      h_qqbar_simplify_poly⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_binop_wp Γ h_arb_ctx_alloc h_qqbar_get_fmpq h_br_mul h_br_add
      h_qqbar_set_fmpq h_qqbar_mul_rat h_qqbar_add_rat h_qqbar_composed_op⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_add_wp Γ h_qqbar_is_zero h_qqbar_set h_qqbar_binop⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_mul_wp Γ h_qqbar_is_zero h_qqbar_zero h_qqbar_is_one h_qqbar_set
      h_qqbar_pow_ui h_qqbar_binop⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_derived_binop_wp Γ h_fmpz_poly_arena_alloc h_qqbar_init h_qqbar_neg
      h_qqbar_inv h_qqbar_conj h_qqbar_add h_qqbar_mul h_arb_zero h_acb_set h_qqbar_poly_commit⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_sub_wp Γ h_qqbar_zero h_qqbar_is_zero h_qqbar_set h_qqbar_neg
      h_qqbar_derived_binop⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_div_wp Γ h_qqbar_is_zero h_qqbar_zero h_qqbar_one
      h_qqbar_derived_binop⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_abs2_wp Γ h_qqbar_is_real h_qqbar_pow_ui h_qqbar_derived_binop⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_abs_wp Γ h_qqbar_is_zero h_qqbar_zero h_qqbar_is_real h_arb_ctx_alloc
      h_acb_set h_arb_contains_zero h_qqbar_refine_enclosure h_arb_is_negative h_arb_is_positive
      h_qqbar_neg h_qqbar_set h_qqbar_abs2 h_qqbar_sqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_part_equal_exact_wp Γ h_fmpz_poly_arena_alloc h_qqbar_init
      h_qqbar_conj h_qqbar_add h_qqbar_sub h_qqbar_equal⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cmp_part_wp Γ h_arb_lt h_arb_gt h_qqbar_is_real h_qqbar_equal
      h_arb_ctx_alloc h_acb_set h_qqbar_refine_enclosure h_qqbar_part_equal_exact⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cmp_re_wp Γ h_qqbar_cmp_part⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cmp_im_wp Γ h_qqbar_cmp_part⟩,
    trivial⟩

#assert_std3 qqbarTrigLaws_of_ref
#assert_std3 flintQqbarSegCert

private theorem qqbarMod_mag_sigs :
    flintMagSpecs.map SpecEntry.sig = flintMag_fns.map Fn.sig := rfl

private theorem qqbarMod_arf_sigs :
    flintArfOomSpecs.map SpecEntry.sig = flintArf_fns.map Fn.sig := rfl

theorem flintQqbarMod_sigs :
    flintQqbarModSpecs.map SpecEntry.sig = flintQqbarMod.fns.map Fn.sig := by
  simp only [flintQqbarModSpecs, flintQqbarMod, List.map_append, fmpqMatBigNumOomSpecs_sigs,
    qqbarMod_mag_sigs, qqbarMod_arf_sigs, flintArbFullSpecs_sigs, flintAcbFullSpecs_sigs,
    flintFmpzPolyQqbarSpecs_sigs, flintQqbarModuleSpecs_sigs]

/-- Closed whole-module FrameCalc soundness for all `293` functions (`44` `BigNumOom`/`BigRat` +
`30` `Mag` + `32` `ArfOom` + `44` `Arb` + `32` `Acb` + `36` `FmpzPoly` + `75` `Qqbar`) in
`flintQqbarMod` (`0` externs, `0` exits, strictly acyclic), parameterized by the `36`-row
`fmpz_poly` segment certificate (`flintFmpzPolyQqbarSegCert_of_cap`). -/
theorem flintQqbarMod_ok_of_fmpzPoly (hLaws : RealTransLaws) (hTrig : QqbarTrigLaws)
    (hFmpzPoly : SegCert fmpqMatBigNumOomSpecs flintFmpzPoly_fns flintFmpzPolyQqbarSpecs) :
    ModuleOk flintQqbarModEnv flintQqbarMod := by
  refine ModuleOk.ofCanonicalTrie flintQqbarMod_checkAcyclicTrie flintQqbarMod_allFns_wf
    (names_eq_of_sigs_eq flintQqbarMod_sigs) (fun Γ hSat => ?_)
  have hDeps : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++
      flintArbFullSpecs ++ flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs) := hSat.left
  have hQqbar : Γ.Sat flintQqbarModuleSpecs := hSat.right
  have hBmaaAcb : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++
      flintArbFullSpecs ++ flintAcbFullSpecs) := hDeps.left
  have hPoly : Γ.Sat flintFmpzPolyQqbarSpecs := hDeps.right
  have hBmaa : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++
      flintArbFullSpecs) := hBmaaAcb.left
  have hAcb : Γ.Sat flintAcbFullSpecs := hBmaaAcb.right
  have hBma : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs) := hBmaa.left
  have hArb : Γ.Sat flintArbFullSpecs := hBmaa.right
  have hBm : Γ.Sat (fmpqMatBigNumOomSpecs ++ flintMagSpecs) := hBma.left
  have hArf : Γ.Sat flintArfOomSpecs := hBma.right
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := hBm.left
  have hMag : Γ.Sat flintMagSpecs := hBm.right
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBmOrig : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs) := hBn.append hMag
  have hBmaOrig : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs) :=
    hBmOrig.append hArf
  have hBmaaOrig : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++
      flintArbFullSpecs) := hBmaOrig.append hArb
  have hBmSigs : (fmpqMatBigNumOomSpecs ++ flintMagSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns).map Fn.sig := by
    simp only [List.map_append, fmpqMatBigNumOomSpecs_sigs, qqbarMod_mag_sigs]
  have hBmaSigs : (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns).map Fn.sig := by
    simp only [List.map_append, fmpqMatBigNumOomSpecs_sigs, qqbarMod_mag_sigs, qqbarMod_arf_sigs]
  have hBmaaSigs :
      (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++
        flintArbFullSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns).map Fn.sig := by
    simp only [List.map_append, fmpqMatBigNumOomSpecs_sigs, qqbarMod_mag_sigs, qqbarMod_arf_sigs,
      flintArbFullSpecs_sigs]
  have hAcbSigs :
      (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
        flintAcbFullSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++
        flintAcb_fns).map Fn.sig := by
    simp only [List.map_append, fmpqMatBigNumOomSpecs_sigs, qqbarMod_mag_sigs, qqbarMod_arf_sigs,
      flintArbFullSpecs_sigs, flintAcbFullSpecs_sigs]
  have hPolySigs :
      (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
        flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns).map Fn.sig := by
    simp only [List.map_append, fmpqMatBigNumOomSpecs_sigs, qqbarMod_mag_sigs, qqbarMod_arf_sigs,
      flintArbFullSpecs_sigs, flintAcbFullSpecs_sigs, flintFmpzPolyQqbarSpecs_sigs]
  exact TableImpl.append_sigs
    (TableImpl.append_sigs
      (TableImpl.append_sigs
        (TableImpl.append_sigs
          (TableImpl.append_sigs
            (TableImpl.append_sigs
              (fmpqMatBigNumOomSegCert Γ (Env.Sat.nil Γ) hBnMat)
              fmpqMatBigNumOomSpecs_sigs
              (flintMagSegCert_pub Γ (Env.Sat.nil Γ) hMag))
            hBmSigs
            (flintArfOomSegCert Γ hBmOrig hArf))
          hBmaSigs
          (flintArbSegCert Γ hBmaOrig hArb))
        hBmaaSigs
        (flintAcbSegCert hLaws Γ hBmaaOrig hAcb))
      hAcbSigs
      (hFmpzPoly Γ hBnMat hPoly))
    hPolySigs
    (flintQqbarSegCert hTrig Γ hDeps hQqbar)

/-- Closed whole-module FrameCalc soundness for all `293` functions (`44` `BigNumOom`/`BigRat` +
`30` `Mag` + `32` `ArfOom` + `44` `Arb` + `32` `Acb` + `36` `FmpzPoly` + `75` `Qqbar`) in
`flintQqbarMod` (`0` externs, `0` exits, strictly acyclic). -/
theorem flintQqbarMod_ok (hLaws : RealTransLaws) (hTrig : QqbarTrigLaws) :
    ModuleOk flintQqbarModEnv flintQqbarMod :=
  flintQqbarMod_ok_of_fmpzPoly hLaws hTrig flintFmpzPolyQqbarSegCert

#assert_std3 flintQqbarMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
