/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CalciumModule
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.RealTransBase
import LeanQbe.T.Examples.Flint.Proofs.RealTrans
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.Flint.Proofs.AcbModule
import LeanQbe.T.Examples.Flint.Proofs.QqbarModule
import LeanQbe.T.Examples.Flint.Proofs.CaArith
import LeanQbe.T.Examples.Flint.Proofs.CaArithInv
import LeanQbe.T.Examples.Flint.Proofs.CaArithOps
import LeanQbe.T.Examples.Flint.Proofs.CaCore
import LeanQbe.T.Examples.Flint.Proofs.CaDecide
import LeanQbe.T.Examples.Flint.Proofs.CaDecideLog
import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Examples.Flint.Proofs.CaFieldEval
import LeanQbe.T.Examples.Flint.Proofs.CaFieldEvalExt
import LeanQbe.T.Examples.Flint.Proofs.CaFieldIdeal
import LeanQbe.T.Examples.Flint.Proofs.CaFieldIdealBuild
import LeanQbe.T.Examples.Flint.Proofs.CaFieldJoin
import LeanQbe.T.Examples.Flint.Proofs.CaFieldLift
import LeanQbe.T.Examples.Flint.Proofs.CaFieldMpoly
import LeanQbe.T.Examples.Flint.Proofs.CaFieldNf
import LeanQbe.T.Examples.Flint.Proofs.CaFieldOps
import LeanQbe.T.Examples.Flint.Proofs.CaFieldReg
import LeanQbe.T.Examples.Flint.Proofs.CaFieldRescale
import LeanQbe.T.Examples.Flint.Proofs.CaFieldVieta
import LeanQbe.T.Examples.Flint.Proofs.CaInv
import LeanQbe.T.Examples.Flint.Proofs.CaMat
import LeanQbe.T.Examples.Flint.Proofs.CaMatDet
import LeanQbe.T.Examples.Flint.Proofs.CaMatDft
import LeanQbe.T.Examples.Flint.Proofs.CaMatEig
import LeanQbe.T.Examples.Flint.Proofs.CaMatOps
import LeanQbe.T.Examples.Flint.Proofs.CaMatSpec
import LeanQbe.T.Examples.Flint.Proofs.CaPoly
import LeanQbe.T.Examples.Flint.Proofs.CaPolyOps
import LeanQbe.T.Examples.Flint.Proofs.CaSqrt
import LeanQbe.T.Examples.Flint.Proofs.CaSqrtExt
import LeanQbe.T.Examples.Flint.Proofs.CaSqrtMain
import LeanQbe.T.Examples.Flint.Proofs.CaSqrtOps
import LeanQbe.T.Examples.Flint.Proofs.CaSqrtUnity
import LeanQbe.T.Examples.Flint.Proofs.CaTrans
import LeanQbe.T.Examples.Flint.Proofs.CaTransExp
import LeanQbe.T.Examples.Flint.Proofs.CaTransExpMain
import LeanQbe.T.Examples.Flint.Proofs.CaTransLog
import LeanQbe.T.Examples.Flint.Proofs.CaTransLogMain
import LeanQbe.T.Examples.Flint.Proofs.CaTransOps
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc

/-!
# Closed Segment & Acyclicity Certificate for FLINT / Calcium (`Proofs/CaModule.lean`)

Assembles all `110` FLINT / Calcium C0 FrameCalc WP proofs (`32` `CaField` + `57` `Ca` + `8`
`CaPoly` + `13` `CaMat`) together with the `491`-function whole-module well-formedness &
acyclicity proofs:
* `caTransLaws_of_ref : RealRefSpec → CaTransLaws` (`#assert_std3`)
* `flintCa_allFns_wf : AllFns Fn.Wf (flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++
    flintCaMat_fns)` (`110` fns)
* `flintCaFullSpecs_sigs : flintCaFullSpecs.map SpecEntry.sig = ...` (`rfl`)
* `flintCaSegCert : CaTransLaws → SegCert CaDeps.caDepsSpecs ... flintCaFullSpecs` (`#assert_std3`,
  all `110` Calcium functions in exact declaration order verbatim)
* `flintCalciumModule_allFns_wf : AllFns Fn.Wf flintCalciumModule.fns` (`491` fns)
* `flintCalciumModule_checkAcyclicTrie : flintCalciumModule.checkAcyclicTrie = true`
  (`decide +kernel`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Src.CaPoly
open LeanQbe.T.Examples.Flint.Src.CaMat
open LeanQbe.T.Examples.Flint.Src.CalciumModule
open LeanQbe.T.Examples.Flint.Spec

public section

/-- Construct `CaTransLaws` directly from `RealRefSpec` (`<= std3`, zero `sorry`). -/
theorem caTransLaws_of_ref (hRef : RealRefSpec) : CaTransLaws where
  cPi_gt_three := (rt_cPi_bounds hRef).1
  cExp_zero := rt_cExp_zero hRef
  cExp_pos := rt_cExp_pos hRef
  cExp_add := rt_cExp_add hRef
  cSin_zero := rt_cSin_zero hRef
  cCos_zero := rt_cCos_zero hRef
  cSin_neg := rt_cSin_neg hRef
  cCos_neg := rt_cCos_neg hRef
  cSin_cCos_add := rt_cSin_cCos_add hRef
  cSin_cCos_half_pi := rt_cSin_cCos_half_pi hRef
  cSin_pos_of_pos_lt_pi := by
    intro θ h0 hlt
    rcases CReal.le_total θ (CReal.ofRat (1 / 2) * cPi) with hle | hge
    · by_cases heq : θ = CReal.ofRat (1 / 2) * cPi
      · rw [heq, (rt_cSin_cCos_half_pi hRef).1]; exact CReal.zero_lt_one
      · exact (rt_cSin_cCos_pos_quad1 hRef h0 ⟨hle, heq⟩).1
    · by_cases heq : θ = CReal.ofRat (1 / 2) * cPi
      · rw [heq, (rt_cSin_cCos_half_pi hRef).1]; exact CReal.zero_lt_one
      · let s : CReal := cPi - θ
        have hhalf : CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi := by
          rw [← CReal.add_mul, ← CReal.ofRat_add, show (1 / 2 : Rat) + 1 / 2 = 1 by grind,
            CReal.ofRat_one, CReal.one_mul]
        have hs0 : (0 : CReal) < s := by dsimp only [s]; grind
        have hs1 : s < CReal.ofRat (1 / 2) * cPi := by
          refine ⟨by dsimp only [s]; grind, fun heq' => heq ?_⟩
          dsimp only [s] at heq'; grind
        have hsin : cSin θ = cSin s := by
          have hadd := (rt_cSin_cCos_add hRef cPi (-s)).1
          have hpi := rt_cSin_cCos_pi hRef
          rw [show cPi + -s = θ by dsimp only [s]; grind, hpi.1, hpi.2,
            rt_cSin_neg hRef] at hadd
          grind
        rw [hsin]
        exact (rt_cSin_cCos_pos_quad1 hRef hs0 hs1).1
  cLog_cExp := rt_cLog_cExp hRef
  cExp_cLog := fun _ hx => rt_cExp_cLog hRef hx
  cLog_two := rt_cLog_two hRef
  cAtan_zero := rt_cAtan_zero hRef
  cAtan_neg := rt_cAtan_neg hRef
  cAtan_lt_half_pi := by
    intro x
    have hle := rt_cAtan_le_half_pi hRef x
    refine ⟨hle, fun heq => ?_⟩
    have hcos := (rt_cSin_cCos_cAtan hRef x).2
    rw [heq, (rt_cSin_cCos_half_pi hRef).2] at hcos
    have h1x : (0 : CReal) < 1 + x * x := by have := CReal.sq_nonneg x; grind
    have hsq_ne : cSqrt (1 + x * x) ≠ 0 := by
      intro h0
      have hmul := cSqrt_mul_self h1x.1
      rw [h0, CReal.zero_mul] at hmul
      exact h1x.2 hmul
    have hmul := congrArg (· * cSqrt (1 + x * x)) hcos
    rw [CReal.zero_mul, CReal.div_eq_mul_inv, CReal.one_mul,
      CReal.inv_mul_cancel hsq_ne] at hmul
    exact CReal.zero_lt_one.2 hmul
  cSin_cCos_cAtan := rt_cSin_cCos_cAtan hRef

/-- Well-formedness of all `107` FLINT / Calcium C0 functions (`CaField ++ Ca ++ CaPoly ++
CaMat`). -/
theorem flintCa_allFns_wf :
    AllFns Fn.Wf (flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns) := by
  simp only [AllFns, flintCaField_fns, flintCa_fns, flintCaPoly_fns,
    flintCaMat_fns, List.cons_append, List.nil_append]

  exact ⟨
    ca_field_arena_alloc_wf, ca_init_wf, ca_copy_struct_wf, ca_structural_equal_wf,
    ca_ctx_init_wf, ca_ctx_set_option_wf, ca_ext_copy_qqbar_wf, ca_ctx_ext_find_or_add_const_wf,
    ca_ctx_ext_find_or_add_qqbar_wf, ca_ctx_ext_find_or_add_unary_wf, ca_ctx_field_qq_wf,
    ca_ctx_field_nf_from_ext_wf, ca_field_var_pos_wf, ca_mpoly_remap_wf,
    ca_mpoly_from_fmpz_poly_var_wf, ca_arg_to_integral_mpoly_wf,
    ca_field_build_ideal_algebraic_wf, ca_collect_exts_desc_wf, ca_ctx_field_mpoly_from_exts_wf,
    ca_field_build_ideal_vieta_wf, ca_reduce_in_field_wf, ca_bi_pow_u64_wf,
    ca_mpoly_homog_scale_wf, ca_mpoly_q_rescale_wf, ca_lift_to_field_wf, ca_field_join_wf,
    ca_eval_fmpz_poly_acb_wf, ca_qqbar_refine_acb_wf, ca_eval_mpoly_from_cached_wf,
    ca_eval_ca_from_cached_wf, ca_field_eval_ext_acb_wf, ca_eval_acb_wf, ca_zero_wf, ca_one_wf,
    ca_set_wf, ca_set_si_wf, ca_set_fmpz_wf, ca_set_fmpq_wf, ca_get_fmpq_wf, ca_get_acb_wf,
    ca_set_ext_gen_wf, ca_set_qqbar_wf, ca_i_wf, ca_pi_wf, ca_log2_const_wf, ca_neg_wf,
    ca_addsub_wf, ca_add_wf, ca_sub_wf, ca_mul_wf, ca_sqr_wf, ca_inv_quad_monomial_fast_wf,
    ca_inv_wf, ca_div_wf, ca_add_si_wf, ca_sub_si_wf, ca_mul_si_wf, ca_div_si_wf, ca_pow_ui_wf,
    ca_pow_si_wf, ca_conj_ext_gen_wf, ca_eval_mpoly_ca_wf, ca_conj_wf, ca_re_wf, ca_im_wf,
    ca_abs2_wf, ca_bi_isqrt_exact_wf, ca_br_sqrt_exact_wf, ca_sqrt_squarefree_int_wf,
    ca_sqrt_pos_int_wf, ca_sqrt_rat_wf, ca_certify_sqrt_sign_wf, ca_sqrt_denest_nf_wf,
    ca_sqrt_wf, ca_abs_wf, ca_root_of_unity_wf, ca_exp_single_wf, ca_exp_wf, ca_cos_wf,
    ca_sin_wf, ca_log_add_pos_int_wf, ca_log_wf, ca_atan_wf, ca_atanh_wf, ca_ext_is_i_wf,
    ca_check_log_lincomb_zero_cand_wf, ca_simplify_logs_is_zero_wf, ca_check_is_zero_wf,
    ca_check_equal_wf, ca_poly_fit_length_wf, ca_poly_normalise_wf, ca_poly_zero_wf,
    ca_poly_one_wf, ca_poly_set_wf, ca_poly_mul_wf, ca_poly_set_roots_wf, ca_poly_evaluate_wf,
    ca_mat_zero_wf, ca_mat_one_wf, ca_mat_set_wf, ca_mat_hilbert_wf, ca_mat_dft_wf,
    ca_mat_mul_wf, ca_mat_sub_wf, ca_mat_trace_wf, ca_mat_is_fmpq_wf, ca_mat_to_fmpq_mat_wf,
    ca_mat_det_wf, ca_mat_charpoly_wf, ca_mat_eigenvalues_wf, trivial⟩

/-- Exact signature alignment between `flintCaFullSpecs` (`107` rows) and
`flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns`. -/
theorem flintCaFullSpecs_sigs :
    flintCaFullSpecs.map SpecEntry.sig =
      (flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns).map Fn.sig := rfl

private theorem flintFmpzPoly_allFns_wf_ca : AllFns Fn.Wf flintFmpzPoly_fns := by
  simp only [AllFns, flintFmpzPoly_fns]
  exact ⟨fmpz_poly_arena_alloc_wf, fmpz_poly_fit_length_wf, fmpz_poly_pow_bi_wf,
    fmpz_poly_normalise_wf, fmpz_poly_zero_wf, fmpz_poly_one_wf, fmpz_poly_set_si_wf,
    fmpz_poly_set_wf, fmpz_poly_is_zero_wf, fmpz_poly_equal_wf, fmpz_poly_neg_wf,
    fmpz_poly_add_wf, fmpz_poly_sub_wf, fmpz_poly_scalar_mul_fmpz_wf,
    fmpz_poly_scalar_divexact_fmpz_wf, fmpz_poly_mul_wf, fmpz_poly_content_wf,
    fmpz_poly_primitive_part_wf, fmpz_poly_derivative_wf, fmpz_poly_pseudo_rem_wf,
    fmpz_poly_divexact_wf, fmpz_poly_nmod_pow_wf, fmpz_poly_is_prime31_wf,
    fmpz_poly_bi_mod_p_wf, fmpz_poly_nmod_gcd_wf, fmpz_poly_gcd_modular_wf,
    fmpz_poly_gcd_wf, fmpz_poly_inflate_wf, fmpz_poly_cyclotomic_wf,
    fmpz_poly_evaluate_fmpq_wf, fmpz_poly_resultant_wf, fmpz_poly_power_sums_naive_wf,
    fmpz_poly_power_sums_to_poly_wf, fmpz_poly_mulmod_monic_wf,
    fmpz_poly_composed_pow_monic_wf, fmpz_poly_composed_op_monic_wf, trivial⟩

private theorem flintFmpqPoly_allFns_wf_ca : AllFns Fn.Wf flintFmpqPoly_fns := by
  simp only [AllFns, flintFmpqPoly_fns]
  exact ⟨fmpq_poly_arena_alloc_wf, fmpq_poly_fit_length_wf, fmpq_poly_pow_bi_wf,
    fmpq_poly_normalise_wf, fmpq_poly_canonicalise_wf, fmpq_poly_zero_wf, fmpq_poly_one_wf,
    fmpq_poly_is_zero_wf, fmpq_poly_equal_wf, fmpq_poly_set_wf, fmpq_poly_neg_wf,
    fmpq_poly_make_monic_wf, fmpq_poly_add_wf, fmpq_poly_sub_wf, fmpq_poly_mul_wf,
    fmpq_poly_divrem_wf, fmpq_poly_rem_wf, fmpq_poly_alloc_temp_wf, fmpq_poly_gcd_wf,
    fmpq_poly_scale_frac_wf, fmpq_poly_xgcd_wf, fmpq_poly_invmod_wf, trivial⟩

private theorem flintFmpqMat_allFns_wf_ca : AllFns Fn.Wf flintFmpqMat_fns := by
  simp only [AllFns, flintFmpqMat_fns]
  exact ⟨fmpq_mat_arena_alloc_wf, fmpq_mat_poly_fit_length_wf, fmpq_mat_poly_canonicalise_wf,
    fmpq_mat_zero_wf, fmpq_mat_one_wf, fmpq_mat_set_wf, fmpq_mat_equal_wf, fmpq_mat_hilbert_wf,
    fmpq_mat_mul_wf, fmpq_mat_trace_wf, fmpq_mat_det_wf, fmpq_mat_charpoly_wf, trivial⟩

private theorem flintFmpzMpoly_allFns_wf_ca : AllFns Fn.Wf flintFmpzMpoly_fns := by
  simp only [AllFns, flintFmpzMpoly_fns]
  exact ⟨fmpz_mpoly_arena_alloc_wf, mpoly_exp_cmp_wf, mpoly_exp_copy_wf, mpoly_exp_zero_wf,
    mpoly_exp_is_zero_wf, mpoly_exp_divides_wf, mpoly_exp_add_wf, mpoly_exp_sub_wf,
    fmpz_mpoly_fit_length_wf, fmpz_mpoly_alloc_temp_wf, fmpz_mpoly_push_term_wf,
    fmpz_mpoly_zero_wf, fmpz_mpoly_one_wf, fmpz_mpoly_set_si_wf, fmpz_mpoly_set_wf,
    fmpz_mpoly_is_zero_wf, fmpz_mpoly_is_one_wf, fmpz_mpoly_equal_wf, fmpz_mpoly_content_wf,
    fmpz_mpoly_scalar_divexact_fmpz_wf, fmpz_mpoly_sort_combine_wf, fmpz_mpoly_neg_wf,
    fmpz_mpoly_addsub_wf, fmpz_mpoly_add_wf, fmpz_mpoly_sub_wf, fmpz_mpoly_mul_wf,
    fmpz_mpoly_mul_term_wf, fmpz_mpoly_divexact_wf, fmpz_mpoly_divrem_ideal_monic_wf,
    fmpz_mpoly_primitive_part_inplace_wf, fmpz_mpoly_gcd_univar_wf, fmpz_mpoly_q_is_zero_wf,
    fmpz_mpoly_q_zero_wf, fmpz_mpoly_q_one_wf, fmpz_mpoly_q_set_wf,
    fmpz_mpoly_q_canonicalise_wf, fmpz_mpoly_q_alloc_temp_wf, fmpz_mpoly_q_addsub_wf,
    fmpz_mpoly_q_add_wf, fmpz_mpoly_q_sub_wf, fmpz_mpoly_q_mul_wf, fmpz_mpoly_q_inv_wf,
    fmpz_mpoly_q_div_wf, trivial⟩

private theorem flintQqbarRoots_allFns_wf_ca : AllFns Fn.Wf flintQqbarRoots_fns := by
  simp only [AllFns, flintQqbarRoots_fns]
  exact ⟨qqbar_cmp_root_order_wf, qqbar_fmpq_poly_to_sqfree_z_wf,
    qqbar_cauchy_bound_pow2_wf, qqbar_eval_zpoly_sgn_wf, qqbar_sturm_build_wf,
    qqbar_sturm_var_wf, qqbar_br_mid_wf, qqbar_pull_endpoint_wf,
    qqbar_bisect_refine_real_wf, qqbar_sturm_push_wf, qqbar_sturm_isolate_dfs_wf,
    qqbar_roots_fmpq_poly_real_cert_wf, qqbar_aberth_isolate_all_wf,
    qqbar_swap_elem_wf, qqbar_roots_fmpq_poly_wf, trivial⟩

/-- Well-formedness of all `488` functions in `flintCalciumModule`. -/
theorem flintCalciumModule_allFns_wf : AllFns Fn.Wf flintCalciumModule.fns := by
  have h1 : AllFns Fn.Wf
      ((((((((((bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns) ++
        flintFmpzPoly_fns) ++ flintFmpqPoly_fns) ++ flintFmpqMat_fns) ++ flintFmpzMpoly_fns) ++
        flintQqbar_fns) ++ flintQqbarRoots_fns) ++
        (flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns)))) :=
    AllFns.append (AllFns.append (AllFns.append (AllFns.append (AllFns.append (AllFns.append
      (AllFns.append flintAcbMod_allFns_wf flintFmpzPoly_allFns_wf_ca)
      flintFmpqPoly_allFns_wf_ca) flintFmpqMat_allFns_wf_ca) flintFmpzMpoly_allFns_wf_ca)
      flintQqbar_allFns_wf) flintQqbarRoots_allFns_wf_ca) flintCa_allFns_wf
  simpa only [flintCalciumModule, flintCalciumFns, List.append_assoc] using h1

/-- Strictly acyclic call-graph certification for all `488` functions in `flintCalciumModule`. -/
theorem flintCalciumModule_checkAcyclicTrie : flintCalciumModule.checkAcyclicTrie = true := by
  decide +kernel

private theorem has_dep_at {Γ : Env} (h : Γ.Sat CaDeps.caDepsSpecs) (i : Nat)
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : CaDeps.caDepsSpecs[i]? = some ⟨nm, as, rs, S, false⟩) : Γ.Has nm S :=
  h.has_of_noExit_false (List.mem_of_getElem? hi) rfl

private theorem has_own_at {Γ : Env} {tbl : List SpecEntry} (h : Γ.Sat tbl) (i : Nat)
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : tbl[i]? = some ⟨nm, as, rs, S, false⟩) : Γ.Has nm S :=
  h.has_of_noExit_false (List.mem_of_getElem? hi) rfl

private theorem caFieldTableImpl (Γ : Env)
    (hDeps : Γ.Sat CaDeps.caDepsSpecs) (hFld : Γ.Sat flintCaFieldFullSpecs) :
    TableImpl Γ flintCaField_fns flintCaFieldFullSpecs := by
  have d_bi_cmp : Γ.Has "bi_cmp" biCmpSpec :=
    has_dep_at hDeps 2 rfl
  have d_bi_mul : Γ.Has "bi_mul" biMulOomSpec :=
    has_dep_at hDeps 6 rfl
  have d_br_normalize : Γ.Has "br_normalize" brNormalizeOomSpec :=
    has_dep_at hDeps 9 rfl
  have d_fmpz_poly_set : Γ.Has "fmpz_poly_set" CaDeps.fmpzPolySetFromReadsSpec :=
    has_dep_at hDeps 15 rfl
  have d_fmpz_poly_equal : Γ.Has "fmpz_poly_equal" CaDeps.fmpzPolyEqualReadsSpec :=
    has_dep_at hDeps 16 rfl
  have d_fmpz_poly_derivative : Γ.Has "fmpz_poly_derivative" CaDeps.fmpzPolyDerivCtxSpec :=
    has_dep_at hDeps 17 rfl
  have d_fmpq_poly_zero : Γ.Has "fmpq_poly_zero" CaDeps.fmpqPolyZeroSpec :=
    has_dep_at hDeps 19 rfl
  have d_fmpq_poly_one : Γ.Has "fmpq_poly_one" CaDeps.fmpqPolyOneSpec :=
    has_dep_at hDeps 20 rfl
  have d_fmpq_poly_equal : Γ.Has "fmpq_poly_equal" CaDeps.fmpqPolyEqualReadsSpec :=
    has_dep_at hDeps 21 rfl
  have d_fmpq_poly_set : Γ.Has "fmpq_poly_set" CaDeps.fmpqPolySetReadsSpec :=
    has_dep_at hDeps 22 rfl
  have d_fmpq_poly_make_monic : Γ.Has "fmpq_poly_make_monic" CaDeps.fmpqPolyMakeMonicRawSpec :=
    has_dep_at hDeps 23 rfl
  have d_fmpq_poly_rem : Γ.Has "fmpq_poly_rem" CaDeps.fmpqPolyRemSpec :=
    has_dep_at hDeps 28 rfl
  have d_fmpz_mpoly_fit_length : Γ.Has "fmpz_mpoly_fit_length" CaDeps.fmpzMpolyFitLengthSpec :=
    has_dep_at hDeps 32 rfl
  have d_fmpz_mpoly_one : Γ.Has "fmpz_mpoly_one" CaDeps.fmpzMpolyOneSpec :=
    has_dep_at hDeps 33 rfl
  have d_fmpz_mpoly_is_one : Γ.Has "fmpz_mpoly_is_one" CaDeps.fmpzMpolyIsOneReadsSpec :=
    has_dep_at hDeps 35 rfl
  have d_fmpz_mpoly_equal : Γ.Has "fmpz_mpoly_equal" CaDeps.fmpzMpolyEqualReadsSpec :=
    has_dep_at hDeps 36 rfl
  have d_fmpz_mpoly_sort_combine :
      Γ.Has "fmpz_mpoly_sort_combine" CaDeps.fmpzMpolySortCombineSpec :=
    has_dep_at hDeps 37 rfl
  have d_fmpz_mpoly_add : Γ.Has "fmpz_mpoly_add" CaDeps.fmpzMpolyAddSpec :=
    has_dep_at hDeps 39 rfl
  have d_fmpz_mpoly_sub : Γ.Has "fmpz_mpoly_sub" CaDeps.fmpzMpolySubSpec :=
    has_dep_at hDeps 40 rfl
  have d_fmpz_mpoly_mul_term : Γ.Has "fmpz_mpoly_mul_term" CaDeps.fmpzMpolyMulTermSpec :=
    has_dep_at hDeps 42 rfl
  have d_fmpz_mpoly_divrem_ideal_monic :
      Γ.Has "fmpz_mpoly_divrem_ideal_monic" CaDeps.fmpzMpolyDivremIdealSpec :=
    has_dep_at hDeps 43 rfl
  have d_fmpz_mpoly_q_set : Γ.Has "fmpz_mpoly_q_set" CaDeps.fmpzMpolyQSetReadsSpec :=
    has_dep_at hDeps 44 rfl
  have d_fmpz_mpoly_q_canonicalise :
      Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec :=
    has_dep_at hDeps 45 rfl
  have d_mag_zero : Γ.Has "mag_zero" magZeroSpec :=
    has_dep_at hDeps 51 rfl
  have d_arb_zero : Γ.Has "arb_zero" arbZeroSpec :=
    has_dep_at hDeps 52 rfl
  have d_arb_set_fmpz : Γ.Has "arb_set_fmpz" CaDeps.arbSetFmpzSpec :=
    has_dep_at hDeps 55 rfl
  have d_arb_const_pi : Γ.Has "arb_const_pi" CaDeps.arbConstPiSpec :=
    has_dep_at hDeps 62 rfl
  have d_arb_const_log2 : Γ.Has "arb_const_log2" CaDeps.arbConstLog2Spec :=
    has_dep_at hDeps 63 rfl
  have d_acb_zero : Γ.Has "acb_zero" CaDeps.acbZeroSpec :=
    has_dep_at hDeps 67 rfl
  have d_acb_indeterminate : Γ.Has "acb_indeterminate" CaDeps.acbIndetSpec :=
    has_dep_at hDeps 70 rfl
  have d_acb_set : Γ.Has "acb_set" CaDeps.acbSetReadsSpec :=
    has_dep_at hDeps 71 rfl
  have d_acb_set_fmpq : Γ.Has "acb_set_fmpq" CaDeps.acbSetFmpqCtxSpec :=
    has_dep_at hDeps 72 rfl
  have d_acb_contains_zero : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec :=
    has_dep_at hDeps 73 rfl
  have d_acb_overlaps : Γ.Has "acb_overlaps" CaDeps.acbOverlapsReadsSpec :=
    has_dep_at hDeps 74 rfl
  have d_acb_is_real : Γ.Has "acb_is_real" CaDeps.acbIsRealSpec :=
    has_dep_at hDeps 75 rfl
  have d_acb_add : Γ.Has "acb_add" CaDeps.acbAddSpec :=
    has_dep_at hDeps 77 rfl
  have d_acb_sub : Γ.Has "acb_sub" CaDeps.acbSubSpec :=
    has_dep_at hDeps 78 rfl
  have d_acb_mul : Γ.Has "acb_mul" CaDeps.acbMulSpec :=
    has_dep_at hDeps 79 rfl
  have d_acb_mul_arb : Γ.Has "acb_mul_arb" CaDeps.acbMulArbCtxSpec :=
    has_dep_at hDeps 80 rfl
  have d_acb_div : Γ.Has "acb_div" CaDeps.acbDivSpec :=
    has_dep_at hDeps 81 rfl
  have d_acb_pow_ui : Γ.Has "acb_pow_ui" CaDeps.acbPowUiCtxSpec :=
    has_dep_at hDeps 82 rfl
  have d_acb_sqrt : Γ.Has "acb_sqrt" CaDeps.acbSqrtSpec :=
    has_dep_at hDeps 83 rfl
  have d_acb_exp : Γ.Has "acb_exp" CaDeps.acbExpSpec :=
    has_dep_at hDeps 84 rfl
  have d_acb_log : Γ.Has "acb_log" CaDeps.acbLogSpec :=
    has_dep_at hDeps 85 rfl
  have d_qqbar_equal : Γ.Has "qqbar_equal" CaDeps.qqbarEqualCtxSpec :=
    has_dep_at hDeps 87 rfl
  have c_ca_field_arena_alloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec :=
    has_own_at hFld 0 rfl
  have c_ca_init : Γ.Has "ca_init" caInitFullSpec :=
    has_own_at hFld 1 rfl
  have c_ca_copy_struct : Γ.Has "ca_copy_struct" caCopyStructFullSpec :=
    has_own_at hFld 2 rfl
  have c_ca_structural_equal : Γ.Has "ca_structural_equal" caStructuralEqualFullSpec :=
    has_own_at hFld 3 rfl
  have c_ca_ext_copy_qqbar : Γ.Has "ca_ext_copy_qqbar" caExtCopyQqbarFullSpec :=
    has_own_at hFld 6 rfl
  have c_ca_field_var_pos : Γ.Has "ca_field_var_pos" caFieldVarPosFullSpec :=
    has_own_at hFld 12 rfl
  have c_ca_mpoly_remap : Γ.Has "ca_mpoly_remap" caMpolyRemapFullSpec :=
    has_own_at hFld 13 rfl
  have c_ca_mpoly_from_fmpz_poly_var :
      Γ.Has "ca_mpoly_from_fmpz_poly_var" caMpolyFromFmpzPolyVarFullSpec :=
    has_own_at hFld 14 rfl
  have c_ca_arg_to_integral_mpoly :
      Γ.Has "ca_arg_to_integral_mpoly" caArgToIntegralMpolyFullSpec :=
    has_own_at hFld 15 rfl
  have c_ca_field_build_ideal_algebraic :
      Γ.Has "ca_field_build_ideal_algebraic" caFieldBuildIdealAlgebraicFullSpec :=
    has_own_at hFld 16 rfl
  have c_ca_collect_exts_desc : Γ.Has "ca_collect_exts_desc" caCollectExtsDescFullSpec :=
    has_own_at hFld 17 rfl
  have c_ca_ctx_field_mpoly_from_exts :
      Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec :=
    has_own_at hFld 18 rfl
  have c_ca_bi_pow_u64 : Γ.Has "ca_bi_pow_u64" caBiPowU64FullSpec :=
    has_own_at hFld 21 rfl
  have c_ca_mpoly_homog_scale : Γ.Has "ca_mpoly_homog_scale" caMpolyHomogScaleFullSpec :=
    has_own_at hFld 22 rfl
  have c_ca_mpoly_q_rescale : Γ.Has "ca_mpoly_q_rescale" caMpolyQRescaleFullSpec :=
    has_own_at hFld 23 rfl
  have c_ca_eval_fmpz_poly_acb : Γ.Has "ca_eval_fmpz_poly_acb" caEvalFmpzPolyAcbFullSpec :=
    has_own_at hFld 26 rfl
  have c_ca_qqbar_refine_acb : Γ.Has "ca_qqbar_refine_acb" caQqbarRefineAcbFullSpec :=
    has_own_at hFld 27 rfl
  have c_ca_eval_mpoly_from_cached :
      Γ.Has "ca_eval_mpoly_from_cached" caEvalMpolyFromCachedFullSpec :=
    has_own_at hFld 28 rfl
  have c_ca_eval_ca_from_cached : Γ.Has "ca_eval_ca_from_cached" caEvalCaFromCachedFullSpec :=
    has_own_at hFld 29 rfl
  have c_ca_field_eval_ext_acb : Γ.Has "ca_field_eval_ext_acb" caFieldEvalExtAcbFullSpec :=
    has_own_at hFld 30 rfl
  simp only [TableImpl, flintCaField_fns, flintCaFieldFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, ca_field_arena_alloc_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_copy_struct_wp Γ c_ca_init d_fmpq_poly_set d_fmpz_mpoly_q_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_structural_equal_wp Γ d_bi_cmp d_fmpq_poly_equal d_fmpz_mpoly_equal⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ctx_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ctx_set_option_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ext_copy_qqbar_wp Γ d_fmpz_poly_set d_acb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ctx_ext_find_or_add_const_wp Γ d_acb_indeterminate⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ctx_ext_find_or_add_qqbar_wp Γ d_fmpz_poly_equal d_qqbar_equal
      c_ca_ext_copy_qqbar d_acb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ctx_ext_find_or_add_unary_wp Γ c_ca_structural_equal c_ca_init
      c_ca_copy_struct d_acb_indeterminate⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ctx_field_qq_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ctx_field_nf_from_ext_wp Γ c_ca_field_arena_alloc d_fmpq_poly_make_monic⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_field_var_pos_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mpoly_remap_wp Γ d_fmpz_mpoly_fit_length c_ca_field_arena_alloc
      c_ca_field_var_pos d_fmpz_mpoly_sort_combine⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mpoly_from_fmpz_poly_var_wp Γ d_fmpz_mpoly_fit_length⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_arg_to_integral_mpoly_wp Γ d_bi_cmp d_fmpz_mpoly_fit_length
      c_ca_field_var_pos c_ca_field_arena_alloc c_ca_mpoly_from_fmpz_poly_var d_fmpz_mpoly_is_one
      c_ca_mpoly_remap⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_field_build_ideal_algebraic_wp Γ c_ca_field_arena_alloc d_bi_cmp
      c_ca_mpoly_from_fmpz_poly_var c_ca_arg_to_integral_mpoly d_fmpz_mpoly_fit_length
      d_fmpz_mpoly_sub⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_collect_exts_desc_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ctx_field_mpoly_from_exts_wp Γ c_ca_field_arena_alloc
      c_ca_collect_exts_desc c_ca_field_build_ideal_algebraic⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_field_build_ideal_vieta_wp Γ d_bi_cmp c_ca_field_arena_alloc d_bi_mul
      d_fmpz_mpoly_one d_fmpz_mpoly_mul_term d_fmpz_mpoly_add⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_reduce_in_field_wp Γ d_fmpq_poly_rem d_br_normalize
      d_fmpz_mpoly_divrem_ideal_monic d_fmpz_mpoly_q_canonicalise⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_bi_pow_u64_wp Γ d_bi_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mpoly_homog_scale_wp Γ c_ca_bi_pow_u64 d_bi_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mpoly_q_rescale_wp Γ d_bi_cmp c_ca_mpoly_homog_scale⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_lift_to_field_wp Γ c_ca_copy_struct c_ca_field_arena_alloc c_ca_init
      d_fmpq_poly_zero d_fmpq_poly_one d_fmpz_mpoly_one d_fmpz_mpoly_fit_length c_ca_field_var_pos
      c_ca_mpoly_from_fmpz_poly_var c_ca_mpoly_q_rescale d_fmpz_mpoly_q_canonicalise
      c_ca_mpoly_remap⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_field_join_wp Γ c_ca_field_arena_alloc c_ca_ctx_field_mpoly_from_exts⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_eval_fmpz_poly_acb_wp Γ d_acb_zero c_ca_field_arena_alloc d_arb_set_fmpz
      d_arb_zero d_acb_mul d_acb_add d_acb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_qqbar_refine_acb_wp Γ c_ca_field_arena_alloc d_fmpz_poly_derivative
      d_acb_set d_mag_zero c_ca_eval_fmpz_poly_acb d_acb_contains_zero d_acb_div d_acb_sub
      d_acb_overlaps d_acb_is_real⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_eval_mpoly_from_cached_wp Γ d_acb_zero c_ca_field_arena_alloc
      d_arb_set_fmpz d_arb_zero d_acb_mul_arb d_acb_pow_ui d_acb_mul d_acb_add d_acb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_eval_ca_from_cached_wp Γ d_acb_indeterminate d_acb_set_fmpq
      c_ca_field_arena_alloc c_ca_eval_fmpz_poly_acb d_arb_set_fmpz d_arb_zero d_acb_div
      c_ca_eval_mpoly_from_cached⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_field_eval_ext_acb_wp Γ c_ca_field_arena_alloc d_arb_const_pi d_arb_zero
      d_arb_const_log2 c_ca_qqbar_refine_acb c_ca_eval_ca_from_cached d_acb_exp d_acb_log
      d_acb_sqrt d_acb_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_eval_acb_wp Γ d_acb_indeterminate c_ca_field_arena_alloc
      c_ca_field_eval_ext_acb c_ca_eval_ca_from_cached⟩,
    trivial⟩

private theorem caOnlyTableImpl (hTrans : CaTransLaws) (Γ : Env)
    (hDeps : Γ.Sat CaDeps.caDepsSpecs) (hFld : Γ.Sat flintCaFieldFullSpecs)
    (hCa : Γ.Sat flintCaOnlyFullSpecs) :
    TableImpl Γ flintCa_fns flintCaOnlyFullSpecs := by
  have d_bi_is_neg : Γ.Has "bi_is_neg" biIsNegSpec :=
    has_dep_at hDeps 0 rfl
  have d_bi_from_i64 : Γ.Has "bi_from_i64" biFromI64OomSpec :=
    has_dep_at hDeps 1 rfl
  have d_bi_cmp : Γ.Has "bi_cmp" biCmpSpec :=
    has_dep_at hDeps 2 rfl
  have d_bi_neg : Γ.Has "bi_neg" biNegOomSpec :=
    has_dep_at hDeps 3 rfl
  have d_bi_add : Γ.Has "bi_add" biAddOomSpec :=
    has_dep_at hDeps 4 rfl
  have d_bi_mul : Γ.Has "bi_mul" biMulOomSpec :=
    has_dep_at hDeps 6 rfl
  have d_bi_divmod : Γ.Has "bi_divmod" biDivModOomSpec :=
    has_dep_at hDeps 7 rfl
  have d_br_normalize : Γ.Has "br_normalize" brNormalizeOomSpec :=
    has_dep_at hDeps 9 rfl
  have d_br_from_i64 : Γ.Has "br_from_i64" CaDeps.brFromI64OomSpec :=
    has_dep_at hDeps 10 rfl
  have d_br_add : Γ.Has "br_add" CaDeps.brAddOomSpec :=
    has_dep_at hDeps 11 rfl
  have d_br_sub : Γ.Has "br_sub" CaDeps.brSubOomSpec :=
    has_dep_at hDeps 12 rfl
  have d_br_mul : Γ.Has "br_mul" CaDeps.brMulOomSpec :=
    has_dep_at hDeps 13 rfl
  have d_br_div : Γ.Has "br_div" CaDeps.brDivOomSpec :=
    has_dep_at hDeps 14 rfl
  have d_fmpq_poly_neg : Γ.Has "fmpq_poly_neg" CaDeps.fmpqPolyNegSpec :=
    has_dep_at hDeps 24 rfl
  have d_fmpq_poly_add : Γ.Has "fmpq_poly_add" CaDeps.fmpqPolyAddSpec :=
    has_dep_at hDeps 25 rfl
  have d_fmpq_poly_sub : Γ.Has "fmpq_poly_sub" CaDeps.fmpqPolySubSpec :=
    has_dep_at hDeps 26 rfl
  have d_fmpq_poly_mul : Γ.Has "fmpq_poly_mul" CaDeps.fmpqPolyMulSpec :=
    has_dep_at hDeps 27 rfl
  have d_fmpq_poly_invmod : Γ.Has "fmpq_poly_invmod" CaDeps.fmpqPolyInvmodSpec :=
    has_dep_at hDeps 29 rfl
  have d_fmpz_mpoly_fit_length : Γ.Has "fmpz_mpoly_fit_length" CaDeps.fmpzMpolyFitLengthSpec :=
    has_dep_at hDeps 32 rfl
  have d_fmpz_mpoly_one : Γ.Has "fmpz_mpoly_one" CaDeps.fmpzMpolyOneSpec :=
    has_dep_at hDeps 33 rfl
  have d_fmpz_mpoly_is_one : Γ.Has "fmpz_mpoly_is_one" CaDeps.fmpzMpolyIsOneReadsSpec :=
    has_dep_at hDeps 35 rfl
  have d_fmpz_mpoly_neg : Γ.Has "fmpz_mpoly_neg" CaDeps.fmpzMpolyNegSpec :=
    has_dep_at hDeps 38 rfl
  have d_fmpz_mpoly_q_add : Γ.Has "fmpz_mpoly_q_add" CaDeps.fmpzMpolyQAddSpec :=
    has_dep_at hDeps 46 rfl
  have d_fmpz_mpoly_q_sub : Γ.Has "fmpz_mpoly_q_sub" CaDeps.fmpzMpolyQSubSpec :=
    has_dep_at hDeps 47 rfl
  have d_fmpz_mpoly_q_mul : Γ.Has "fmpz_mpoly_q_mul" CaDeps.fmpzMpolyQMulSpec :=
    has_dep_at hDeps 48 rfl
  have d_fmpz_mpoly_q_inv : Γ.Has "fmpz_mpoly_q_inv" CaDeps.fmpzMpolyQInvSpec :=
    has_dep_at hDeps 49 rfl
  have d_arb_zero : Γ.Has "arb_zero" arbZeroSpec :=
    has_dep_at hDeps 52 rfl
  have d_arb_one : Γ.Has "arb_one" arbOneSpec :=
    has_dep_at hDeps 53 rfl
  have d_arb_set_fmpz : Γ.Has "arb_set_fmpz" CaDeps.arbSetFmpzSpec :=
    has_dep_at hDeps 55 rfl
  have d_arb_abs : Γ.Has "arb_abs" CaDeps.arbAbsSpec :=
    has_dep_at hDeps 56 rfl
  have d_arb_is_zero : Γ.Has "arb_is_zero" CaDeps.arbIsZeroSpec :=
    has_dep_at hDeps 57 rfl
  have d_arb_is_positive : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec :=
    has_dep_at hDeps 58 rfl
  have d_arb_lt : Γ.Has "arb_lt" CaDeps.arbLtSpec :=
    has_dep_at hDeps 59 rfl
  have d_arb_mul_si : Γ.Has "arb_mul_si" CaDeps.arbMulSiSpec :=
    has_dep_at hDeps 60 rfl
  have d_arb_sqrt : Γ.Has "arb_sqrt" CaDeps.arbSqrtSpec :=
    has_dep_at hDeps 61 rfl
  have d_arb_const_pi : Γ.Has "arb_const_pi" CaDeps.arbConstPiSpec :=
    has_dep_at hDeps 62 rfl
  have d_arb_sub : Γ.Has "arb_sub" CaDeps.arbSubSpec :=
    has_dep_at hDeps 64 rfl
  have d_arb_div : Γ.Has "arb_div" CaDeps.arbDivSpec :=
    has_dep_at hDeps 65 rfl
  have d_arb_get_unique_fmpz : Γ.Has "arb_get_unique_fmpz" CaDeps.arbGetUniqueFmpzCtxSpec :=
    has_dep_at hDeps 66 rfl
  have d_acb_onei : Γ.Has "acb_onei" CaDeps.acbOneiSpec :=
    has_dep_at hDeps 69 rfl
  have d_acb_contains_zero : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec :=
    has_dep_at hDeps 73 rfl
  have d_acb_overlaps : Γ.Has "acb_overlaps" CaDeps.acbOverlapsReadsSpec :=
    has_dep_at hDeps 74 rfl
  have d_acb_is_real : Γ.Has "acb_is_real" CaDeps.acbIsRealSpec :=
    has_dep_at hDeps 75 rfl
  have d_acb_neg : Γ.Has "acb_neg" CaDeps.acbNegExactSpec :=
    has_dep_at hDeps 76 rfl
  have d_acb_sqrt : Γ.Has "acb_sqrt" CaDeps.acbSqrtSpec :=
    has_dep_at hDeps 83 rfl
  have d_acb_log : Γ.Has "acb_log" CaDeps.acbLogSpec :=
    has_dep_at hDeps 85 rfl
  have d_qqbar_init : Γ.Has "qqbar_init" CaDeps.qqbarInitHdrSpec :=
    has_dep_at hDeps 86 rfl
  have d_qqbar_root_of_unity : Γ.Has "qqbar_root_of_unity" CaDeps.qqbarRootOfUnityCtxSpec :=
    has_dep_at hDeps 88 rfl
  have c_ca_field_arena_alloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec :=
    has_own_at hFld 0 rfl
  have c_ca_init : Γ.Has "ca_init" caInitFullSpec :=
    has_own_at hFld 1 rfl
  have c_ca_copy_struct : Γ.Has "ca_copy_struct" caCopyStructFullSpec :=
    has_own_at hFld 2 rfl
  have c_ca_ctx_ext_find_or_add_const :
      Γ.Has "ca_ctx_ext_find_or_add_const" caCtxExtFindOrAddConstFullSpec :=
    has_own_at hFld 7 rfl
  have c_ca_ctx_ext_find_or_add_qqbar :
      Γ.Has "ca_ctx_ext_find_or_add_qqbar" caCtxExtFindOrAddQqbarFullSpec :=
    has_own_at hFld 8 rfl
  have c_ca_ctx_ext_find_or_add_unary :
      Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec :=
    has_own_at hFld 9 rfl
  have c_ca_ctx_field_nf_from_ext :
      Γ.Has "ca_ctx_field_nf_from_ext" caCtxFieldNfFromExtFullSpec :=
    has_own_at hFld 11 rfl
  have c_ca_ctx_field_mpoly_from_exts :
      Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec :=
    has_own_at hFld 18 rfl
  have c_ca_reduce_in_field : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec :=
    has_own_at hFld 20 rfl
  have c_ca_lift_to_field : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec :=
    has_own_at hFld 24 rfl
  have c_ca_field_join : Γ.Has "ca_field_join" caFieldJoinFullSpec :=
    has_own_at hFld 25 rfl
  have c_ca_eval_acb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec :=
    has_own_at hFld 31 rfl
  have c_ca_zero : Γ.Has "ca_zero" caZeroFullSpec :=
    has_own_at hCa 0 rfl
  have c_ca_one : Γ.Has "ca_one" caOneFullSpec :=
    has_own_at hCa 1 rfl
  have c_ca_set_si : Γ.Has "ca_set_si" caSetSiFullSpec :=
    has_own_at hCa 3 rfl
  have c_ca_set_fmpz : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec :=
    has_own_at hCa 4 rfl
  have c_ca_set_fmpq : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec :=
    has_own_at hCa 5 rfl
  have c_ca_set_ext_gen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec :=
    has_own_at hCa 8 rfl
  have c_ca_set_qqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec :=
    has_own_at hCa 9 rfl
  have c_ca_i : Γ.Has "ca_i" caIFullSpec :=
    has_own_at hCa 10 rfl
  have c_ca_pi : Γ.Has "ca_pi" caPiFullSpec :=
    has_own_at hCa 11 rfl
  have c_ca_log2_const : Γ.Has "ca_log2_const" caLog2ConstFullSpec :=
    has_own_at hCa 12 rfl
  have c_ca_neg : Γ.Has "ca_neg" caNegFullSpec :=
    has_own_at hCa 13 rfl
  have c_ca_addsub : Γ.Has "ca_addsub" caAddsubFullSpec :=
    has_own_at hCa 14 rfl
  have c_ca_add : Γ.Has "ca_add" caAddFullSpec :=
    has_own_at hCa 15 rfl
  have c_ca_sub : Γ.Has "ca_sub" caSubFullSpec :=
    has_own_at hCa 16 rfl
  have c_ca_mul : Γ.Has "ca_mul" caMulFullSpec :=
    has_own_at hCa 17 rfl
  have c_ca_sqr : Γ.Has "ca_sqr" caSqrFullSpec :=
    has_own_at hCa 18 rfl
  have c_ca_inv_quad_monomial_fast :
      Γ.Has "ca_inv_quad_monomial_fast" caInvQuadMonomialFastFullSpec :=
    has_own_at hCa 19 rfl
  have c_ca_inv : Γ.Has "ca_inv" caInvFullSpec :=
    has_own_at hCa 20 rfl
  have c_ca_div : Γ.Has "ca_div" caDivFullSpec :=
    has_own_at hCa 21 rfl
  have c_ca_add_si : Γ.Has "ca_add_si" caAddSiFullSpec :=
    has_own_at hCa 22 rfl
  have c_ca_mul_si : Γ.Has "ca_mul_si" caMulSiFullSpec :=
    has_own_at hCa 24 rfl
  have c_ca_div_si : Γ.Has "ca_div_si" caDivSiFullSpec :=
    has_own_at hCa 25 rfl
  have c_ca_pow_ui : Γ.Has "ca_pow_ui" caPowUiFullSpec :=
    has_own_at hCa 26 rfl
  have c_ca_pow_si : Γ.Has "ca_pow_si" caPowSiFullSpec :=
    has_own_at hCa 27 rfl
  have c_ca_conj_ext_gen : Γ.Has "ca_conj_ext_gen" caConjExtGenFullSpec :=
    has_own_at hCa 28 rfl
  have c_ca_eval_mpoly_ca : Γ.Has "ca_eval_mpoly_ca" caEvalMpolyCaFullSpec :=
    has_own_at hCa 29 rfl
  have c_ca_conj : Γ.Has "ca_conj" caConjFullSpec :=
    has_own_at hCa 30 rfl
  have c_ca_abs2 : Γ.Has "ca_abs2" caAbs2FullSpec :=
    has_own_at hCa 33 rfl
  have c_ca_bi_isqrt_exact : Γ.Has "ca_bi_isqrt_exact" caBiIsqrtExactFullSpec :=
    has_own_at hCa 34 rfl
  have c_ca_br_sqrt_exact : Γ.Has "ca_br_sqrt_exact" caBrSqrtExactFullSpec :=
    has_own_at hCa 35 rfl
  have c_ca_sqrt_squarefree_int : Γ.Has "ca_sqrt_squarefree_int" caSqrtSquarefreeIntFullSpec :=
    has_own_at hCa 36 rfl
  have c_ca_sqrt_pos_int : Γ.Has "ca_sqrt_pos_int" caSqrtPosIntFullSpec :=
    has_own_at hCa 37 rfl
  have c_ca_sqrt_rat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec :=
    has_own_at hCa 38 rfl
  have c_ca_certify_sqrt_sign : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec :=
    has_own_at hCa 39 rfl
  have c_ca_sqrt_denest_nf : Γ.Has "ca_sqrt_denest_nf" caSqrtDenestNfFullSpec :=
    has_own_at hCa 40 rfl
  have c_ca_sqrt : Γ.Has "ca_sqrt" caSqrtFullSpec :=
    has_own_at hCa 41 rfl
  have c_ca_root_of_unity : Γ.Has "ca_root_of_unity" caRootOfUnityFullSpec :=
    has_own_at hCa 43 rfl
  have c_ca_exp_single : Γ.Has "ca_exp_single" caExpSingleFullSpec :=
    has_own_at hCa 44 rfl
  have c_ca_exp : Γ.Has "ca_exp" caExpFullSpec :=
    has_own_at hCa 45 rfl
  have c_ca_log_add_pos_int : Γ.Has "ca_log_add_pos_int" caLogAddPosIntFullSpec :=
    has_own_at hCa 48 rfl
  have c_ca_log : Γ.Has "ca_log" caLogFullSpec :=
    has_own_at hCa 49 rfl
  have c_ca_ext_is_i : Γ.Has "ca_ext_is_i" caExtIsIFullSpec :=
    has_own_at hCa 52 rfl
  have c_ca_check_log_lincomb_zero_cand :
      Γ.Has "ca_check_log_lincomb_zero_cand" caCheckLogLincombZeroCandFullSpec :=
    has_own_at hCa 53 rfl
  have c_ca_simplify_logs_is_zero :
      Γ.Has "ca_simplify_logs_is_zero" caSimplifyLogsIsZeroFullSpec :=
    has_own_at hCa 54 rfl
  have c_ca_check_is_zero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec :=
    has_own_at hCa 55 rfl
  simp only [TableImpl, flintCa_fns, flintCaOnlyFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, ca_zero_wp Γ c_ca_init⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_one_wp Γ c_ca_init⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_set_wp Γ c_ca_copy_struct⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_set_si_wp Γ c_ca_init d_bi_from_i64⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_set_fmpz_wp Γ c_ca_init⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_set_fmpq_wp Γ c_ca_init⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_get_fmpq_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_get_acb_wp Γ c_ca_eval_acb⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_set_ext_gen_wp Γ c_ca_field_arena_alloc c_ca_init
      c_ca_ctx_field_nf_from_ext c_ca_ctx_field_mpoly_from_exts d_fmpz_mpoly_fit_length
      d_fmpz_mpoly_one⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_set_qqbar_wp Γ c_ca_init d_bi_neg d_br_normalize c_ca_field_arena_alloc
      c_ca_ctx_ext_find_or_add_qqbar c_ca_set_ext_gen⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_i_wp Γ c_ca_field_arena_alloc d_acb_onei c_ca_set_qqbar⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_pi_wp Γ c_ca_field_arena_alloc c_ca_ctx_ext_find_or_add_const
      c_ca_set_ext_gen⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_log2_const_wp Γ c_ca_field_arena_alloc c_ca_ctx_ext_find_or_add_const
      c_ca_set_ext_gen⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_neg_wp Γ c_ca_copy_struct d_bi_neg d_fmpq_poly_neg d_fmpz_mpoly_neg⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_addsub_wp Γ c_ca_init d_br_add d_br_sub c_ca_neg c_ca_copy_struct
      c_ca_field_arena_alloc c_ca_field_join c_ca_lift_to_field d_fmpq_poly_add d_fmpq_poly_sub
      d_fmpz_mpoly_q_add d_fmpz_mpoly_q_sub c_ca_reduce_in_field⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_add_wp Γ c_ca_addsub⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sub_wp Γ c_ca_addsub⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mul_wp Γ c_ca_init d_br_mul c_ca_copy_struct c_ca_field_arena_alloc
      c_ca_field_join c_ca_lift_to_field d_fmpq_poly_mul d_fmpz_mpoly_q_mul c_ca_reduce_in_field⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sqr_wp Γ c_ca_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_inv_quad_monomial_fast_wp Γ d_bi_cmp d_bi_neg d_bi_mul d_br_normalize
      c_ca_field_arena_alloc c_ca_init d_fmpz_mpoly_one c_ca_set_ext_gen c_ca_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_inv_wp Γ c_ca_init d_br_normalize c_ca_field_arena_alloc
      d_fmpq_poly_invmod d_fmpz_mpoly_q_inv c_ca_inv_quad_monomial_fast c_ca_reduce_in_field
      c_ca_copy_struct⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_div_wp Γ c_ca_field_arena_alloc c_ca_inv c_ca_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_add_si_wp Γ c_ca_field_arena_alloc c_ca_set_si c_ca_add⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sub_si_wp Γ c_ca_field_arena_alloc c_ca_set_si c_ca_sub⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mul_si_wp Γ c_ca_field_arena_alloc c_ca_set_si c_ca_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_div_si_wp Γ c_ca_field_arena_alloc c_ca_set_si c_ca_div⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_pow_ui_wp Γ c_ca_field_arena_alloc c_ca_one c_ca_copy_struct c_ca_mul
      c_ca_sqr⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_pow_si_wp Γ c_ca_field_arena_alloc c_ca_pow_ui c_ca_inv⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_conj_ext_gen_wp Γ c_ca_field_arena_alloc d_bi_cmp d_bi_neg d_br_normalize
      d_acb_is_real d_acb_neg d_arb_is_zero d_arb_is_positive c_ca_set_fmpq c_ca_set_ext_gen
      c_ca_set_qqbar c_ca_eval_acb c_ca_neg c_ca_sub c_ca_inv⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_eval_mpoly_ca_wp Γ c_ca_field_arena_alloc c_ca_zero c_ca_set_fmpz
      c_ca_copy_struct c_ca_add c_ca_mul c_ca_pow_ui⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_conj_wp Γ c_ca_field_arena_alloc c_ca_zero c_ca_copy_struct c_ca_set_fmpz
      c_ca_add c_ca_mul c_ca_div c_ca_conj_ext_gen c_ca_eval_mpoly_ca⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_re_wp Γ c_ca_field_arena_alloc c_ca_conj c_ca_add c_ca_div_si⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_im_wp Γ c_ca_field_arena_alloc c_ca_conj c_ca_sub c_ca_i c_ca_mul_si
      c_ca_div⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_abs2_wp Γ c_ca_field_arena_alloc c_ca_conj c_ca_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_bi_isqrt_exact_wp Γ d_bi_is_neg d_bi_from_i64 d_bi_divmod d_bi_add
      d_bi_cmp d_bi_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_br_sqrt_exact_wp Γ d_bi_is_neg c_ca_field_arena_alloc c_ca_bi_isqrt_exact⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sqrt_squarefree_int_wp Γ c_ca_field_arena_alloc d_bi_neg d_arb_set_fmpz
      d_arb_sqrt d_arb_is_positive d_arb_zero c_ca_set_qqbar⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sqrt_pos_int_wp Γ c_ca_field_arena_alloc c_ca_bi_isqrt_exact
      c_ca_set_fmpz c_ca_one d_bi_cmp d_bi_from_i64 d_bi_divmod d_bi_mul c_ca_sqrt_squarefree_int
      c_ca_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sqrt_rat_wp Γ c_ca_zero d_bi_is_neg d_bi_neg d_bi_mul
      c_ca_field_arena_alloc c_ca_sqrt_pos_int c_ca_set_fmpz c_ca_div c_ca_i c_ca_mul
      c_ca_copy_struct⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_certify_sqrt_sign_wp Γ c_ca_field_arena_alloc c_ca_eval_acb d_acb_sqrt
      d_acb_neg d_acb_overlaps c_ca_neg⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sqrt_denest_nf_wp Γ d_bi_cmp d_bi_neg d_bi_is_neg c_ca_field_arena_alloc
      d_br_normalize d_br_from_i64 d_br_add d_br_sub d_br_mul d_br_div c_ca_br_sqrt_exact
      c_ca_sqrt_rat c_ca_i c_ca_mul c_ca_sub c_ca_add c_ca_certify_sqrt_sign
      d_arb_is_positive d_acb_neg c_ca_copy_struct⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sqrt_wp Γ c_ca_init c_ca_sqrt_rat c_ca_sqrt_denest_nf
      c_ca_field_arena_alloc c_ca_mul c_ca_div c_ca_set_ext_gen c_ca_certify_sqrt_sign
      c_ca_copy_struct c_ca_one d_bi_cmp c_ca_set_fmpz d_fmpz_mpoly_is_one d_fmpz_mpoly_one
      c_ca_ctx_ext_find_or_add_unary c_ca_ctx_field_mpoly_from_exts c_ca_lift_to_field⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_abs_wp Γ c_ca_field_arena_alloc c_ca_abs2 c_ca_sqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_root_of_unity_wp Γ hTrans c_ca_one c_ca_set_si c_ca_field_arena_alloc
      c_ca_i c_ca_copy_struct c_ca_neg c_ca_sqrt c_ca_mul c_ca_mul_si c_ca_add_si c_ca_div_si
      c_ca_div c_ca_add d_qqbar_init d_qqbar_root_of_unity c_ca_set_qqbar⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_exp_single_wp Γ hTrans c_ca_init c_ca_one c_ca_field_arena_alloc c_ca_i
      c_ca_pi c_ca_mul c_ca_div c_ca_root_of_unity c_ca_set_ext_gen d_bi_cmp c_ca_set_si
      c_ca_pow_si c_ca_ctx_field_mpoly_from_exts c_ca_lift_to_field c_ca_copy_struct
      c_ca_ctx_ext_find_or_add_unary⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_exp_wp Γ hTrans c_ca_init c_ca_one c_ca_field_arena_alloc
      d_fmpz_mpoly_fit_length c_ca_reduce_in_field c_ca_exp_single c_ca_mul c_ca_copy_struct⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cos_wp Γ hTrans c_ca_field_arena_alloc c_ca_i c_ca_mul c_ca_exp c_ca_inv
      c_ca_add c_ca_div_si⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_sin_wp Γ hTrans c_ca_field_arena_alloc c_ca_i c_ca_mul c_ca_exp c_ca_inv
      c_ca_sub c_ca_mul_si c_ca_div⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_log_add_pos_int_wp Γ hTrans c_ca_field_arena_alloc d_bi_cmp d_bi_from_i64
      d_bi_divmod c_ca_log2_const c_ca_set_fmpz c_ca_ctx_ext_find_or_add_unary c_ca_set_ext_gen
      c_ca_mul_si c_ca_add⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_log_wp Γ hTrans c_ca_init c_ca_zero c_ca_field_arena_alloc d_bi_is_neg
      d_bi_neg d_bi_cmp d_fmpz_mpoly_is_one c_ca_log_add_pos_int c_ca_i c_ca_pi c_ca_mul
      c_ca_mul_si c_ca_div_si c_ca_add c_ca_sub c_ca_neg c_ca_set_fmpz c_ca_copy_struct
      c_ca_ctx_field_mpoly_from_exts c_ca_lift_to_field c_ca_eval_acb d_acb_contains_zero
      d_acb_log d_arb_sub d_arb_const_pi d_arb_mul_si d_arb_div
      d_arb_get_unique_fmpz c_ca_ctx_ext_find_or_add_unary c_ca_set_ext_gen⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_atan_wp Γ c_ca_field_arena_alloc c_ca_one c_ca_i c_ca_mul c_ca_add
      c_ca_sub c_ca_div c_ca_log c_ca_mul_si⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_atanh_wp Γ c_ca_field_arena_alloc c_ca_one c_ca_add c_ca_sub c_ca_div
      c_ca_log c_ca_div_si⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_ext_is_i_wp Γ d_bi_cmp d_arb_is_positive⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_check_log_lincomb_zero_cand_wp Γ hTrans c_ca_field_arena_alloc c_ca_init
      c_ca_one c_ca_set_si c_ca_copy_struct c_ca_pow_si c_ca_mul c_ca_ext_is_i d_bi_cmp
      d_fmpz_mpoly_is_one d_fmpz_mpoly_one d_arb_one c_ca_eval_acb d_acb_contains_zero
      d_arb_abs d_arb_lt⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_simplify_logs_is_zero_wp Γ c_ca_field_arena_alloc c_ca_init
      d_fmpz_mpoly_is_one d_fmpz_mpoly_one c_ca_eval_acb d_acb_contains_zero c_ca_i c_ca_mul
      c_ca_check_log_lincomb_zero_cand⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_check_is_zero_wp Γ c_ca_field_arena_alloc c_ca_init d_fmpz_mpoly_is_one
      d_fmpz_mpoly_one c_ca_copy_struct c_ca_reduce_in_field c_ca_eval_acb d_acb_contains_zero
      c_ca_simplify_logs_is_zero⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_check_equal_wp Γ c_ca_field_arena_alloc c_ca_sub c_ca_check_is_zero⟩,
    trivial⟩

private theorem caPolyTableImpl (Γ : Env)
    (hFld : Γ.Sat flintCaFieldFullSpecs)
    (hCa : Γ.Sat flintCaOnlyFullSpecs) (hPoly : Γ.Sat flintCaPolyFullSpecs) :
    TableImpl Γ flintCaPoly_fns flintCaPolyFullSpecs := by
  have c_ca_field_arena_alloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec :=
    has_own_at hFld 0 rfl
  have c_ca_init : Γ.Has "ca_init" caInitFullSpec :=
    has_own_at hFld 1 rfl
  have c_ca_zero : Γ.Has "ca_zero" caZeroFullSpec :=
    has_own_at hCa 0 rfl
  have c_ca_one : Γ.Has "ca_one" caOneFullSpec :=
    has_own_at hCa 1 rfl
  have c_ca_set : Γ.Has "ca_set" caSetFullSpec :=
    has_own_at hCa 2 rfl
  have c_ca_neg : Γ.Has "ca_neg" caNegFullSpec :=
    has_own_at hCa 13 rfl
  have c_ca_add : Γ.Has "ca_add" caAddFullSpec :=
    has_own_at hCa 15 rfl
  have c_ca_mul : Γ.Has "ca_mul" caMulFullSpec :=
    has_own_at hCa 17 rfl
  have c_ca_poly_fit_length : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec :=
    has_own_at hPoly 0 rfl
  have c_ca_poly_normalise : Γ.Has "ca_poly_normalise" caPolyNormaliseFullSpec :=
    has_own_at hPoly 1 rfl
  have c_ca_poly_one : Γ.Has "ca_poly_one" caPolyOneFullSpec :=
    has_own_at hPoly 3 rfl
  have c_ca_poly_set : Γ.Has "ca_poly_set" caPolySetFullSpec :=
    has_own_at hPoly 4 rfl
  have c_ca_poly_mul : Γ.Has "ca_poly_mul" caPolyMulFullSpec :=
    has_own_at hPoly 5 rfl
  simp only [TableImpl, flintCaPoly_fns, flintCaPolyFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, ca_poly_fit_length_wp Γ c_ca_field_arena_alloc c_ca_init c_ca_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_poly_normalise_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_poly_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_poly_one_wp Γ c_ca_poly_fit_length c_ca_one⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_poly_set_wp Γ c_ca_poly_fit_length c_ca_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_poly_mul_wp Γ c_ca_field_arena_alloc c_ca_zero c_ca_set c_ca_mul c_ca_add
      c_ca_poly_fit_length c_ca_poly_normalise⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_poly_set_roots_wp Γ c_ca_field_arena_alloc c_ca_one c_ca_neg
      c_ca_poly_fit_length c_ca_poly_one c_ca_poly_set c_ca_poly_mul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_poly_evaluate_wp Γ c_ca_field_arena_alloc c_ca_zero c_ca_set c_ca_mul
      c_ca_add⟩,
    trivial⟩

private theorem caMatTableImpl (Γ : Env)
    (hDeps : Γ.Sat CaDeps.caDepsSpecs) (hFld : Γ.Sat flintCaFieldFullSpecs)
    (hCa : Γ.Sat flintCaOnlyFullSpecs) (hPoly : Γ.Sat flintCaPolyFullSpecs)
    (hMat : Γ.Sat flintCaMatFullSpecs) :
    TableImpl Γ flintCaMat_fns flintCaMatFullSpecs := by
  have d_bi_from_i64 : Γ.Has "bi_from_i64" biFromI64OomSpec :=
    has_dep_at hDeps 1 rfl
  have d_br_normalize : Γ.Has "br_normalize" brNormalizeOomSpec :=
    has_dep_at hDeps 9 rfl
  have d_fmpq_mat_det : Γ.Has "fmpq_mat_det" CaDeps.fmpqMatDetCtxSpec :=
    has_dep_at hDeps 30 rfl
  have d_fmpq_mat_charpoly : Γ.Has "fmpq_mat_charpoly" CaDeps.fmpqMatCharpolyCtxSpec :=
    has_dep_at hDeps 31 rfl
  have d_fmpz_mpoly_fit_length : Γ.Has "fmpz_mpoly_fit_length" CaDeps.fmpzMpolyFitLengthSpec :=
    has_dep_at hDeps 32 rfl
  have d_fmpz_mpoly_q_canonicalise :
      Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec :=
    has_dep_at hDeps 45 rfl
  have d_qqbar_init : Γ.Has "qqbar_init" CaDeps.qqbarInitHdrSpec :=
    has_dep_at hDeps 86 rfl
  have d_qqbar_root_of_unity : Γ.Has "qqbar_root_of_unity" CaDeps.qqbarRootOfUnityCtxSpec :=
    has_dep_at hDeps 88 rfl
  have d_qqbar_roots_fmpq_poly_real_cert :
      Γ.Has "qqbar_roots_fmpq_poly_real_cert" CaDeps.qqbarRootsRealCertCtxSpec :=
    has_dep_at hDeps 89 rfl
  have d_qqbar_roots_fmpq_poly : Γ.Has "qqbar_roots_fmpq_poly" CaDeps.qqbarRootsFmpqPolyCtxSpec :=
    has_dep_at hDeps 90 rfl
  have c_ca_field_arena_alloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec :=
    has_own_at hFld 0 rfl
  have c_ca_init : Γ.Has "ca_init" caInitFullSpec :=
    has_own_at hFld 1 rfl
  have c_ca_ctx_ext_find_or_add_qqbar :
      Γ.Has "ca_ctx_ext_find_or_add_qqbar" caCtxExtFindOrAddQqbarFullSpec :=
    has_own_at hFld 8 rfl
  have c_ca_field_build_ideal_vieta :
      Γ.Has "ca_field_build_ideal_vieta" caFieldBuildIdealVietaFullSpec :=
    has_own_at hFld 19 rfl
  have c_ca_zero : Γ.Has "ca_zero" caZeroFullSpec :=
    has_own_at hCa 0 rfl
  have c_ca_one : Γ.Has "ca_one" caOneFullSpec :=
    has_own_at hCa 1 rfl
  have c_ca_set : Γ.Has "ca_set" caSetFullSpec :=
    has_own_at hCa 2 rfl
  have c_ca_set_fmpq : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec :=
    has_own_at hCa 5 rfl
  have c_ca_set_qqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec :=
    has_own_at hCa 9 rfl
  have c_ca_neg : Γ.Has "ca_neg" caNegFullSpec :=
    has_own_at hCa 13 rfl
  have c_ca_add : Γ.Has "ca_add" caAddFullSpec :=
    has_own_at hCa 15 rfl
  have c_ca_sub : Γ.Has "ca_sub" caSubFullSpec :=
    has_own_at hCa 16 rfl
  have c_ca_mul : Γ.Has "ca_mul" caMulFullSpec :=
    has_own_at hCa 17 rfl
  have c_ca_div : Γ.Has "ca_div" caDivFullSpec :=
    has_own_at hCa 21 rfl
  have c_ca_div_si : Γ.Has "ca_div_si" caDivSiFullSpec :=
    has_own_at hCa 25 rfl
  have c_ca_check_is_zero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec :=
    has_own_at hCa 55 rfl
  have c_ca_poly_fit_length : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec :=
    has_own_at hPoly 0 rfl
  have c_ca_poly_one : Γ.Has "ca_poly_one" caPolyOneFullSpec :=
    has_own_at hPoly 3 rfl
  have c_ca_mat_set : Γ.Has "ca_mat_set" caMatSetFullSpec :=
    has_own_at hMat 2 rfl
  have c_ca_mat_mul : Γ.Has "ca_mat_mul" caMatMulFullSpec :=
    has_own_at hMat 5 rfl
  have c_ca_mat_trace : Γ.Has "ca_mat_trace" caMatTraceFullSpec :=
    has_own_at hMat 7 rfl
  have c_ca_mat_is_fmpq : Γ.Has "ca_mat_is_fmpq" caMatIsFmpqFullSpec :=
    has_own_at hMat 8 rfl
  have c_ca_mat_to_fmpq_mat : Γ.Has "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec :=
    has_own_at hMat 9 rfl
  simp only [TableImpl, flintCaMat_fns, flintCaMatFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_zero_wp Γ c_ca_zero⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_one_wp Γ c_ca_zero c_ca_one⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_set_wp Γ c_ca_set⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_hilbert_wp Γ d_bi_from_i64 c_ca_init⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_dft_wp Γ c_ca_field_arena_alloc d_qqbar_init d_qqbar_root_of_unity
      c_ca_init c_ca_one c_ca_set c_ca_set_qqbar c_ca_mul c_ca_div_si⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_mul_wp Γ c_ca_field_arena_alloc c_ca_init c_ca_zero c_ca_set c_ca_mul
      c_ca_add⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_sub_wp Γ c_ca_sub⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_trace_wp Γ c_ca_field_arena_alloc c_ca_zero c_ca_set c_ca_add⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_is_fmpq_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_to_fmpq_mat_wp Γ c_ca_field_arena_alloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_det_wp Γ c_ca_field_arena_alloc c_ca_init c_ca_zero c_ca_one c_ca_set
      c_ca_set_fmpq c_ca_neg c_ca_sub c_ca_mul c_ca_div c_ca_check_is_zero c_ca_mat_is_fmpq
      c_ca_mat_to_fmpq_mat d_fmpq_mat_det⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_charpoly_wp Γ c_ca_field_arena_alloc d_br_normalize
      d_fmpq_mat_charpoly c_ca_init c_ca_one c_ca_set_fmpq c_ca_neg c_ca_add c_ca_div_si
      c_ca_poly_fit_length c_ca_poly_one c_ca_mat_set c_ca_mat_mul c_ca_mat_trace c_ca_mat_is_fmpq
      c_ca_mat_to_fmpq_mat⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_mat_eigenvalues_wp Γ c_ca_field_arena_alloc d_qqbar_init
      d_fmpq_mat_charpoly d_qqbar_roots_fmpq_poly_real_cert d_qqbar_roots_fmpq_poly c_ca_init
      c_ca_ctx_ext_find_or_add_qqbar c_ca_field_build_ideal_vieta c_ca_set_qqbar c_ca_mat_is_fmpq
      c_ca_mat_to_fmpq_mat d_fmpz_mpoly_fit_length d_fmpz_mpoly_q_canonicalise⟩,
    trivial⟩

private theorem flintCaFieldFullSpecs_sigs :
    flintCaFieldFullSpecs.map SpecEntry.sig = flintCaField_fns.map Fn.sig := rfl

private theorem flintCaOnlyFullSpecs_sigs :
    flintCaOnlyFullSpecs.map SpecEntry.sig = flintCa_fns.map Fn.sig := rfl

private theorem flintCaPolyFullSpecs_sigs :
    flintCaPolyFullSpecs.map SpecEntry.sig = flintCaPoly_fns.map Fn.sig := rfl

/-- Reusable `Γ`-parametric segment certificate for all `110` FLINT / Calcium C0 functions
(`CaField ++ Ca ++ CaPoly ++ CaMat`) in exact declaration order verbatim (`<= std3`, `0`
`sorry`). -/
theorem flintCaSegCert (hTrans : CaTransLaws) :
    SegCert CaDeps.caDepsSpecs
      (flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns)
      flintCaFullSpecs := by
  intro Γ hDeps hOwn
  have h123 : Γ.Sat (flintCaFieldFullSpecs ++ flintCaOnlyFullSpecs ++ flintCaPolyFullSpecs) :=
    hOwn.left
  have hMat : Γ.Sat flintCaMatFullSpecs := hOwn.right
  have h12 : Γ.Sat (flintCaFieldFullSpecs ++ flintCaOnlyFullSpecs) := h123.left
  have hPoly : Γ.Sat flintCaPolyFullSpecs := h123.right
  have hFld : Γ.Sat flintCaFieldFullSpecs := h12.left
  have hCa : Γ.Sat flintCaOnlyFullSpecs := h12.right
  have hS12 : (flintCaFieldFullSpecs ++ flintCaOnlyFullSpecs).map SpecEntry.sig =
      (flintCaField_fns ++ flintCa_fns).map Fn.sig := by
    simp only [List.map_append, flintCaFieldFullSpecs_sigs, flintCaOnlyFullSpecs_sigs]
  have hS123 : (flintCaFieldFullSpecs ++ flintCaOnlyFullSpecs ++
      flintCaPolyFullSpecs).map SpecEntry.sig =
      (flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns).map Fn.sig := by
    simp only [List.map_append, flintCaFieldFullSpecs_sigs, flintCaOnlyFullSpecs_sigs,
      flintCaPolyFullSpecs_sigs]
  exact TableImpl.append_sigs
    (TableImpl.append_sigs
      (TableImpl.append_sigs
        (caFieldTableImpl Γ hDeps hFld)
        flintCaFieldFullSpecs_sigs
        (caOnlyTableImpl hTrans Γ hDeps hFld hCa))
      hS12
      (caPolyTableImpl Γ hFld hCa hPoly))
    hS123
    (caMatTableImpl Γ hDeps hFld hCa hPoly hMat)

/-- Unconditional `CaTransLaws` discharged from `realRefSpec` (`<= std3`, `0` `sorry`). -/
theorem caTransLaws : CaTransLaws :=
  caTransLaws_of_ref realRefSpec

/-- Unconditional `107`-function FLINT / Calcium segment certificate (`<= std3`, `0` `sorry`). -/
theorem flintCaSegCert_closed :
    SegCert CaDeps.caDepsSpecs
      (flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns)
      flintCaFullSpecs :=
  flintCaSegCert caTransLaws

end

end LeanQbe.T.Examples.Flint.Proofs
