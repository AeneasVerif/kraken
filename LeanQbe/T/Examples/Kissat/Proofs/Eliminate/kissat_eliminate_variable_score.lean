/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_eliminate_variable_score`
(`Proofs.Eliminate.kissat_eliminate_variable_score`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

private theorem varScore_sep_occ {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m →
    (P0 ⋆ P1 ⋆ P2 ⋆ P5 ⋆ (P3 ⋆ P4 ⋆ P6)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) =
      (P0 ⋆ P1 ⋆ P2 ⋆ P5 ⋆ (P3 ⋆ P4 ⋆ P6)) := by ac_rfl
  rw [heq]; exact id

/-- Framed FrameCalc WP soundness proof for `kissat_eliminate_variable_score`. -/
public theorem kissat_eliminate_variable_score_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hOcc : Γ.Has "kissat_count_occurrences" (countOccurrencesSpecWith F))
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec) :
    ∀ a m Q X, eliminateVariableScoreSpecWith F a m Q X →
      Func.wp Γ kissat_eliminate_variable_score_body a m Q X := by
  let _ := hF
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, qs, sc, R, hok, hlay, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  have hwc : h.wcap.toNat < 2 * dimacsBound := hok.wcap_lt
  unfold dimacsBound at hmx hwc
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hwl : h.wlen.toNat ≤ h.wcap.toNat := hok.wlen_le
  have hwv_len : wvec.length = 4 * h.max_vars.toNat := hok.wvec_len
  have hws_len : wstk.length = h.wcap.toNat := hok.wstk_len
  have hqs_len : qs.length = h.max_vars.toNat := hok.qs_len
  have hsc_len : sc.length = h.max_vars.toNat := hok.sc_len
  unfold Func.wp kissat_eliminate_variable_score_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hv_lt : v.toNat < h.cur_vars.toNat := by
        have h1 : ¬h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
        have := v.isLt; omega
      have hpl_nl := elim_bv32_shl1_bv_eq v (by unfold dimacsBound; omega)
      have hpl_lt : (v <<< 1#32).toNat < 2 * h.cur_vars.toNat := by omega
      have hnl_lt : ((v <<< 1#32) ||| 1#32).toNat < 2 * h.cur_vars.toNat := by omega
      have hocc_p : OccCountOk wvec wstk (v <<< 1#32) := by
        have hbd := hlay.bounds _ hpl_lt
        exact ⟨by omega, by omega, by omega, by omega⟩
      have hocc_n : OccCountOk wvec wstk ((v <<< 1#32) ||| 1#32) := by
        have hbd := hlay.bounds _ hnl_lt
        exact ⟨by omega, by omega, by omega, by omega⟩
      refine wp_call_of_spec _ _ (hOcc _ m _ X ?_)
      dsimp only [countOccurrencesSpecWith, vals, Arg.val]
      refine ⟨h, wvec, wstk, array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆ R,
        hocc_p, varScore_sep_occ hm, fun pos => ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ (hOcc _ m _ X ?_)
          dsimp only [countOccurrencesSpecWith, vals, Arg.val]
          refine ⟨h, wvec, wstk, array (t := i32) h.q_stamp qs ⋆ array64 h.score sc ⋆ R,
            hocc_n, varScore_sep_occ hm, fun neg => ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state (α := BitVec 64) (fun x => (x, ())) (fun _ m1 => m1 = m) ?_ ?_
              · rintro _ pos1 m1 hm1; subst m1
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state (α := BitVec 64) (fun x => (x, ()))
                      (fun _ m2 => m2 = m) ?_ ?_
                    · rintro _ neg1 m2 hm2; subst m2
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state (α := BitVec 64) (fun x => (x, ()))
                            (fun _ m3 => m3 = m) ?_ ?_
                          · rintro _ rel1 m3 hm3; subst m3
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state (α := BitVec 64) (fun x => (x, ()))
                                  (fun _ m4 => m4 = m) ?_ ?_
                                · rintro _ rel2 m4 hm4; subst m4
                                  rw [Blocks.get_here]
                                  sym => fsteps_nogrp
                                · intro _ _
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => rfl
                                    · ftactic => rfl
                          · intro _ hJrel
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join_state (α := BitVec 64) (fun x => (x, ()))
                                    (fun _ m4 => m4 = m) ?_ ?_
                                  · rintro _ rel0 m4 hm4; subst m4
                                    rw [Blocks.get_here]
                                    rw [wp_jump]; exact hJrel rel0 m rfl
                                  · intro _ hJsc
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => rfl
                                      · ftactic =>
                                          refine wp_call_of_spec _ _ (hMul _ m _ X ?_)
                                          intro rmul
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_call_of_spec _ _ (hToU64 _ m _ X ?_)
                                              intro ru
                                              rw [wp_jump]; exact hJsc ru m rfl
                              · ftactic => rfl
                    · intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic => rfl

/-- Canonical FrameCalc WP soundness proof for `kissat_eliminate_variable_score`. -/
public theorem kissat_eliminate_variable_score_wp (Γ : Env)
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec) :
    ∀ a m Q X, eliminateVariableScoreSpec a m Q X →
      Func.wp Γ kissat_eliminate_variable_score_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, qs, sc, R, hok, hlay, hm, hQ⟩
  exact kissat_eliminate_variable_score_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (countOccurrencesSpecWith_emp_of_spec hOcc) hMul hToU64 (hp, v, ()) m Q X
    ⟨h, wvec, wstk, qs, sc, R, hok, hlay,
      by simpa only [elimEmpFrame, sep_emp] using hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
