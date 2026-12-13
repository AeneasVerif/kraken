/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_binary
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

/-!
# WP Soundness of `kissat_congruence_match_binary`
(`Proofs.Congruence.kissat_congruence_match_binary`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense

public theorem kissat_congruence_match_binary_wp (Γ : Env)
    (hHasBin : Γ.Has "kissat_has_binary" hasBinarySpec) :
    ∀ a m Q X, congMatchBinarySpec a m Q X →
      Func.wp Γ kissat_congruence_match_binary_body a m Q X := by
  rintro ⟨hp, x, l, k, ⟨⟩⟩ m0 Q X ⟨F_cur, h, alen, ar, vs, R, hwb, hlen, hwt, hx_lt, hm0, hQ⟩
  have hmx := hwb.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hwb.cur_vars_le
  have hws1_len := hlen .work_stk1 (by decide)
  change vs.work_stk1.length = 2 * h.max_vars.toNat at hws1_len
  have hm0' : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R) m0 := by
    simpa only [congCountBinsArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, sep_assoc]
      using hm0
  clear hm0
  dsimp only [Func.wp, kissat_congruence_match_binary_body]
  sym =>
    fsteps_nogrp
    · ftactic => intro hf; exact absurd hf (by decide)
    · ftactic =>
        refine wp_join_group (ts := [.bool])
          (fun (ok, ()) mo => mo = m0 ∧
            (ok = true →
              (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, l.toNat]) ∨
              (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, k.toNat]))) ?_ ?_
        · rintro _ ⟨ok, ⟨⟩⟩ mo ⟨rfl, hok⟩
          sym => fsteps; ftactic => exact hok
        · intro J hJ
          have hm_wb : (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆
              (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R)) m0 := by
            simpa only [watchBaseArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp,
              sep_assoc]
              using hm0'
          clear hm0'
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply (hHasBin _ _ _ _)
                refine ⟨h, F_cur, alen, ar, vs, _, hwb,
                  arrLensOk_mono watchBaseArrs_sub_countBins hlen, hwt, hm_wb,
                  fun ok1 hok1 => ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine ⟨rfl, fun _ => Or.inl ?_⟩
                      have he := (hok1 (by assumption)).2.2.2.2
                      rwa [show (x ^^^ (1 : BitVec 32)) = x ^^^ 1#32 from rfl,
                        cg_bv32_xor1_eq_litNeg x] at he
                  · ftactic =>
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [vals, Arg.val]; apply (hHasBin _ _ _ _)
                      refine ⟨h, F_cur, alen, ar, vs, _, hwb,
                        arrLensOk_mono watchBaseArrs_sub_countBins hlen, hwt, hm_wb,
                        fun ok2 hok2 => ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨rfl, fun _ => Or.inr ?_⟩
                            have he := (hok2 (by assumption)).2.2.2.2
                            rwa [show (x ^^^ (1 : BitVec 32)) = x ^^^ 1#32 from rfl,
                              cg_bv32_xor1_eq_litNeg x] at he
                        · ftactic => exact ⟨rfl, fun hf => absurd hf (by decide)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
