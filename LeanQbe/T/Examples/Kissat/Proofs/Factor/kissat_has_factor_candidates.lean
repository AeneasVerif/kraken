/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_has_factor_candidates
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_has_factor_candidates`
(`Proofs.Factor.kissat_has_factor_candidates`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

/-- FrameCalc WP soundness proof for `kissat_has_factor_candidates`. -/
public theorem kissat_has_factor_candidates_wp (Γ : Env) :
    ∀ a m Q X, hasFactorCandidatesSpec a m Q X →
      Func.wp Γ kissat_has_factor_candidates_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hmx, hcv, hlen, hm, hQ⟩
  unfold dimacsBound at hmx
  have hvals : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hm0 : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ R) m := by
    simpa only [factorHasCandsArrs, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom, sep_assoc] using hm
  clear hm
  unfold Func.wp kissat_has_factor_candidates_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : BitVec 64 → Mem 64 → Prop := fun v m1 =>
        m1 = m ∧ v.toNat ≤ h.cur_vars.toNat
      refine wp_while_state1 (t := i64) (α := BitVec 64)
        (fun v => v) (fun v => h.cur_vars.toNat - v.toNat) Inv ?_ ?_
      · intro _ hL
        sym =>
          fsteps
          ftactic => exact ⟨rfl, Nat.zero_le _⟩
      · intro _ v m1 ⟨hm1, hv_le⟩ ih
        rcases hm1 with rfl
        rw [Blocks.get_here]
        dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
              have hv1 : (v + 1).toNat = v.toNat + 1 := by
                change (v + 1#64).toNat = v.toNat + 1
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hv_shl : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
                omega
              refine wp_join0 (fun m2 => m2 = m1) ?_ ?_
              · intro _ m2 hm2
                rcases hm2 with rfl
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hv1]; omega
                  · ftactic => exact ⟨rfl, by rw [hv1]; omega⟩
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic => first | rfl | exact hQ true
                  · ftactic => first | rfl | exact hQ true
                  · ftactic => first | rfl | exact hQ true

end LeanQbe.T.Examples.Kissat.Proofs.Factor
