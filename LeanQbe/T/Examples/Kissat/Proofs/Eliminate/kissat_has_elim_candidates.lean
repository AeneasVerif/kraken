/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_has_elim_candidates`
(`Proofs.Eliminate.kissat_has_elim_candidates`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

/-- Canonical FrameCalc WP soundness proof for `kissat_has_elim_candidates`. -/
public theorem kissat_has_elim_candidates_wp (Γ : Env) :
    ∀ a m Q X, hasElimCandidatesSpec a m Q X →
      Func.wp Γ kissat_has_elim_candidates_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, fl, vals, R, hok, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  unfold dimacsBound at hmx
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hfl_len : fl.length = h.max_vars.toNat := hok.fl_len
  have hvals_len : vals.length = 2 * h.max_vars.toNat := hok.vals_len
  unfold Func.wp kissat_has_elim_candidates_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : BitVec 64 → Mem 64 → Prop := fun v m1 =>
        m1 = m ∧ v.toNat ≤ h.cur_vars.toNat
      refine wp_while_state (α := BitVec 64)
        (fun v => (v, ())) (fun v => h.cur_vars.toNat - v.toNat) Inv ?_ ?_
      · intro _ hL
        rw [wp_jump]; exact hL 0#64 m ⟨rfl, by simp⟩
      · rintro _ v m1 ⟨hm1, hv_le⟩ hL
        subst m1
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            have hv_lt : v.toNat < h.cur_vars.toNat := by omega
            have hv1_n : (v + 1).toNat = v.toNat + 1 := by
              rw [BitVec.toNat_add]; simp; omega
            have hv_shl : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
            refine wp_join0 (fun m2 => m2 = m) ?_ ?_
            · intro _ m2 hm2
              subst m2
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic => rw [hv1_n]; omega
                · ftactic => exact ⟨rfl, by rw [hv1_n]; omega⟩
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => rfl
                · ftactic => rfl
                · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
