/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_reassign_queue_stamps
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_reassign_queue_stamps`
(`Proofs.Bump.kissat_reassign_queue_stamps`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- WP soundness proof for `kissat_reassign_queue_stamps` against `reassignQueueStampsSpec`. -/
public theorem kissat_reassign_queue_stamps_wp (Γ : Env) :
    ∀ a m Q X, reassignQueueStampsSpec a m Q X →
      Func.wp Γ kissat_reassign_queue_stamps_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, qn, qs, R, hok, hm, hQ⟩
  have hcv_qn := hok.cur_vars_le_qn
  have hcv_qs := hok.cur_vars_le_qs
  have hqn_lt := hok.qn_lt
  have hqs_lt := hok.qs_lt
  unfold Func.wp kissat_reassign_queue_stamps_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv
        (fun (_st, _cur, steps, ()) m1 => ∃ qs1 : List (BitVec 32),
          qs1.length = qs.length ∧ steps.toNat ≤ h.cur_vars.toNat ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.q_next qn ⋆
            array (t := i32) h.q_stamp qs1 ⋆ R) m1)
        (fun (_st, _cur, steps, ()) _ => h.cur_vars.toNat - steps.toNat)
        (fun J1 hJ1 => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨qs, rfl, Nat.zero_le _, hm⟩)
        (fun J1 (st, cur, steps, ()) m1 ⟨qs1, hqs1, hst_le, hm1⟩ ih1 => ?_)
      rw [Blocks.get_here]; dsimp only
      refine wp_join_group (ts := [])
        (fun _ m2 => ∃ qs2 : List (BitVec 32), qs2.length = qs.length ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.q_next qn ⋆
            array (t := i32) h.q_stamp qs2 ⋆ R) m2)
        ?_ ?_
      · intro _ _ m2 ⟨qs2, hqs2, hm2⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ m3 => Q () m3) ?_ ?_
            · intro _ _ m3 hm3
              rw [Blocks.get_here]
              exact hm3
            · intro _ hJ3
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hqsi_lt : h.q_search_idx.toNat < h.cur_vars.toNat := by bv_omega
                    have hqsi_qs : h.q_search_idx.toNat < qs2.length := by omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply hQ (st.setWidth 64)
                          (qs2[h.q_search_idx.toNat]'hqsi_qs |>.setWidth 64) qs2 _ hqs2
                        framecalc
                · ftactic =>
                    apply hQ (st.setWidth 64) h.q_search_stamp qs2 _ hqs2
                    have hid : ((h.set_q_cur_stamp (st.setWidth 64)).set_q_search_stamp
                        h.q_search_stamp) = h.set_q_cur_stamp (st.setWidth 64) := by
                      cases h; rfl
                    rw [hid]; framecalc
      · intro Jb hJb
        sym =>
          fsteps_nogrp
          · ftactic => bv_omega
          · ftactic =>
              have hcur_lt : cur.toNat < h.cur_vars.toNat := by bv_omega
              have hst_lt : steps.toNat < h.cur_vars.toNat := by bv_omega
              have hstp1 : (steps + 1#64).toNat = steps.toNat + 1 := by
                have := h.cur_vars.isLt; bv_omega
              have hcur_qs : cur.toNat < qs1.length := by omega
              have hcur_qn : cur.toNat < qn.length := by omega
              refine ⟨qs1.set cur.toNat (st + 1#32), by simp [hqs1], by bv_omega, ?_⟩
              framecalc
          · ftactic => exact ⟨qs1, hqs1, hm1⟩
          · ftactic => exact ⟨qs1, hqs1, hm1⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
