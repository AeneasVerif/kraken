/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_assign`

(`Proofs/Backtrack/kissat_assign.lean`, `set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack

/-- One-step tail-call wrapper for `kissat_assign`, usable by both `assignSpec` and shims. -/
public theorem kissat_assign_wp_at (Γ : Env) {p : BitVec 64} {h : FullHdr}
    {lit rsn : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hm : (Eq (h.At p) ⋆ R) m)
    (hCall : Γ "kissat_assign_at_level" [i64, i32, i32, i32] []
      (p, lit, rsn, BitVec.ofNat 32 h.cur_level.toNat, ()) m (fun () m' => Q () m') X) :
    Func.wp Γ kissat_assign_body (p, lit, rsn, ()) m Q X := by
  unfold kissat_assign_body
  dsimp only [Func.wp]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine LeanQbe.T.wp_call_of_spec _ _ ?_
        rw [bv32_trunc64_eq_ofNat]
        exact hCall

/-- WP soundness proof for `kissat_assign`. -/
public theorem kissat_assign_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec) :
    ∀ a m Q X, assignSpec a m Q X → Func.wp Γ kissat_assign_body a m Q X := by
  rintro ⟨p, lit, rsn, ⟨⟩⟩ m Q X
    ⟨h, vals, ph, fl, lvl, rsns, trl, tpos, R, hok, hBranch⟩
  by_cases hc : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vals[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ BitVec.ofNat 32 h.cur_level.toNat ≠ 0#32
  · rw [ite_eq_left hc] at hBranch
    rcases hBranch with ⟨hm, hPost⟩
    have hm0 : (Eq (h.At p) ⋆
        (array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
          array (t := i32) h.trail_pos tpos ⋆ R)) m := by
      dsimp only [AssignMem] at hm; exact sep_ac hm
    exact kissat_assign_wp_at Γ hm0
      (hAssign (p, lit, rsn, BitVec.ofNat 32 h.cur_level.toNat, ())
        _ _ X ⟨h, vals, ph, fl, lvl, rsns, trl, tpos, R, hok,
          by rw [ite_eq_left hc]; exact ⟨hm, hPost⟩⟩)
  · rw [ite_eq_right hc] at hBranch
    rcases hBranch with ⟨qp, qn, qs, hp, ps, sc, hdeact, hm, hPost⟩
    have hm0 : (Eq (h.At p) ⋆
        (array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
          array (t := i32) h.trail_pos tpos ⋆ AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R)) m := by
      dsimp only [AssignMem] at hm; exact sep_ac hm
    exact kissat_assign_wp_at Γ hm0
      (hAssign (p, lit, rsn, BitVec.ofNat 32 h.cur_level.toNat, ())
        _ _ X ⟨h, vals, ph, fl, lvl, rsns, trl, tpos, R, hok,
          by rw [ite_eq_right hc]; exact ⟨qp, qn, qs, hp, ps, sc, hdeact, hm, hPost⟩⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
