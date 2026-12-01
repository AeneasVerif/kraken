/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ilog10
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_ilog10` (`Proofs.Limits.kissat_ilog10`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem kissat_ilog10_wp (_Γ : Env) :
    ∀ a m Q X, ilog10Spec a m Q X → Func.wp _Γ kissat_ilog10_body a m Q X := by
  intro (x, ()) m Q X hQ
  unfold Func.wp kissat_ilog10_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_loop_inv (ts := [i64, i64])
        (fun (r, _p, ()) ml => ml = m ∧ 1 ≤ r.toNat ∧ r.toNat ≤ 19)
        (fun (r, _p, ()) _ => 19 - r.toNat) ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨rfl, by decide, by decide⟩
      · rintro _ ⟨r, p, ⟨⟩⟩ ml ⟨rfl, hr1, hr19⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          all_goals ftactic => (
            first
            | exact hr1
            | exact hr19
            | (have hrlt : r.toNat < 19 := by assumption
               change 19 - (r + 1#64).toNat < 19 - r.toNat
               bv_omega)
            | (have hrlt : r.toNat < 19 := by assumption
               refine ⟨rfl, ?_, ?_⟩ <;> bv_omega)))

end LeanQbe.T.Examples.Kissat.Proofs.Limits
