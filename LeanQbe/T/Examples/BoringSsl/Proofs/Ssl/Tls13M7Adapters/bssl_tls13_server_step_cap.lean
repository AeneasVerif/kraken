/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_server_step_cap` (`Proofs.Ssl.Tls13M7Adapters`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_tls13_server_step_cap` against
`bsslTls13ServerStepCapSpec ro`. -/
public theorem bssl_tls13_server_step_cap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSrv : Γ.Has "bssl_tls13_server_step" (bsslTls13ServerStepSpec ro)) :
    ∀ a m Q X, bsslTls13ServerStepCapSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_cap_body a m Q X := by
  rintro ⟨ctxPtr, inPtr, inLen, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_tls13_server_step_cap_body
  dsimp only [bsslTls13ServerStepCapSpec] at hpre
  refine FC.Head.wpRoInd_join_group (ts := [])
    (fun () m1 =>
      if ctxPtr = 0#64 ∨ outLenPtr = 0#64 then
        Q (-80#32, ()) m1
      else
        let dst := if outPtr ≠ 0#64 ∧ ¬ outCap.ult 16384#64 then outPtr else 0#64
        bsslTls13ServerStepSpec ro (ctxPtr, inPtr, inLen, dst, outLenPtr, ()) m1 Q X) ?_ ?_
  · rintro _ ⟨⟩ m1 h1
    by_cases hCtx : ctxPtr = 0#64
    · subst hCtx; rw [ite_eq_left (Or.inl rfl)] at h1; sym => fsteps
    by_cases hOl : outLenPtr = 0#64
    · subst hOl; rw [ite_eq_left (Or.inr rfl)] at h1; sym => fsteps
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hCtx h; exact hOl h)] at h1
    by_cases hOut : outPtr = 0#64
    · subst hOut; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at h1
      sym => fsteps; ftactic =>
        exact FC.Head.head_wpRoInd_call rfl (hSrv _ m1 Q X h1)
    by_cases hCap : outCap.ult 16384#64 = true
    · simp only [hOut, ne_eq, not_false_eq_true, hCap, not_true_eq_false, and_false,
        ↓reduceIte] at h1
      sym => fsteps; ftactic =>
        exact FC.Head.head_wpRoInd_call rfl (hSrv _ m1 Q X h1)
    have hCapF : outCap.ult 16384#64 = false := Bool.eq_false_iff.mpr hCap
    simp only [hOut, ne_eq, not_false_eq_true, hCapF, Bool.false_eq_true, and_self,
      ↓reduceIte] at h1
    sym => fsteps; ftactic =>
      exact FC.Head.head_wpRoInd_call rfl (hSrv _ m1 Q X h1)
  · intro J hJ
    exact withZeroOutLen_store_branch hpre (fun m1 h1 => hJ () m1 h1)

#assert_std3 bssl_tls13_server_step_cap_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters
