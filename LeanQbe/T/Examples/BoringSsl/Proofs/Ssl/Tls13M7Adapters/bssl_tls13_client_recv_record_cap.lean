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
# FrameCalc V2.9 WP Proof of `bssl_tls13_client_recv_record_cap` (`Proofs.Ssl.Tls13M7Adapters`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_tls13_client_recv_record_cap` against
`bsslTls13ClientRecvRecordCapSpec ro`. -/
public theorem bssl_tls13_client_recv_record_cap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCli : Γ.Has "bssl_tls13_client_recv_record" (bsslTls13ClientRecvRecordSpec ro)) :
    ∀ a m Q X, bsslTls13ClientRecvRecordCapSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_cap_body a m Q X := by
  rintro ⟨hsPtr, recPtr, recLen, outRecPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_tls13_client_recv_record_cap_body
  dsimp only [bsslTls13ClientRecvRecordCapSpec] at hpre
  refine FC.Head.wpRoInd_join_group (ts := [])
    (fun () m1 =>
      if hsPtr = 0#64 ∨ outLenPtr = 0#64 then
        Q (-80#32, ()) m1
      else
        let dst := if outRecPtr ≠ 0#64 ∧ ¬ outCap.ult 512#64 then outRecPtr else 0#64
        bsslTls13ClientRecvRecordSpec ro (hsPtr, recPtr, recLen, dst, outLenPtr, ()) m1 Q X) ?_ ?_
  · rintro _ ⟨⟩ m1 h1
    by_cases hHs : hsPtr = 0#64
    · subst hHs; rw [ite_eq_left (Or.inl rfl)] at h1; sym => fsteps
    by_cases hOl : outLenPtr = 0#64
    · subst hOl; rw [ite_eq_left (Or.inr rfl)] at h1; sym => fsteps
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hHs h; exact hOl h)] at h1
    by_cases hOr : outRecPtr = 0#64
    · subst hOr; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at h1
      sym => fsteps; ftactic =>
        exact FC.Head.head_wpRoInd_call rfl (hCli _ m1 Q X h1)
    by_cases hCap : outCap.ult 512#64 = true
    · simp only [hOr, ne_eq, not_false_eq_true, hCap, not_true_eq_false, and_false,
        ↓reduceIte] at h1
      sym => fsteps; ftactic =>
        exact FC.Head.head_wpRoInd_call rfl (hCli _ m1 Q X h1)
    have hCapF : outCap.ult 512#64 = false := Bool.eq_false_iff.mpr hCap
    simp only [hOr, ne_eq, not_false_eq_true, hCapF, Bool.false_eq_true, and_self,
      ↓reduceIte] at h1
    sym => fsteps; ftactic =>
      exact FC.Head.head_wpRoInd_call rfl (hCli _ m1 Q X h1)
  · intro J hJ
    exact withZeroOutLen_store_branch hpre (fun m1 h1 => hJ () m1 h1)

#assert_std3 bssl_tls13_client_recv_record_cap_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters
