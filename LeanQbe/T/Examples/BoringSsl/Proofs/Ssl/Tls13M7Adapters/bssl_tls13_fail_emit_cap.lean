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
# FrameCalc V2.9 WP Proof of `bssl_tls13_fail_emit_cap` (`Proofs.Ssl.Tls13M7Adapters`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_tls13_fail_emit_cap` against
`bsslTls13FailEmitCapSpec ro`. -/
public theorem bssl_tls13_fail_emit_cap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailClosed : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro)) :
    ∀ a m Q X, bsslTls13FailEmitCapSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_fail_emit_cap_body a m Q X := by
  rintro ⟨hsPtr, alert, outPtr, outLenPtr, outCap, allowPlain, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_tls13_fail_emit_cap_body
  dsimp only [bsslTls13FailEmitCapSpec] at hpre
  refine FC.Head.wpRoInd_join_group (ts := [])
    (fun () m1 =>
      if outLenPtr = 0#64 ∨ outPtr = 0#64 ∨ outCap.ult 64#64 then
        bsslTls13FailClosedSpec ro (hsPtr, alert, ()) m1 (fun () m' => Q (-alert, ()) m') X
      else
        bsslTls13FailEmitSpec ro (hsPtr, alert, outPtr, outLenPtr, allowPlain, ()) m1 Q X) ?_ ?_
  · rintro _ ⟨⟩ m1 h1
    by_cases hBad : outLenPtr = 0#64 ∨ outPtr = 0#64 ∨ outCap.ult 64#64
    · rw [ite_eq_left hBad] at h1
      rcases hBad with hl0 | ho0 | hlt
      · subst hl0
        sym => fsteps; ftactic =>
          exact FC.Head.head_wpRoInd_call rfl (hFailClosed _ m1 _ X h1)
      · subst ho0
        by_cases hl0 : outLenPtr = 0#64
        · subst hl0
          sym => fsteps; ftactic =>
            exact FC.Head.head_wpRoInd_call rfl (hFailClosed _ m1 _ X h1)
        · sym => fsteps; ftactic =>
            exact FC.Head.head_wpRoInd_call rfl (hFailClosed _ m1 _ X h1)
      · by_cases hl0 : outLenPtr = 0#64
        · subst hl0
          sym => fsteps; ftactic =>
            exact FC.Head.head_wpRoInd_call rfl (hFailClosed _ m1 _ X h1)
        · by_cases ho0 : outPtr = 0#64
          · subst ho0
            sym => fsteps; ftactic =>
              exact FC.Head.head_wpRoInd_call rfl (hFailClosed _ m1 _ X h1)
          · sym => fsteps; ftactic =>
              exact FC.Head.head_wpRoInd_call rfl (hFailClosed _ m1 _ X h1)
    · rw [ite_eq_right hBad] at h1
      have hlNe : outLenPtr ≠ 0#64 := fun h => hBad (Or.inl h)
      have hoNe : outPtr ≠ 0#64 := fun h => hBad (Or.inr (Or.inl h))
      have hge : outCap.ult 64#64 = false :=
        Bool.eq_false_iff.mpr fun h => hBad (Or.inr (Or.inr h))
      sym => fsteps; ftactic =>
        exact FC.Head.head_wpRoInd_call rfl (hFailEmit _ m1 Q X h1)
  · intro J hJ
    exact withZeroOutLen_store_branch hpre (fun m1 h1 => hJ () m1 h1)

#assert_std3 bssl_tls13_fail_emit_cap_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters
