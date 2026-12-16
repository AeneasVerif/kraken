/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `hs_step_encrypted_ext`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open scoped LeanQbe.T.FC

/-- `hs_step_encrypted_ext` wraps `hs_step_encrypted_ext_inner` with fail-closed secret wipe. -/
public theorem hs_step_encrypted_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInner : Γ.Has "hs_step_encrypted_ext_inner" (hsStepEncryptedExtInnerSpec ro))
    (hFail : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro)) :
    ∀ xs m Q X, hsStepEncryptedExtSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_step_encrypted_ext_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X hspec
  dsimp only [hsStepEncryptedExtSpec, wrapFailClosedSpec] at hspec
  unfold Func.wpRoInd hs_step_encrypted_ext_body
  dsimp only [wpRoInd, vals, Arg.val]
  exact ⟨_, _, hInner _ _ _ _ hspec,
    fun ⟨rc, ⟨⟩⟩ m1 h1 => wpRoInd_fail_closed_branch hFail h1, fun _ _ _ _ hx => hx⟩

#assert_std3 hs_step_encrypted_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
