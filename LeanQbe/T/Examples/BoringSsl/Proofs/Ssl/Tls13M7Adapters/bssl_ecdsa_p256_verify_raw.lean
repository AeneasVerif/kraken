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
# FrameCalc V2.9 WP Proof of `bssl_ecdsa_p256_verify_raw` (`Proofs.Ssl.Tls13M7Adapters`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_ecdsa_p256_verify_raw` against
`bsslEcdsaP256VerifyRawSpec ro`. -/
public theorem bssl_ecdsa_p256_verify_raw_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFix : Γ.Has "bssl_ecdsa_verify_p256_fixed" (bsslEcdsaVerifyP256FixedSpec ro)) :
    ∀ a m Q X, bsslEcdsaP256VerifyRawSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_p256_verify_raw_body a m Q X := by
  rintro ⟨pubPtr, digPtr, sigPtr, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_ecdsa_p256_verify_raw_body
  exact FC.Head.head_wpRoInd_call rfl (hFix (pubPtr, digPtr, sigPtr, ()) m Q X hpre)

#assert_std3 bssl_ecdsa_p256_verify_raw_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters
