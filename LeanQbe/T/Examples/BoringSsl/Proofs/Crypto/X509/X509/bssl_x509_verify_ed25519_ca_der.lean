/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Proof for `bssl_x509_verify_ed25519_ca_der`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_verify_ed25519_ca_der`. -/
public theorem bssl_x509_verify_ed25519_ca_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDepth : Γ.Has "bssl_x509_verify_ed25519_ca_depth_der"
      (bsslX509VerifyEd25519CaDepthDerSpec ro)) :
    ∀ a m Q X, bsslX509VerifyEd25519CaDerSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_verify_ed25519_ca_der_body a m Q X := by
  rintro ⟨certPtr, certLen, caPtr, outPubPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_verify_ed25519_ca_der_body
  exact wpRoInd_call_has hDepth Q hspec fun _ _ h => h

#assert_std3 bssl_x509_verify_ed25519_ca_der_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
