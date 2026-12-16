/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.VerifyCore
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Proof for `bssl_x509_verify_ed25519_ca_depth_der`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_verify_ed25519_ca_depth_der`. -/
public theorem bssl_x509_verify_ed25519_ca_depth_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hImpl : Γ.Has "asym_extract_ed25519_cert_impl" (asymExtractEd25519CertImplSpec ro))
    (hVer : Γ.Has "bssl_ed25519_verify" (bsslEd25519VerifySpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslX509VerifyEd25519CaDepthDerSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_verify_ed25519_ca_depth_der_body a m Q X := by
  rintro ⟨certPtr, certLen, caPtr, outPubPtr, depthBelow, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_verify_ed25519_ca_depth_der_body
  exact wpRoInd_x509_verify_core hImpl hVer hZero certPtr certLen caPtr outPubPtr
    (Arg.imm 1#32) (Arg.var depthBelow) m Q X hspec

#assert_std3 bssl_x509_verify_ed25519_ca_depth_der_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
