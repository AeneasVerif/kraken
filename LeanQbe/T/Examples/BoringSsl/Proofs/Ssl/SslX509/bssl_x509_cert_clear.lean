/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_x509_cert_clear` (`Proofs.Ssl.SslX509.bssl_x509_cert_clear`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509

/-- `bssl_x509_cert_clear(cert)` is a memory-preserving no-op. -/
public theorem bssl_x509_cert_clear_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslX509CertClearSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_cert_clear_body a m Q X := by
  rintro ⟨_, ⟨⟩⟩ m Q X hQ
  exact hQ

#assert_std3 bssl_x509_cert_clear_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509
