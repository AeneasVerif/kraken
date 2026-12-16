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
# FrameCalc V2.9 WP Proof of `bssl_default_x509_method`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509

/-- `bssl_default_x509_method()` resolves `.data.rel.ro` `"k_bssl_x509_method__ro_bytes"`. -/
public theorem bssl_default_x509_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslDefaultX509MethodSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_default_x509_method_body a m Q X := by
  rintro ⟨⟩ m Q X ⟨p, hp, hQ⟩
  exact ⟨p, hp, hQ⟩

#assert_std3 bssl_default_x509_method_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509
