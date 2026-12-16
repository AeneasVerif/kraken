/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.Basic
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof of `bssl_aead_chacha_init`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

/-- WP soundness proof for `bssl_aead_chacha_init` against `bsslAeadChachaInitSpec`. -/
public theorem bssl_aead_chacha_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hKey : Γ.Has "aead_key_init" (aeadKeyInitSpec ro)) :
    ∀ xs m Q X, bsslAeadChachaInitSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_chacha_init_body xs m Q X := by
  rintro ⟨ctx, keyPtr, keyLen, tagLen, ⟨⟩⟩ m Q X hspec
  exact aead_init_aux hKey hspec

#assert_std3 bssl_aead_chacha_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305
