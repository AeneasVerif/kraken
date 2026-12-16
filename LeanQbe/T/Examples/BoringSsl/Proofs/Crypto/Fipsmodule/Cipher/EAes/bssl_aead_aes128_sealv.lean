/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProofs
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.GcmCore
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof of `bssl_aead_aes128_sealv`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes

/-- WP soundness proof for `bssl_aead_aes128_sealv` against `bsslAeadAes128SealvSpec`. -/
public theorem bssl_aead_aes128_sealv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    (hSeal : Γ.Has "aes128_gcm_bssl_seal" (AesGcm.aesGcmBsslSealSpec false))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslAeadAes128SealvSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_aes128_sealv_body xs m Q X :=
  aead_gcm_sealv_core ro Γ Ψ false hFill hSeal hZero

#assert_std3 bssl_aead_aes128_sealv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
