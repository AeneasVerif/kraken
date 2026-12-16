/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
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
# FrameCalc WP Proof of `bssl_evp_aead_chacha20_poly1305`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_evp_aead_chacha20_poly1305` against
`bsslEvpAeadChaCha20Poly1305Spec`. -/
public theorem bssl_evp_aead_chacha20_poly1305_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslEvpAeadChaCha20Poly1305Spec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_evp_aead_chacha20_poly1305_body xs m Q X := by
  rintro ⟨⟩ m Q X ⟨p, ha, hQ⟩
  dsimp only [Func.wpRoInd, bssl_evp_aead_chacha20_poly1305_body]
  sym => fsteps_nogrp

#assert_std3 bssl_evp_aead_chacha20_poly1305_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305
