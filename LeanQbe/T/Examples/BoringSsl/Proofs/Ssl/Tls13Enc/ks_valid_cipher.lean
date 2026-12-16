/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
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
# WP Soundness Proof for `ks_valid_cipher` (`Proofs.Ssl.Tls13Enc.ks_valid_cipher`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open scoped LeanQbe.T.FC

/-- WP soundness proof for `ks_valid_cipher` against `ksValidCipherSpec`. -/
public theorem ks_valid_cipher_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, ksValidCipherSpec a m Q X → Func.wpRoInd ro Γ Ψ ks_valid_cipher_body a m Q X := by
  rintro ⟨cid, ⟨⟩⟩ m Q X hQ; dsimp only [ksValidCipherSpec] at hQ
  unfold Func.wpRoInd ks_valid_cipher_body
  by_cases h1 : cid = 0x1301#16
  · subst h1; simp only [true_or, ↓reduceIte] at hQ; sym => fsteps
  · by_cases h2 : cid = 0x1302#16
    · subst h2; simp only [true_or, or_true, ↓reduceIte] at hQ; sym => fsteps
    · by_cases h3 : cid = 0x1303#16
      · subst h3; simp only [or_true, ↓reduceIte] at hQ; sym => fsteps
      · simp only [h1, h2, h3, or_self, ↓reduceIte] at hQ
        have hne : ∀ v : BitVec 16, cid ≠ v → cid.setWidth 32 ≠ v.setWidth 32 := fun v h he =>
          h (by have := congrArg (BitVec.setWidth 16) he; simpa using this)
        have h1' := hne 0x1301#16 h1; have h2' := hne 0x1302#16 h2; have h3' := hne 0x1303#16 h3
        sym => fsteps

#assert_std3 ks_valid_cipher_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
