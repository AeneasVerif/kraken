/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_rsa_hash_len`

Proves `bssl_rsa_hash_len_wp` against `bsslRsaHashLenSpec` (`0 → 32`, `1 → 48`, `2 → 64`, `_ → 0`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open scoped LeanQbe.T.FC

/-- FrameCalc V2.9 WP proof for `bssl_rsa_hash_len`. -/
public theorem bssl_rsa_hash_len_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslRsaHashLenSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_hash_len_body a m Q X := by
  rintro ⟨hid, ⟨⟩⟩ m Q X hQ
  unfold Func.wpRoInd bssl_rsa_hash_len_body
  dsimp only [bsslRsaHashLenSpec] at hQ
  by_cases h0 : hid = 0#32
  · subst h0; sym => fsteps_nogrp
  · by_cases h1 : hid = 1#32
    · subst h1; sym => fsteps_nogrp
    · by_cases h2 : hid = 2#32
      · subst h2; sym => fsteps_nogrp
      · have hnone : RsaHashAlg.ofId? (UInt32.ofBitVec hid) = none := by
          unfold RsaHashAlg.ofId?
          split
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h0
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h1
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h2
          · rfl
        rw [hnone] at hQ
        sym => fsteps_nogrp

#assert_std3 bssl_rsa_hash_len_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
