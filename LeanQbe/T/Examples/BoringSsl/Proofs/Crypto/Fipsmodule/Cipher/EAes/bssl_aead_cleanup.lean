/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.Basic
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
# FrameCalc WP Proof of `bssl_aead_cleanup`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_aead_cleanup` against `bsslAeadCleanupSpec`. -/
public theorem bssl_aead_cleanup_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslAeadCleanupSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_cleanup_body xs m Q X := by
  rintro ⟨rawCtx, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpRoInd, bssl_aead_cleanup_body]
  refine wpRoInd_call_m hZero ⟨R, by dsimp only [Arg.val]; exact hm, fun m1 hm1 => ?_⟩
  dsimp only [Arg.val] at hm1; sym => fsteps_nogrp; tactic => exact hm1

#assert_std3 bssl_aead_cleanup_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
