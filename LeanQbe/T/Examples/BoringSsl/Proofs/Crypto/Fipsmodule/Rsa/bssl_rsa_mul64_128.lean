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
# FrameCalc V2.9 WP Proof of `bssl_rsa_mul64_128`

Proves `bssl_rsa_mul64_128_wp` against `bsslRsaMul64128Spec`: branchless 32-bit-split
`64×64 → 128` multiply matching `Ref.RsaPss.mul64Split`.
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

/-- FrameCalc V2.9 WP proof for `bssl_rsa_mul64_128`. -/
public theorem bssl_rsa_mul64_128_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslRsaMul64128Spec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_mul64_128_body a m Q X := by
  rintro ⟨a, b, outHiPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wpRoInd bssl_rsa_mul64_128_body
  sym => fsteps_nogrp; tactic =>
    rename_i hpost
    have hhi : (a >>> 32 * (b >>> 32) + ((a &&& 4294967295#64) * (b >>> 32)) >>> 32 +
        ((a >>> 32) * (b &&& 4294967295#64)) >>> 32 +
        (((a &&& 4294967295#64) * (b &&& 4294967295#64)) >>> 32 +
          ((a &&& 4294967295#64) * (b >>> 32) &&& 4294967295#64) +
          ((a >>> 32) * (b &&& 4294967295#64) &&& 4294967295#64)) >>> 32) =
        (mul64Split (UInt64.ofBitVec a) (UInt64.ofBitVec b)).2.toBitVec := rfl
    dsimp only [cell64, bytes] at hpost ⊢
    simpa only [hhi] using hpost

#assert_std3 bssl_rsa_mul64_128_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
