/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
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
# FrameCalc WP Proof for `ecdsa_mul64_128`

Proves `ecdsa_mul64_128_wp` against `ecdsaMul64128Spec` (`mulSplit64 a.toNat b.toNat`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_mul64_128`. -/
public theorem ecdsa_mul64_128_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, ecdsaMul64128Spec a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_mul64_128_body a m Q X := by
  rintro ⟨a, b, outLo, outHi, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  obtain ⟨vLo, hm1⟩ := region_to_cell64 (by fperm hm0 : (region outLo 8 ⋆ (region outHi 8 ⋆ R)) m)
  obtain ⟨vHi, hm2⟩ := region_to_cell64 (by fperm hm1 : (region outHi 8 ⋆ (cell64 outLo vLo ⋆ R)) m)
  have hm2' : (cell64 outLo vLo ⋆ (cell64 outHi vHi ⋆ R)) m := by fperm hm2
  unfold Func.wpRoInd ecdsa_mul64_128_body
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  have hse32 : (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 := by decide
  simp only [hse32]
  have ⟨hlo, hhi⟩ := mul64_split32_spec a b
  obtain ⟨hst1, hm3⟩ := store_cell64 (BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).1) hm2'
  have hlo' : (((a &&& (4294967295 : BitVec 64)) * (b &&& (4294967295 : BitVec 64)) &&&
      (4294967295 : BitVec 64)) |||
      ((((a &&& (4294967295 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) >>> 32 +
        ((a &&& (4294967295 : BitVec 64)) * (b >>> 32) &&& (4294967295 : BitVec 64))) +
        ((a >>> 32) * (b &&& (4294967295 : BitVec 64)) &&& (4294967295 : BitVec 64))) <<< 32) =
      BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).1 := hlo
  rw [hlo']
  refine ⟨hst1, ?_⟩
  have hhi' : ((((a >>> 32) * (b >>> 32) +
      ((a &&& (4294967295 : BitVec 64)) * (b >>> 32)) >>> 32) +
      ((a >>> 32) * (b &&& (4294967295 : BitVec 64))) >>> 32) +
      ((((a &&& (4294967295 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) >>> 32 +
        ((a &&& (4294967295 : BitVec 64)) * (b >>> 32) &&& (4294967295 : BitVec 64))) +
        ((a >>> 32) * (b &&& (4294967295 : BitVec 64)) &&& (4294967295 : BitVec 64))) >>> 32) =
      BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).2 := hhi
  rw [hhi']
  obtain ⟨hst2, hm4⟩ := store_cell64 (BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).2)
    (by fperm hm3 : (cell64 outHi vHi ⋆ (cell64 outLo _ ⋆ R)) _)
  exact ⟨hst2, hQ _ (by fperm hm4)⟩

#assert_std3 ecdsa_mul64_128_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
