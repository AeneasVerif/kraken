/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.Basic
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
# FrameCalc WP Proof for `asym_load_u64_le`

Proves `asym_load_u64_le_wp` against `asymLoadU64LeSpec ro` (RAM & `.rodata` via `BytesReadable`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `asym_load_u64_le` (`BytesReadable` RAM/`.rodata`). -/
public theorem asym_load_u64_le_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymLoadU64LeSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_load_u64_le_body a m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨bs, hlen, hb, hQ⟩
  unfold Func.wpRoInd asym_load_u64_le_body
  refine wpRoInd_loop_pure (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 (leBytesToNat (bs.take i)), BitVec.ofNat 64 i, ()))
    (μ := fun i => 8 - i) (Inv := fun i => i ≤ 8)
    (hentry := fun J hJ => by dsimp only [wpRoInd, vals, Arg.val]; exact hJ 0 (Nat.zero_le 8))
    (hbody := fun J i hi ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i64]
      by_cases hilt : i < 8
      · have hUlt : (BitVec.ofNat 64 i).ult 8#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (8#64 : BitVec 64).toNat = 8 from rfl, decide_eq_true_eq]; exact hilt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        refine ⟨(bs[i]'(by omega)).toBitVec,
          load_byte_of_bytesReadable hb (i := i) (by omega) (by omega), ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i64]
        have hacc : leBytesToNat (bs.take i) < 2 ^ (8 * i) := by
          have := leBytesToNat_lt (bs.take i); rwa [List.length_take_of_le (by omega)] at this
        have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
        have hgoal := ih (i + 1) (by omega) (by omega)
        rw [leBytesToNat_step bs i (by omega),
          ← bv64_or_byte_shl _ (bs[i]'(by omega)) i hilt hacc, ← hadd1] at hgoal
        rw [hse1]; exact hgoal
      · have hieq : i = 8 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 8).ult 8#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [← hlen, List.take_length]; exact hQ)

#assert_std3 asym_load_u64_le_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519
