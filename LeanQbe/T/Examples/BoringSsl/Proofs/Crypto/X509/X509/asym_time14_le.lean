/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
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
# FrameCalc WP Proof for `asym_time14_le`

Proves `asym_time14_le_wp` against `asymTime14LeSpec ro` (`BytesReadable` RAM/`.rodata`, exact
`bytesLexLe`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv8_zext32_slt_iff (a b : UInt8) :
    (BitVec.setWidth 32 a.toBitVec).slt (BitVec.setWidth 32 b.toBitVec) = decide (a < b) := by
  have haLt : 2 * (BitVec.setWidth 32 a.toBitVec).toNat < 2 ^ 32 := by
    rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
    have := a.toNat_lt; omega
  have hbLt : 2 * (BitVec.setWidth 32 b.toBitVec).toNat < 2 ^ 32 := by
    rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec]
    have := b.toNat_lt; omega
  have ha : (BitVec.setWidth 32 a.toBitVec).toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt haLt, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      UInt8.toNat_toBitVec]
  have hb : (BitVec.setWidth 32 b.toBitVec).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt hbLt, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      UInt8.toNat_toBitVec]
  simp only [BitVec.slt, ha, hb, UInt8.lt_iff_toNat_lt, Int.ofNat_lt]

/-- Canonical FrameCalc V2.9 WP proof for `asym_time14_le`. -/
public theorem asym_time14_le_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymTime14LeSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_time14_le_body a m Q X := by
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨aBs, bBs, haLen, hbLen, haMem, hbMem, hQ⟩
  unfold Func.wpRoInd asym_time14_le_body
  refine wpRoInd_loop_pure (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 i, ())) (μ := fun i => 14 - i)
    (Inv := fun i => i ≤ 14 ∧ bytesLexLe (aBs.drop i) (bBs.drop i) = bytesLexLe aBs bBs)
    (hentry := fun J hJ => hJ 0 ⟨Nat.zero_le 14, rfl⟩)
    (hbody := fun J i ⟨hi, hInv⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64]
      by_cases hlt : i < 14
      · have hUlt : (BitVec.ofNat 64 i).ult 14#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (14#64 : BitVec 64).toNat = 14 from rfl, decide_eq_true_eq]; exact hlt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        have hLdA := load_byte_of_bytesReadable haMem (i := i) (by omega) (by omega)
        have hLdB := load_byte_of_bytesReadable hbMem (i := i) (by omega) (by omega)
        let ai := aBs[i]'(by omega); let bi := bBs[i]'(by omega)
        refine ⟨ai.toBitVec, hLdA, bi.toBitVec, hLdB, ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i8, i32, i64]
        have hDropA : aBs.drop i = ai :: aBs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        have hDropB : bBs.drop i = bi :: bBs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        rw [hDropA, hDropB, bytesLexLe] at hInv
        rw [bv8_zext32_slt_iff ai bi]
        by_cases hLtB : ai < bi
        · simp only [hLtB, ↓reduceIte] at hInv
          have hDecT : decide (ai < bi) = true := decide_eq_true hLtB
          exact ⟨fun _ => by simpa [← hInv] using hQ,
            fun hf => absurd (hDecT.symm.trans hf) (by decide)⟩
        · simp only [hLtB, ↓reduceIte] at hInv
          have hDecF : decide (ai < bi) = false := decide_eq_false hLtB
          refine ⟨fun ht => absurd (hDecF.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨ai.toBitVec, hLdA, bi.toBitVec, hLdB, ?_⟩
          rw [bv8_zext32_slt_iff bi ai]
          by_cases hGtB : bi < ai
          · simp only [show ai > bi from hGtB, ↓reduceIte] at hInv
            have hDecT : decide (bi < ai) = true := decide_eq_true hGtB
            exact ⟨fun _ => by simpa [← hInv] using hQ,
              fun hf => absurd (hDecT.symm.trans hf) (by decide)⟩
          · simp only [show ¬ ai > bi from hGtB, ↓reduceIte] at hInv
            have hDecF : decide (bi < ai) = false := decide_eq_false hGtB
            refine ⟨fun ht => absurd (hDecF.symm.trans ht) (by decide), fun _ => ?_⟩
            have hAdd : BitVec.ofNat 64 i + BitVec.signExtend 64 (1 : BitVec 32) =
                BitVec.ofNat 64 (i + 1) := by
              rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
            rw [hAdd]; exact ih (i + 1) (by omega) ⟨by omega, hInv⟩
      · have hieq : i = 14 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 14).ult 14#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [List.drop_eq_nil_of_le (by omega), bytesLexLe] at hInv
        dsimp only [wpRoInd, vals, Arg.val]; simpa [← hInv] using hQ)

#assert_std3 asym_time14_le_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
