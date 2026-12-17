/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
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
# FrameCalc V2.9 WP Proof for `asym_be32_lt`

Proves `asym_be32_lt_wp` against `asymBe32LtSpec ro` (32-byte big-endian unsigned `<` for
P-256 coordinate prime bound checks).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem foldl_be_eq (acc : Nat) (bs : List UInt8) :
    bs.foldl (fun a b => a * 256 + b.toNat) acc = acc * 256 ^ bs.length + fromBytesBE bs := by
  induction bs generalizing acc with
  | nil => simp [fromBytesBE]
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ, fromBytesBE]
    rw [ih (acc * 256 + b.toNat), ih (0 * 256 + b.toNat)]
    have h1 : (acc * 256 + b.toNat) * 256 ^ rest.length =
        acc * (256 ^ rest.length * 256) + b.toNat * 256 ^ rest.length := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ rest.length)]
    rw [h1, Nat.zero_mul, Nat.zero_add]; omega

private theorem fromBytesBE_lt_pow (bs : List UInt8) : fromBytesBE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [fromBytesBE]
  | cons b rest ih =>
    have h := foldl_be_eq b.toNat rest
    have hcons : fromBytesBE (b :: rest) = b.toNat * 256 ^ rest.length + fromBytesBE rest := by
      simpa [fromBytesBE] using h
    rw [hcons, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have hmul : (b.toNat + 1) * 256 ^ rest.length ≤ 256 * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 256] at hmul
    omega

private theorem fromBytesBE_cons_lt_iff (a b : UInt8) (as bs : List UInt8)
    (hlen : as.length = bs.length) :
    (fromBytesBE (a :: as) < fromBytesBE (b :: bs)) ↔
      (a < b ∨ (a = b ∧ fromBytesBE as < fromBytesBE bs)) := by
  have ha := foldl_be_eq a.toNat as
  have hb := foldl_be_eq b.toNat bs
  have hca : fromBytesBE (a :: as) = a.toNat * 256 ^ as.length + fromBytesBE as := by
    simpa [fromBytesBE] using ha
  have hcb : fromBytesBE (b :: bs) = b.toNat * 256 ^ bs.length + fromBytesBE bs := by
    simpa [fromBytesBE] using hb
  rw [hca, hcb, hlen]
  have hra : fromBytesBE as < 256 ^ bs.length := hlen ▸ fromBytesBE_lt_pow as
  have hrb : fromBytesBE bs < 256 ^ bs.length := fromBytesBE_lt_pow bs
  constructor
  · intro hlt
    by_cases hab : a.toNat < b.toNat
    · exact Or.inl (UInt8.lt_iff_toNat_lt.mpr hab)
    · by_cases hba : b.toNat < a.toNat
      · have hle : (b.toNat + 1) * 256 ^ bs.length ≤ a.toNat * 256 ^ bs.length :=
          Nat.mul_le_mul_right _ hba
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      · have heq : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          simp only [UInt8.toNat_toBitVec]; omega))
        subst heq; exact Or.inr ⟨rfl, by omega⟩
  · rintro (hlt | ⟨rfl, htl⟩)
    · have hab : a.toNat < b.toNat := UInt8.lt_iff_toNat_lt.mp hlt
      have hle : (a.toNat + 1) * 256 ^ bs.length ≤ b.toNat * 256 ^ bs.length :=
        Nat.mul_le_mul_right _ hab
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
    · omega

/-- Canonical FrameCalc V2.9 WP proof for `asym_be32_lt`. -/
public theorem asym_be32_lt_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymBe32LtSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_be32_lt_body a m Q X := by
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨aBs, bBs, haLen, hbLen, haMem, hbMem, hQ⟩
  unfold Func.wpRoInd asym_be32_lt_body
  refine wpRoInd_loop_pure (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 i, ())) (μ := fun i => 32 - i)
    (Inv := fun i => i ≤ 32 ∧
      decide (fromBytesBE (aBs.drop i) < fromBytesBE (bBs.drop i)) =
        decide (fromBytesBE aBs < fromBytesBE bBs))
    (hentry := fun J hJ => hJ 0 ⟨Nat.zero_le 32, rfl⟩)
    (hbody := fun J i ⟨hi, hInv⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64]
      by_cases hlt : i < 32
      · have hUlt : (BitVec.ofNat 64 i).ult 32#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (32#64 : BitVec 64).toNat = 32 from rfl, decide_eq_true_eq]; exact hlt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        have hLdA := load_byte_of_bytesReadable haMem (i := i) (by omega) (by omega)
        have hLdB := load_byte_of_bytesReadable hbMem (i := i) (by omega) (by omega)
        let ai := aBs[i]'(by omega); let bi := bBs[i]'(by omega)
        refine ⟨ai.toBitVec, hLdA, bi.toBitVec, hLdB, ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i8, i32, i64]
        have hDropA : aBs.drop i = ai :: aBs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        have hDropB : bBs.drop i = bi :: bBs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        have hlenD : (aBs.drop (i + 1)).length = (bBs.drop (i + 1)).length := by
          simp [haLen, hbLen]
        have hiff := fromBytesBE_cons_lt_iff ai bi (aBs.drop (i + 1)) (bBs.drop (i + 1)) hlenD
        rw [hDropA, hDropB] at hInv
        rw [bv8_zext32_slt_iff ai bi]
        by_cases hLtB : ai < bi
        · have hTrue : decide (fromBytesBE aBs < fromBytesBE bBs) = true := by
            rw [← hInv, decide_eq_true_eq]; exact hiff.mpr (Or.inl hLtB)
          exact ⟨fun _ => by simpa [of_decide_eq_true hTrue] using hQ,
            fun hf => absurd ((decide_eq_true hLtB).symm.trans hf) (by decide)⟩
        · refine ⟨fun ht => absurd ((decide_eq_false hLtB).symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨ai.toBitVec, hLdA, bi.toBitVec, hLdB, ?_⟩
          rw [bv8_zext32_slt_iff bi ai]
          by_cases hGtB : bi < ai
          · have hFalse : decide (fromBytesBE aBs < fromBytesBE bBs) = false := by
              rw [← hInv, decide_eq_false_iff_not]; intro h
              rcases hiff.mp h with h1 | ⟨heq, _⟩
              · exact hLtB h1
              · rw [heq] at hGtB; exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hGtB)
            exact ⟨fun _ => by simpa [of_decide_eq_false hFalse] using hQ,
              fun hf => absurd ((decide_eq_true hGtB).symm.trans hf) (by decide)⟩
          · refine ⟨fun ht => absurd ((decide_eq_false hGtB).symm.trans ht) (by decide),
              fun _ => ?_⟩
            have heq : ai = bi := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
              have h1 := mt UInt8.lt_iff_toNat_lt.mpr hLtB
              have h2 := mt UInt8.lt_iff_toNat_lt.mpr hGtB
              simp only [UInt8.toNat_toBitVec]; omega))
            have hStepInv :
                decide (fromBytesBE (aBs.drop (i + 1)) < fromBytesBE (bBs.drop (i + 1))) =
                decide (fromBytesBE aBs < fromBytesBE bBs) := by
              rw [← hInv]; apply decide_eq_decide.mpr
              rw [hiff, heq]; simp [show ¬ (bi < bi) by
                rw [UInt8.lt_iff_toNat_lt]; exact Nat.lt_irrefl _]
            rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq i (by omega)]
            exact ih (i + 1) (by omega) ⟨by omega, hStepInv⟩
      · have hieq : i = 32 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 32).ult 32#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)] at hInv
        have hFalse : decide (fromBytesBE aBs < fromBytesBE bBs) = false := by
          rw [← hInv]; decide
        dsimp only [wpRoInd, vals, Arg.val]
        simpa [of_decide_eq_false hFalse] using hQ)

#assert_std3 asym_be32_lt_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
