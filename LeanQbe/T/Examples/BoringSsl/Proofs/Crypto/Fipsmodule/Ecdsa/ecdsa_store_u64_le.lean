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
# FrameCalc WP Proof for `ecdsa_store_u64_le`

Proves `ecdsa_store_u64_le_wp` against `ecdsaStoreU64LeSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv64_shr_byte_eq (v : BitVec 64) (i : Nat) (hi : i < 8) :
    UInt8.ofNat (((v >>> ((BitVec.ofNat 64 i * 8#64).toNat % 64)) &&& 255#64).setWidth 8).toNat =
      (Int.toBytes 8 v.toInt)[i]'(by rw [Int.toBytes_length]; exact hi) := by
  have hsh : (BitVec.ofNat 64 i * 8#64).toNat % 64 = 8 * i := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), show (8 : Nat) % 2 ^ 64 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64), Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega : 8 * i < 64)]
  have hdec : Int.toBytes 8 v.toInt = decodeBytesAux v.toNat 8 := by
    have hlen : (Int.toBytes 8 v.toInt).length = 8 := Int.toBytes_length 8 v.toInt
    have hle : littleEndian (Int.toBytes 8 v.toInt) = v.toNat := by
      have h := ecdsa_littleEndian_bytes64 [v]
      simpa [bytes64, limbsVal] using h
    have hd := (decodeBytesAux_eq_iff v.toNat (Int.toBytes 8 v.toInt)).mpr
      (by rw [hlen, hle, Nat.mod_eq_of_lt v.isLt])
    rw [hlen] at hd; exact hd.symm
  have hget : ∀ (k n j : Nat) (hj : j < k),
      (decodeBytesAux n k)[j]'(by rw [decodeBytesAux_length]; exact hj) =
        UInt8.ofNat ((n / 2 ^ (8 * j)) % 256) := by
    intro k; induction k with
    | zero => intro _ _ hj; omega
    | succ k ih =>
      intro n j hj
      cases j with
      | zero => simp [decodeBytesAux]
      | succ j =>
        simp only [decodeBytesAux, List.getElem_cons_succ]
        rw [ih _ j (by omega)]
        congr 2; rw [Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add, Nat.mul_comm]
  have hget8 := hget 8 v.toNat i hi
  simp only [hdec, hget8, hsh, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1
      from rfl]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_store_u64_le`. -/
public theorem ecdsa_store_u64_le_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, ecdsaStoreU64LeSpec a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_store_u64_le_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  obtain ⟨bs0, hlen0, hmB0⟩ := sep_region_to_bytes hm0
  unfold Func.wpRoInd ecdsa_store_u64_le_body
  let target := Int.toBytes 8 v.toInt
  have htlen : target.length = 8 := Int.toBytes_length 8 v.toInt
  refine wpRoInd_loop_mem (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
    (μ := fun i => 8 - i)
    (Inv := fun i ml => i ≤ 8 ∧ ∃ cur : List UInt8, cur.length = 8 ∧
      cur.take i = target.take i ∧ (Eq (cur.At p) ⋆ R) ml)
    (hentry := fun J hJ => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hJ 0 m ⟨Nat.zero_le 8, bs0, hlen0, rfl, hmB0⟩)
    (hbody := fun J i ml ⟨hi, cur, hcurL, hpref, hml⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i64]
      by_cases hilt : i < 8
      · have hUlt : (BitVec.ofNat 64 i).ult 8#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (8#64 : BitVec 64).toNat = 8 from rfl, decide_eq_true_eq]; exact hilt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        let bv : BitVec 8 :=
          ((v >>> ((BitVec.ofNat 64 i * 8#64).toNat % 64)) &&& 255#64).setWidth 8
        obtain ⟨hst, hm'⟩ := Base.store_byte_off p cur 8 i bv R ml hcurL hilt (by decide) hml
        refine ⟨hst, ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i64]
        have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        rw [hadd1]
        have hbvEq : BitVec.setWidth 8 (v >>> ((BitVec.ofNat 64 i * (8 : BitVec 64)).toNat % 64)
            &&& (255 : BitVec 64)) = bv := rfl
        rw [hbvEq]
        refine ih (i + 1) _ (by omega) ⟨by omega, cur.set i (UInt8.ofNat bv.toNat),
          by simp [hcurL], ?_, hm'⟩
        have hbEq : UInt8.ofNat bv.toNat = target[i]'(by omega) := bv64_shr_byte_eq v i hilt
        rw [List.take_succ_eq_append_getElem (by simp [hcurL]; omega),
          List.take_succ_eq_append_getElem (by omega : i < target.length),
          List.take_set_of_le (Nat.le_refl i), hpref, List.getElem_set_self, hbEq]
      · have hieq : i = 8 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 8).ult 8#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [← hcurL, List.take_length, show cur.length = target.length by omega,
          List.take_length] at hpref
        rw [hpref] at hml
        exact hQ ml hml)

#assert_std3 ecdsa_store_u64_le_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
