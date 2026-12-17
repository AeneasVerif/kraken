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
# FrameCalc WP Proof for `ecdsa_u8_to_u64x4`

Proves `ecdsa_u8_to_u64x4_wp` against `ecdsaU8ToU64x4Spec ro` via `ecdsa_load_u64_le`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem int_toBytes8_of_le8 {bs : List UInt8} (hl : bs.length = 8) :
    Int.toBytes 8 (BitVec.ofNat 64 (littleEndian bs)).toInt = bs := by
  have hlt : littleEndian bs < 2 ^ 64 := by
    have := littleEndian_lt bs; rwa [hl] at this
  have hle : littleEndian (Int.toBytes 8 (BitVec.ofNat 64 (littleEndian bs)).toInt) =
      littleEndian bs := by
    have h := ecdsa_littleEndian_bytes64 [BitVec.ofNat 64 (littleEndian bs)]
    simp only [bytes64, List.flatMap_cons, List.flatMap_nil, List.append_nil, limbsVal,
      Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
    exact h
  have h1 := (decodeBytesAux_eq_iff (littleEndian bs) bs).mpr
    (by rw [hl, Nat.mod_eq_of_lt hlt])
  have h2 := (decodeBytesAux_eq_iff (littleEndian bs)
    (Int.toBytes 8 (BitVec.ofNat 64 (littleEndian bs)).toInt)).mpr
    (by rw [Int.toBytes_length, hle, Nat.mod_eq_of_lt hlt])
  rw [hl] at h1; rw [Int.toBytes_length] at h2
  exact h2.symm.trans h1

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_u8_to_u64x4`. -/
public theorem ecdsa_u8_to_u64x4_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLoad : Γ.Has "ecdsa_load_u64_le" (ecdsaLoadU64LeSpec ro)) :
    ∀ a m Q X, ecdsaU8ToU64x4Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_u8_to_u64x4_body a m Q X := by
  rintro ⟨out4, in32, ⟨⟩⟩ m Q X ⟨bs, R, hlen, hm0, hfr, hQ⟩
  let w0 := BitVec.ofNat 64 (littleEndian ((bs.drop 0).take 8))
  let w1 := BitVec.ofNat 64 (littleEndian ((bs.drop 8).take 8))
  let w2 := BitVec.ofNat 64 (littleEndian ((bs.drop 16).take 8))
  let w3 := BitVec.ofNat 64 (littleEndian ((bs.drop 24).take 8))
  let target : List (BitVec 64) := [w0, w1, w2, w3]
  have htarget_bytes : bytes64 target = bs := by
    have hsp : bs = (bs.drop 0).take 8 ++ (bs.drop 8).take 8 ++
        (bs.drop 16).take 8 ++ (bs.drop 24).take 8 := by
      have h1 := List.take_append_drop 8 bs
      have h2 := List.take_append_drop 8 (bs.drop 8)
      have h3 := List.take_append_drop 8 (bs.drop 16)
      have h4 : (bs.drop 24).take 8 = bs.drop 24 := List.take_of_length_le (by simp [hlen])
      rw [List.drop_drop] at h2 h3
      rw [List.drop_zero, h4, List.append_assoc, List.append_assoc, h3, ← List.append_assoc,
        List.append_assoc (bs.take 8), h2, h1]
    simp only [target, bytes64, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [int_toBytes8_of_le8 (by simp [hlen]), int_toBytes8_of_le8 (by simp [hlen]),
      int_toBytes8_of_le8 (by simp [hlen]), int_toBytes8_of_le8 (by simp [hlen])]
    simpa [List.append_assoc] using hsp.symm
  have htarget_val : limbsVal target = littleEndian bs := by
    rw [← ecdsa_littleEndian_bytes64, htarget_bytes]
  obtain ⟨v0, v1, v2, v3, hm4'⟩ := region32_to_array64 hm0
  unfold Func.wpRoInd ecdsa_u8_to_u64x4_body
  refine wpRoInd_loop_mem (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
    (μ := fun i => 4 - i)
    (Inv := fun i ml => i ≤ 4 ∧ ∃ cur : List (BitVec 64), cur.length = 4 ∧
      cur.take i = target.take i ∧ (array64 out4 cur ⋆ R) ml ∧
      EcdsaFrameReadable ro ml R in32 bs)
    (hentry := fun J hJ => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hJ 0 m ⟨Nat.zero_le 4, [v0, v1, v2, v3], rfl, rfl, hm4', hfr⟩)
    (hbody := fun J i ml ⟨hi, cur, hcurL, hpref, hml, hfrl⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i64]
      by_cases hilt : i < 4
      · have hUlt : (BitVec.ofNat 64 i).ult 4#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]; exact hilt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64]
        have hbAll : BytesReadable ro ml in32 bs := ecdsaFrameReadable_to_bytesReadable hml hfrl
        have hmul8 : BitVec.ofNat 64 i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
        rw [hmul8]
        have hbSlice : BytesReadable ro ml (in32 + BitVec.ofNat 64 (8 * i))
            ((bs.drop (8 * i)).take 8) :=
          bytesReadable_slice hbAll (off := 8 * i) (len := 8) (by omega) (by omega)
        let wi := BitVec.ofNat 64 (littleEndian ((bs.drop (8 * i)).take 8))
        refine ⟨fun r m' => r.1 = wi ∧ m' = ml, X,
          hLoad _ _ _ _ ⟨(bs.drop (8 * i)).take 8, by simp [hlen]; omega, hbSlice, rfl, rfl⟩,
          fun ⟨rv, ⟨⟩⟩ m1 ⟨hrv, hm1⟩ => ?_, fun _ _ _ _ hx => hx⟩
        subst hrv; subst hm1
        -- Store `wi` into `cur[i]` via `array64_store_idx`
        have hstepStore := array64_store_idx (i := i) (by omega : i < cur.length) wi hml
        refine ⟨hstepStore.1, ?_⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64]
        have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        rw [hadd1]
        have hwiEq : wi = target[i]'(by simp [target]; omega) := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
        have hfr' := ecdsaFrameReadable_storeMem (v := wi) hstepStore.1 hfrl
        refine ih (i + 1) _ (by omega) ⟨by omega, cur.set i wi, by simp [hcurL], ?_,
          hstepStore.2, hfr'⟩
        rw [List.take_succ_eq_append_getElem (by simp [hcurL]; omega),
          List.take_succ_eq_append_getElem (by simp [target]; omega),
          List.take_set_of_le (Nat.le_refl i), hpref, List.getElem_set_self, hwiEq]
      · have hieq : i = 4 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 4).ult 4#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [show (4 : Nat) = cur.length from hcurL.symm, List.take_length,
          show cur.length = target.length by simp [hcurL, target], List.take_length] at hpref
        rw [hpref] at hml
        exact hQ target ml rfl htarget_bytes htarget_val hml)

#assert_std3 ecdsa_u8_to_u64x4_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
