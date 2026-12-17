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
# FrameCalc V2.9 WP Proof for `asym_is_valid_bitstring`

Proves `asym_is_valid_bitstring_wp` against `asymIsValidBitstringSpec ro` (`derBitstringValid24`).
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

private theorem bv_bitstring_mask_eq (u : UInt8) (hu : u.toNat ≤ 7) :
    (((1 : BitVec 32) <<< ((BitVec.setWidth 32 u.toBitVec).toNat % 32)) - 1).setWidth 8 =
      (UInt8.ofNat (2 ^ u.toNat - 1)).toBitVec := by
  have hall : ∀ b : BitVec 8, b.toNat ≤ 7 →
      (((1 : BitVec 32) <<< ((BitVec.setWidth 32 b).toNat % 32)) - 1).setWidth 8 =
        BitVec.ofNat 8 (2 ^ b.toNat - 1) := by decide
  exact (hall u.toBitVec hu).trans rfl

/-- Canonical FrameCalc V2.9 WP proof for `asym_is_valid_bitstring`. -/
public theorem asym_is_valid_bitstring_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymIsValidBitstringSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_is_valid_bitstring_body a m Q X := by
  rintro ⟨bsPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_is_valid_bitstring_body
  dsimp only [asymIsValidBitstringSpec] at hspec
  by_cases hp0 : bsPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  rw [ite_eq_right hp0] at hspec
  obtain ⟨cbs, R, hmCbs, hBody⟩ := hspec
  have hLdData : loadVal (roLoadMem ro.mem m) i64 bsPtr = some cbs.data := load_cbs_data_ro hmCbs
  have hLdLen : loadVal (roLoadMem ro.mem m) i64 (bsPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro hmCbs
  refine ⟨cbs.len, hLdLen, ?_⟩
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0] at hBody; rw [hl0]; exact wpRoInd_jnz_eq0_zero hBody
  refine wpRoInd_jnz_eq0_ne hl0 ?_
  rw [ite_eq_right hl0] at hBody
  obtain ⟨bs, hbsLen, hbsM, hQ⟩ := hBody
  have hbsFit : bs.length < 2 ^ 64 := hbsLen ▸ cbs.len.isLt
  have hPos : 0 < bs.length := by
    have : cbs.len.toNat ≠ 0 := fun hz => hl0 (BitVec.eq_of_toNat_eq hz); omega
  rcases bs with _ | ⟨unused, rest⟩
  · simp at hPos
  have hLdByte : ∀ (i : Nat) (hi : i < (unused :: rest).length),
      loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.ofNat 64 i) =
        some ((unused :: rest)[i]'hi).toBitVec :=
    fun i hi => load_byte_of_bytesReadable hbsM hi hbsFit
  refine ⟨cbs.data, hLdData, ?_⟩
  have hb0 := hLdByte 0 (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb0
  refine ⟨unused.toBitVec, by
    dsimp only [Arg.val, lift2, i64]
    rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
    exact hb0, ?_⟩
  by_cases hu7 : unused.toNat > 7
  · have hGt : (7#32 : BitVec 32).ult (BitVec.setWidth 32 unused.toBitVec) = true := by
      simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
        show (7#32 : BitVec 32).toNat = 7 from rfl, decide_eq_true_eq]; exact hu7
    refine ⟨fun _ => ?_, fun hf => absurd (hGt.symm.trans hf) (by decide)⟩
    have hF : derBitstringValid24 (unused :: rest) = false := by
      cases rest with
      | nil =>
        have hnz : unused ≠ 0 := fun h => by subst h; simp at hu7
        simp [derBitstringValid24, hnz]
      | cons _ _ =>
        simp only [derBitstringValid24, show ¬ unused.toNat ≤ 7 by omega, decide_false,
          Bool.false_and]
    dsimp only [wpRoInd, vals, Arg.val]; simpa [hF] using hQ
  have hUle7 : unused.toNat ≤ 7 := by omega
  have hNotGt : (7#32 : BitVec 32).ult (BitVec.setWidth 32 unused.toBitVec) = false := by
    simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      show (7#32 : BitVec 32).toNat = 7 from rfl, decide_eq_false_iff_not]; exact hu7
  refine ⟨fun ht => absurd (hNotGt.symm.trans ht) (by decide), fun _ => ?_⟩
  refine ⟨cbs.len, hLdLen, ?_⟩
  cases rest with
  | nil =>
    have hLen1 : cbs.len = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hbsLen.symm)
    rw [hLen1]
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    refine wpRoInd_join_group (fun r mj => mj = m ∧ r.1 = if unused = 0 then 1#32 else 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by
        subst mj; subst hrc
        by_cases hz : unused = 0 <;> simp [derBitstringValid24, hz] at hQ ⊢ <;> exact hQ)
      fun J hJ => ?_
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32]
    by_cases hz : unused = 0
    · subst hz; exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp⟩, fun hf => absurd hf (by decide)⟩
    · have hNe : (BitVec.setWidth 32 unused.toBitVec == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hz ((bv8_zext32_eq_iff unused 0).mp heq)
      exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
        fun _ => hJ (0#32, ()) m ⟨rfl, by simp [hz]⟩⟩
  | cons r0 rs =>
    have hLenNe1 : cbs.len ≠ 1#64 := fun heq => by
      have h1 := congrArg BitVec.toNat heq
      have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
      simp only [List.length_cons] at hbsLen; omega
    have hEq1F : (cbs.len == 1#64) = false := beq_eq_false_iff_ne.mpr hLenNe1
    refine ⟨fun ht => absurd (hEq1F.symm.trans ht) (by decide), fun _ => ?_⟩
    refine ⟨cbs.data, hLdData, cbs.len, hLdLen, ?_⟩
    have hIdxEq : cbs.len - 1#64 = BitVec.ofNat 64 (r0 :: rs).length := by
      apply BitVec.eq_of_toNat_eq
      have hlt := cbs.len.isLt
      have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
      have hLenEq : cbs.len.toNat = rs.length + 2 := by
        simp only [List.length_cons] at hbsLen; omega
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1n]; omega), h1n,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)]
      simp only [List.length_cons]; omega
    have hLastIdx : (r0 :: rs).length < (unused :: r0 :: rs).length := by simp
    have hLastEq : (unused :: r0 :: rs)[(r0 :: rs).length]'hLastIdx =
        (r0 :: rs).getLast (List.cons_ne_nil r0 rs) := by
      simp only [List.length_cons, List.getElem_cons_succ, List.getLast_eq_getElem,
        Nat.add_sub_cancel]
    have hLdLast : loadVal (roLoadMem ro.mem m) i8 (cbs.data + (cbs.len - 1#64)) =
        some ((r0 :: rs).getLast (List.cons_ne_nil r0 rs)).toBitVec := by
      rw [hIdxEq, ← hLastEq]; exact hLdByte _ hLastIdx
    let lastByte := (r0 :: rs).getLast (List.cons_ne_nil r0 rs)
    refine ⟨lastByte.toBitVec, by dsimp only [Arg.val, lift2, i64]; exact hLdLast, ?_⟩
    have hGetLast : (r0 :: rs).getLast? = some lastByte := List.getLast?_eq_some_getLast _
    let mask : UInt8 := UInt8.ofNat (2 ^ unused.toNat - 1)
    refine wpRoInd_join_group (fun r mj => mj = m ∧
        r.1 = if (lastByte &&& mask) = 0 then 1#32 else 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by
        subst mj; subst hrc
        by_cases hZero : (lastByte &&& mask) = 0 <;>
          simp [derBitstringValid24, hUle7, hGetLast, mask, hZero] at hQ ⊢ <;> exact hQ)
      fun J hJ => ?_
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32]
    rw [bv_bitstring_mask_eq unused hUle7]
    by_cases hZero : (lastByte &&& mask) = 0
    · have hAnd0 : ((BitVec.setWidth 32 lastByte.toBitVec &&&
          BitVec.setWidth 32 mask.toBitVec) == 0#32) = true :=
        beq_iff_eq.mpr ((bv8_zext32_and_zero_iff lastByte mask).mpr hZero)
      exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [hZero]⟩,
        fun hf => absurd (hAnd0.symm.trans hf) (by decide)⟩
    · have hAndNz : ((BitVec.setWidth 32 lastByte.toBitVec &&&
          BitVec.setWidth 32 mask.toBitVec) == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        exact hZero ((bv8_zext32_and_zero_iff lastByte mask).mp heq)
      exact ⟨fun ht => absurd (hAndNz.symm.trans ht) (by decide),
        fun _ => hJ (0#32, ()) m ⟨rfl, by simp [hZero]⟩⟩

#assert_std3 asym_is_valid_bitstring_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
