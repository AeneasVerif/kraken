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
# FrameCalc V2.9 WP Proof for `asym_is_valid_der_integer`

Proves `asym_is_valid_der_integer_wp` against `asymIsValidDerIntegerSpec ro` (`derIntegerValid24`).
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

/-- Canonical FrameCalc V2.9 WP proof for `asym_is_valid_der_integer`. -/
public theorem asym_is_valid_der_integer_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymIsValidDerIntegerSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_is_valid_der_integer_body a m Q X := by
  rintro ⟨inPtr, reqNonneg, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_is_valid_der_integer_body
  dsimp only [asymIsValidDerIntegerSpec] at hspec
  by_cases hp0 : inPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  rw [ite_eq_right hp0] at hspec
  obtain ⟨cbs, R, hmCbs, hBody⟩ := hspec
  have hLdData : loadVal (roLoadMem ro.mem m) i64 inPtr = some cbs.data := load_cbs_data_ro hmCbs
  have hLdLen : loadVal (roLoadMem ro.mem m) i64 (inPtr + 8#64) = some cbs.len :=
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
  rcases bs with _ | ⟨b0, rest⟩
  · simp at hPos
  have hLdByte : ∀ (i : Nat) (hi : i < (b0 :: rest).length),
      loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.ofNat 64 i) =
        some ((b0 :: rest)[i]'hi).toBitVec :=
    fun i hi => load_byte_of_bytesReadable hbsM hi hbsFit
  refine ⟨cbs.data, hLdData, ?_⟩
  have hb0 := hLdByte 0 (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb0
  refine ⟨b0.toBitVec, by
    dsimp only [Arg.val, lift2, i64]
    rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
    exact hb0, ?_⟩
  refine wpRoInd_join_group (fun () mj => mj = m ∧ ¬ (reqNonneg ≠ 0#32 ∧ (b0 &&& 0x80) ≠ 0)) ?_ ?_
  · rintro _ ⟨⟩ mj ⟨hmj, hNnOk⟩; subst mj
    refine wpRoInd_join_group (fun () mj => mj = m ∧
        derIntegerValid24 (b0 :: rest) (decide (reqNonneg ≠ 0#32)) = true)
      (fun _ ⟨⟩ mj ⟨hmj2, hValid⟩ => by subst mj; rw [hValid] at hQ; exact hQ) fun J2 hJ2 => ?_
    refine ⟨cbs.len, hLdLen, ?_⟩
    cases rest with
    | nil =>
      have hLen1 : cbs.len.toNat = 1 := by simpa using hbsLen.symm
      have hUge : (2#64 : BitVec 64).ule cbs.len = false := by
        simp only [BitVec.ule, show (2#64 : BitVec 64).toNat = 2 from rfl, hLen1,
          decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hUge.symm.trans ht) (by decide), fun _ => hJ2 () m ⟨rfl, ?_⟩⟩
      simp only [derIntegerValid24, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, bne_eq_false_iff_eq]
      by_cases hr : reqNonneg = 0#32
      · exact Or.inl (by simp [hr])
      · exact Or.inr (Classical.not_not.mp fun hne => hNnOk ⟨hr, hne⟩)
    | cons b1 tail =>
      have hLenGe2 : 2 ≤ cbs.len.toNat := by simp only [List.length_cons] at hbsLen; omega
      have hUge : (2#64 : BitVec 64).ule cbs.len = true := by
        simp only [BitVec.ule, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_true_eq]
        exact hLenGe2
      refine ⟨fun _ => ?_, fun hf => absurd (hUge.symm.trans hf) (by decide)⟩
      refine ⟨cbs.data, hLdData, b1.toBitVec, by
        dsimp only [Arg.val, lift2, i64]
        rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
        exact hLdByte 1 (by simp), ?_⟩
      refine wpRoInd_join_group (fun () mj => mj = m ∧ ¬ (b0 = 0x00 ∧ (b1 &&& 0x80) = 0)) ?_ ?_
      · rintro _ ⟨⟩ mj ⟨hmj3, hNo00⟩; subst mj
        dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i8, i32]
        by_cases hff : b0 = 0xff
        · subst hff
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          by_cases hb1 : (b1 &&& 0x80) = 0
          · have hz : (BitVec.setWidth 32 b1.toBitVec &&& 128#32) = 0#32 :=
              (bv8_zext32_and_zero_iff b1 0x80).mpr hb1
            have hNe : ((BitVec.setWidth 32 b1.toBitVec &&& 128#32) != 0#32) = false := by
              rw [hz]; rfl
            refine ⟨fun ht => absurd (hNe.symm.trans ht) (by decide), fun _ => hJ2 () m ⟨rfl, ?_⟩⟩
            have hr0 : reqNonneg = 0#32 := Classical.not_not.mp fun hr => hNnOk ⟨hr, by decide⟩
            simp [derIntegerValid24, hr0, hb1]
          · have hnz : (BitVec.setWidth 32 b1.toBitVec &&& 128#32) ≠ 0#32 := fun h =>
              hb1 ((bv8_zext32_and_zero_iff b1 0x80).mp h)
            have hNe : ((BitVec.setWidth 32 b1.toBitVec &&& 128#32) != 0#32) = true :=
              bne_iff_ne.mpr hnz
            refine ⟨fun _ => ?_, fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
            have hF : derIntegerValid24 (0xff :: b1 :: tail) (decide (reqNonneg ≠ 0#32)) = false :=
              by simp [derIntegerValid24, hb1]
            rw [hF] at hQ; exact hQ
        · have hNeFf : (BitVec.setWidth 32 b0.toBitVec == 255#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hff ((bv8_zext32_eq_iff b0 0xff).mp heq)
          refine ⟨fun ht => absurd (hNeFf.symm.trans ht) (by decide), fun _ => hJ2 () m ⟨rfl, ?_⟩⟩
          have hNnF : (decide (reqNonneg ≠ 0#32) && (b0 &&& 0x80) != 0) = false := by
            by_cases hr : reqNonneg = 0#32
            · simp [hr]
            · simp only [hr, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
                bne_eq_false_iff_eq]
              exact Classical.not_not.mp fun hne => hNnOk ⟨hr, hne⟩
          have h00F : (b0 == 0x00 && (b1 &&& 0x80) == 0) = false := by
            by_cases hz : b0 = 0x00
            · subst hz; simp only [beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]
              exact fun hb1 => hNo00 ⟨rfl, hb1⟩
            · simp [hz]
          dsimp only [derIntegerValid24]; rw [hNnF, h00F]; simp [hff]
      · intro J3 hJ3
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i8, i32]
        by_cases hz0 : b0 = 0x00
        · subst hz0
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          by_cases hb1 : (b1 &&& 0x80) = 0
          · have hEq0 : ((BitVec.setWidth 32 b1.toBitVec &&& 128#32) == 0#32) = true :=
              beq_iff_eq.mpr ((bv8_zext32_and_zero_iff b1 0x80).mpr hb1)
            refine ⟨fun _ => ?_, fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
            have hF : derIntegerValid24 (0x00 :: b1 :: tail) (decide (reqNonneg ≠ 0#32)) = false :=
              by simp [derIntegerValid24, hb1]
            rw [hF] at hQ; exact hQ
          · have hNe0 : ((BitVec.setWidth 32 b1.toBitVec &&& 128#32) == 0#32) = false := by
              rw [beq_eq_false_iff_ne]; intro heq
              exact hb1 ((bv8_zext32_and_zero_iff b1 0x80).mp heq)
            exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
              fun _ => hJ3 () m ⟨rfl, fun h => hb1 h.2⟩⟩
        · have hNe0 : (BitVec.setWidth 32 b0.toBitVec == 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hz0 ((bv8_zext32_eq_iff b0 0x00).mp heq)
          exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
            fun _ => hJ3 () m ⟨rfl, fun h => hz0 h.1⟩⟩
  · intro J1 hJ1
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32]
    by_cases hr : reqNonneg = 0#32
    · subst hr
      exact ⟨fun ht => absurd ht (by decide), fun _ => hJ1 () m ⟨rfl, fun h => h.1 rfl⟩⟩
    · have hNeR : (reqNonneg != 0#32) = true := bne_iff_ne.mpr hr
      refine ⟨fun _ => ?_, fun hf => absurd (hNeR.symm.trans hf) (by decide)⟩
      by_cases hSign : (b0 &&& 0x80) = 0
      · have hz0 : (BitVec.setWidth 32 b0.toBitVec &&& 128#32) = 0#32 :=
          (bv8_zext32_and_zero_iff b0 0x80).mpr hSign
        have hNe0 : ((BitVec.setWidth 32 b0.toBitVec &&& 128#32) != 0#32) = false := by
          rw [hz0]; rfl
        exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
          fun _ => hJ1 () m ⟨rfl, fun h => h.2 hSign⟩⟩
      · have hNe0 : ((BitVec.setWidth 32 b0.toBitVec &&& 128#32) != 0#32) = true := by
          rw [bne_iff_ne]; intro heq; exact hSign ((bv8_zext32_and_zero_iff b0 0x80).mp heq)
        refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        have hF : derIntegerValid24 (b0 :: rest) (decide (reqNonneg ≠ 0#32)) = false := by
          cases rest <;> simp [derIntegerValid24, hr, hSign]
        rw [hF] at hQ; exact hQ

#assert_std3 asym_is_valid_der_integer_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
