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
# FrameCalc V2.9 WP Proof for `wpki_oid_eq3`

Proves `wpki_oid_eq3_wp` against `asymOidEq3PtrSpec ro` (`const CBS *oid`, `BytesReadable`
RAM/`.rodata`, exact 3-byte OID equality for BC/KU/SAN/EKU dispatch).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for pointer-based `wpki_oid_eq3`. -/
public theorem wpki_oid_eq3_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymOidEq3PtrSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ wpki_oid_eq3_body a m Q X := by
  rintro ⟨oidPtr, b0Bv, b1Bv, b2Bv, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd wpki_oid_eq3_body
  dsimp only [asymOidEq3PtrSpec] at hspec
  let b0 : UInt8 := UInt8.ofBitVec b0Bv
  let b1 : UInt8 := UInt8.ofBitVec b1Bv
  let b2 : UInt8 := UInt8.ofBitVec b2Bv
  by_cases hp0 : oidPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec
    refine wpRoInd_join_group (fun r mj => mj = m ∧ r.1 = 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hspec) fun J hJ => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
    exact ⟨fun ht => absurd ht (by decide), fun _ => hJ (0#32, ()) m ⟨rfl, rfl⟩⟩
  · rw [ite_eq_right hp0] at hspec
    obtain ⟨cbs, R, hmCbs, hBody⟩ := hspec
    have hLdData : loadVal (roLoadMem ro.mem m) i64 oidPtr = some cbs.data :=
      load_cbs_data_ro hmCbs
    have hLdLen : loadVal (roLoadMem ro.mem m) i64 (oidPtr + 8#64) = some cbs.len :=
      load_cbs_len_ro hmCbs
    have hNe0 : (oidPtr != 0#64) = true := bne_iff_ne.mpr hp0
    by_cases hl3 : cbs.len = 3#64
    · rw [ite_eq_right (fun h => h hl3)] at hBody
      obtain ⟨oidBs, hbsL, hbsM, hQ⟩ := hBody
      refine wpRoInd_join_group (fun r mj => mj = m ∧ r.1 = if oidBs = [b0, b1, b2]
          then 1#32 else 0#32)
        (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hQ) fun J hJ => ?_
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      refine ⟨cbs.len, hLdLen, ?_⟩
      rw [hl3]
      rcases oidBs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> try (simp at hbsL; done)
      have hLd : ∀ (i : Nat) (hi : i < 3),
          loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.ofNat 64 i) =
            some (([x0, x1, x2] : List UInt8)[i]'hi).toBitVec :=
        fun i hi => load_byte_of_bytesReadable hbsM hi (by simp)
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      refine ⟨cbs.data, hLdData, ?_⟩
      rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
      have hx0 := hLd 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hx0
      refine ⟨x0.toBitVec, hx0, ?_⟩
      by_cases h0 : x0 = b0
      · subst h0
        refine ⟨fun _ => ?_, fun hf => absurd hf (by simp [b0])⟩
        refine ⟨cbs.data, hLdData, ?_⟩
        rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
        refine ⟨x1.toBitVec, hLd 1 (by decide), ?_⟩
        by_cases h1 : x1 = b1
        · subst h1
          refine ⟨fun _ => ?_, fun hf => absurd hf (by simp [b1])⟩
          refine ⟨cbs.data, hLdData, ?_⟩
          rw [Base.bv64_signExtend_two]; refine ⟨x2.toBitVec, hLd 2 (by decide), ?_⟩
          by_cases h2 : x2 = b2
          · subst h2
            exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp⟩, fun hf => absurd hf (by simp [b2])⟩
          · have hNe : (BitVec.setWidth 32 x2.toBitVec == BitVec.setWidth 32 b2Bv) = false := by
              rw [beq_eq_false_iff_ne]; intro heq
              exact h2 ((bv8_zext32_eq_iff x2 b2).mp heq)
            exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
              fun _ => hJ (0#32, ()) m ⟨rfl, by simp [h2]⟩⟩
        · have hNe : (BitVec.setWidth 32 x1.toBitVec == BitVec.setWidth 32 b1Bv) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact h1 ((bv8_zext32_eq_iff x1 b1).mp heq)
          exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
            fun _ => hJ (0#32, ()) m ⟨rfl, by simp [h1]⟩⟩
      · have hNe : (BitVec.setWidth 32 x0.toBitVec == BitVec.setWidth 32 b0Bv) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; exact h0 ((bv8_zext32_eq_iff x0 b0).mp heq)
        exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
          fun _ => hJ (0#32, ()) m ⟨rfl, by simp [h0]⟩⟩
    · rw [ite_eq_left hl3] at hBody
      refine wpRoInd_join_group (fun r mj => mj = m ∧ r.1 = 0#32)
        (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hBody) fun J hJ => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      refine ⟨cbs.len, hLdLen, ?_⟩
      have hNe : (cbs.len == 3#64) = false := beq_eq_false_iff_ne.mpr hl3
      exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide),
        fun _ => hJ (0#32, ()) m ⟨rfl, rfl⟩⟩

#assert_std3 wpki_oid_eq3_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
