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
# FrameCalc WP Proof for `asym_oid_eq3`

Proves `asym_oid_eq3_wp` against `asymOidEq3Spec ro` (`BytesReadable` RAM/`.rodata`).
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

/-- Canonical FrameCalc V2.9 WP proof for `asym_oid_eq3`. -/
public theorem asym_oid_eq3_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymOidEq3Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_oid_eq3_body a m Q X := by
  rintro ⟨oidData, oidLen, b0Bv, b1Bv, b2Bv, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_oid_eq3_body
  dsimp only [asymOidEq3Spec] at hspec
  let b0 : UInt8 := UInt8.ofBitVec b0Bv
  let b1 : UInt8 := UInt8.ofBitVec b1Bv
  let b2 : UInt8 := UInt8.ofBitVec b2Bv
  by_cases hl3 : oidLen = 3#64
  · rw [ite_eq_right (fun h => h hl3)] at hspec
    obtain ⟨oidBs, hbsL, hbsM, hQ⟩ := hspec
    subst hl3
    refine wpRoInd_join_group (fun r mj => mj = m ∧ r.1 = if oidBs = [b0, b1, b2]
        then 1#32 else 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hQ) fun J hJ => ?_
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32, i64]
    rcases oidBs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> try (simp at hbsL; done)
    have hLd : ∀ (i : Nat) (hi : i < 3),
        loadVal (roLoadMem ro.mem m) i8 (oidData + BitVec.ofNat 64 i) =
          some (([x0, x1, x2] : List UInt8)[i]'hi).toBitVec :=
      fun i hi => load_byte_of_bytesReadable hbsM hi (by simp)
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
    have hx0 := hLd 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hx0
    refine ⟨x0.toBitVec, hx0, ?_⟩
    by_cases h0 : x0 = b0
    · subst h0
      refine ⟨fun _ => ?_, fun hf => absurd hf (by simp [b0])⟩
      rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
      refine ⟨x1.toBitVec, hLd 1 (by decide), ?_⟩
      by_cases h1 : x1 = b1
      · subst h1
        refine ⟨fun _ => ?_, fun hf => absurd hf (by simp [b1])⟩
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
  · rw [ite_eq_left hl3] at hspec
    refine wpRoInd_join_group (fun r mj => mj = m ∧ r.1 = 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hspec) fun J hJ => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
    have hNe : (oidLen == 3#64) = false := beq_eq_false_iff_ne.mpr hl3
    exact ⟨fun ht => absurd (hNe.symm.trans ht) (by decide), fun _ => hJ (0#32, ()) m ⟨rfl, rfl⟩⟩

#assert_std3 asym_oid_eq3_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
