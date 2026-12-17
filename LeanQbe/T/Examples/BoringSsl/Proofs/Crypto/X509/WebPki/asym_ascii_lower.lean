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
# FrameCalc V2.9 WP Proof for `asym_ascii_lower`

Proves `asym_ascii_lower_wp` against `asymAsciiLowerSpec` (ASCII `A-Z` → `a-z` case fold).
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

/-- Canonical FrameCalc V2.9 WP proof for `asym_ascii_lower`. -/
public theorem asym_ascii_lower_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymAsciiLowerSpec a m Q X →
      Func.wpRoInd ro Γ Ψ asym_ascii_lower_body a m Q X := by
  rintro ⟨cBv, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_ascii_lower_body
  dsimp only [asymAsciiLowerSpec] at hspec
  let c : UInt8 := UInt8.ofBitVec cBv
  have hcBv : c.toBitVec = cBv := rfl
  refine wpRoInd_join_group
    (fun r mj => mj = m ∧ BitVec.setWidth 8 r.1 = (asciiLower c).toBitVec)
    (fun _ ⟨v, ⟨⟩⟩ mj ⟨hmj, hv⟩ => by
      subst mj; simp only [Blocks.get]
      dsimp only [wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i8, i32]
      rw [hv]; exact hspec)
    fun J hJ => ?_
  refine wpRoInd_join_group
    (fun _ mj => mj = m ∧ ¬ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5a))
    (fun _ _ mj ⟨hmj, hnot⟩ => by
      subst mj; simp only [Blocks.get]
      dsimp only [wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i8, i32]
      refine hJ (BitVec.setWidth 32 cBv, ()) m ⟨rfl, ?_⟩
      have hlow : asciiLower c = c := by
        unfold asciiLower
        have hf : (decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x5a)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [hf]
      rw [hlow, hcBv]; apply BitVec.eq_of_toNat_eq; simp)
    fun J1 hJ1 => ?_
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i32]
  have hge : (65 : BitVec 32).ule (BitVec.setWidth 32 cBv) = decide (0x41 ≤ c.toNat) := by
    simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      show (65 : BitVec 32).toNat = 0x41 from rfl, ← hcBv, UInt8.toNat_toBitVec]
  have hle : (BitVec.setWidth 32 cBv).ule (90 : BitVec 32) = decide (c.toNat ≤ 0x5a) := by
    simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      show (90 : BitVec 32).toNat = 0x5a from rfl, ← hcBv, UInt8.toNat_toBitVec]
  rw [hge]
  by_cases h1 : 0x41 ≤ c.toNat
  · have h1T : decide (0x41 ≤ c.toNat) = true := decide_eq_true h1
    refine ⟨fun _ => ?_, fun hf => absurd (h1T.symm.trans hf) (by decide)⟩
    rw [hle]
    by_cases h2 : c.toNat ≤ 0x5a
    · have h2T : decide (c.toNat ≤ 0x5a) = true := decide_eq_true h2
      refine ⟨fun _ => ?_, fun hf => absurd (h2T.symm.trans hf) (by decide)⟩
      refine hJ (_, ()) m ⟨rfl, ?_⟩
      have hlow : asciiLower c = c + 0x20 := by simp [asciiLower, h1, h2]
      rw [hlow]
      apply BitVec.eq_of_toNat_eq
      have hlt : c.toNat + 32 < 256 := by omega
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add,
        Base.bv_zext_toNat (m := 8) (n := 32) (by decide), ← hcBv, UInt8.toNat_toBitVec,
        show (32 : BitVec 32).toNat = 32 from rfl, UInt8.toNat_add,
        show (0x20 : UInt8).toNat = 32 from rfl]
      omega
    · have h2F : decide (c.toNat ≤ 0x5a) = false := decide_eq_false h2
      exact ⟨fun ht => absurd (h2F.symm.trans ht) (by decide),
        fun _ => hJ1 () m ⟨rfl, by omega⟩⟩
  · have h1F : decide (0x41 ≤ c.toNat) = false := decide_eq_false h1
    exact ⟨fun ht => absurd (h1F.symm.trans ht) (by decide),
      fun _ => hJ1 () m ⟨rfl, by omega⟩⟩

#assert_std3 asym_ascii_lower_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
