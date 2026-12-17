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
# FrameCalc V2.9 WP Proof for `asym_is_alnum`

Proves `asym_is_alnum_wp` against `asymIsAlnumSpec` (ASCII `[0-9A-Za-z]` predicate).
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

/-- Canonical FrameCalc V2.9 WP proof for `asym_is_alnum`. -/
public theorem asym_is_alnum_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymIsAlnumSpec a m Q X →
      Func.wpRoInd ro Γ Ψ asym_is_alnum_body a m Q X := by
  rintro ⟨cBv, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_is_alnum_body
  dsimp only [asymIsAlnumSpec] at hspec
  let c : UInt8 := UInt8.ofBitVec cBv
  have hcBv : c.toBitVec = cBv := rfl
  have huge : ∀ (k : Nat) (hk : k < 2 ^ 32),
      (BitVec.ofNat 32 k).ule (BitVec.setWidth 32 cBv) = decide (k ≤ c.toNat) := fun k hk => by
    simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, ← hcBv, UInt8.toNat_toBitVec]
  have hule : ∀ (k : Nat) (hk : k < 2 ^ 32),
      (BitVec.setWidth 32 cBv).ule (BitVec.ofNat 32 k) = decide (c.toNat ≤ k) := fun k hk => by
    simp only [BitVec.ule, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, ← hcBv, UInt8.toNat_toBitVec]
  refine wpRoInd_join_group
    (fun r mj => mj = m ∧ r.1 = if isAsciiAlnum c then 1#32 else 0#32)
    (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hspec)
    fun J hJ => ?_
  refine wpRoInd_join_group
    (fun _ mj => mj = m ∧ ¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39))
    (fun _ _ mj ⟨hmj, hnotDig⟩ => by
      subst mj; simp only [Blocks.get]
      refine wpRoInd_join_group
        (fun _ mj => mj = m ∧ ¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∧
          ¬ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5a))
        (fun _ _ mj ⟨hmj, hn1, hn2⟩ => by
          subst mj; simp only [Blocks.get]
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
            lift2, liftCmp, CmpOp.evalBits, i8, i32]
          rw [show (97 : BitVec 32) = BitVec.ofNat 32 0x61 from rfl, huge 0x61 (by decide)]
          by_cases h1 : 0x61 ≤ c.toNat
          · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true h1).symm.trans hf) (by decide)⟩
            rw [show (122 : BitVec 32) = BitVec.ofNat 32 0x7a from rfl, hule 0x7a (by decide)]
            by_cases h2 : c.toNat ≤ 0x7a
            · exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [isAsciiAlnum, h1, h2]⟩,
                fun hf => absurd ((decide_eq_true h2).symm.trans hf) (by decide)⟩
            · have hF : isAsciiAlnum c = false := by
                unfold isAsciiAlnum
                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                omega
              exact ⟨fun ht => absurd ((decide_eq_false h2).symm.trans ht) (by decide),
                fun _ => hJ (0#32, ()) m ⟨rfl, by simp [hF]⟩⟩
          · have hF : isAsciiAlnum c = false := by
              unfold isAsciiAlnum
              simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              omega
            exact ⟨fun ht => absurd ((decide_eq_false h1).symm.trans ht) (by decide),
              fun _ => hJ (0#32, ()) m ⟨rfl, by simp [hF]⟩⟩)
        fun J2 hJ2 => by
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
            lift2, liftCmp, CmpOp.evalBits, i8, i32]
          rw [show (65 : BitVec 32) = BitVec.ofNat 32 0x41 from rfl, huge 0x41 (by decide)]
          by_cases h1 : 0x41 ≤ c.toNat
          · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true h1).symm.trans hf) (by decide)⟩
            rw [show (90 : BitVec 32) = BitVec.ofNat 32 0x5a from rfl, hule 0x5a (by decide)]
            by_cases h2 : c.toNat ≤ 0x5a
            · exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [isAsciiAlnum, h1, h2]⟩,
                fun hf => absurd ((decide_eq_true h2).symm.trans hf) (by decide)⟩
            · exact ⟨fun ht => absurd ((decide_eq_false h2).symm.trans ht) (by decide),
                fun _ => hJ2 () m ⟨rfl, hnotDig, by omega⟩⟩
          · exact ⟨fun ht => absurd ((decide_eq_false h1).symm.trans ht) (by decide),
              fun _ => hJ2 () m ⟨rfl, hnotDig, by omega⟩⟩)
    fun J1 hJ1 => ?_
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i32]
  rw [show (48 : BitVec 32) = BitVec.ofNat 32 0x30 from rfl, huge 0x30 (by decide)]
  by_cases h1 : 0x30 ≤ c.toNat
  · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true h1).symm.trans hf) (by decide)⟩
    rw [show (57 : BitVec 32) = BitVec.ofNat 32 0x39 from rfl, hule 0x39 (by decide)]
    by_cases h2 : c.toNat ≤ 0x39
    · exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [isAsciiAlnum, h1, h2]⟩,
        fun hf => absurd ((decide_eq_true h2).symm.trans hf) (by decide)⟩
    · exact ⟨fun ht => absurd ((decide_eq_false h2).symm.trans ht) (by decide),
        fun _ => hJ1 () m ⟨rfl, by omega⟩⟩
  · exact ⟨fun ht => absurd ((decide_eq_false h1).symm.trans ht) (by decide),
      fun _ => hJ1 () m ⟨rfl, by omega⟩⟩

#assert_std3 asym_is_alnum_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
