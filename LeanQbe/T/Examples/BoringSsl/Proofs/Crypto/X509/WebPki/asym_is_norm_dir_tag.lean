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
# FrameCalc V2.9 WP Proof for `asym_is_norm_dir_tag`

Proves `asym_is_norm_dir_tag_wp` against `asymIsNormDirTagSpec` (RFC 5280 §7.1 normalizable
DirectoryString tags `0x13` / `0x0c` / `0x16`).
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

/-- Canonical FrameCalc V2.9 WP proof for `asym_is_norm_dir_tag`. -/
public theorem asym_is_norm_dir_tag_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymIsNormDirTagSpec a m Q X →
      Func.wpRoInd ro Γ Ψ asym_is_norm_dir_tag_body a m Q X := by
  rintro ⟨tagBv, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_is_norm_dir_tag_body
  dsimp only [asymIsNormDirTagSpec] at hspec
  let tag : UInt8 := UInt8.ofBitVec tagBv
  refine wpRoInd_join_group
    (fun r mj => mj = m ∧ r.1 = if isNormalizableDirTag tag then 1#32 else 0#32)
    (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hspec)
    fun J hJ => ?_
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i32]
  by_cases h13 : tag = 0x13
  · have hbv : tagBv = 0x13#8 := congrArg UInt8.toBitVec h13
    subst hbv
    exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [tag, isNormalizableDirTag]⟩,
      fun hf => absurd hf (by decide)⟩
  · have hne13 : (BitVec.setWidth 32 tagBv == 19#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact h13 ((bv8_zext32_eq_iff tag 0x13).mp h)
    refine ⟨fun ht => absurd (hne13.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases h0c : tag = 0x0c
    · have hbv : tagBv = 0x0c#8 := congrArg UInt8.toBitVec h0c
      subst hbv
      exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [tag, isNormalizableDirTag]⟩,
        fun hf => absurd hf (by decide)⟩
    · have hne0c : (BitVec.setWidth 32 tagBv == 12#32) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0c ((bv8_zext32_eq_iff tag 0x0c).mp h)
      refine ⟨fun ht => absurd (hne0c.symm.trans ht) (by decide), fun _ => ?_⟩
      by_cases h16 : tag = 0x16
      · have hbv : tagBv = 0x16#8 := congrArg UInt8.toBitVec h16
        subst hbv
        exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [tag, isNormalizableDirTag]⟩,
          fun hf => absurd hf (by decide)⟩
      · have hne16 : (BitVec.setWidth 32 tagBv == 22#32) = false := by
          rw [beq_eq_false_iff_ne]; intro h; exact h16 ((bv8_zext32_eq_iff tag 0x16).mp h)
        have hF : isNormalizableDirTag tag = false := by
          simp [isNormalizableDirTag, h13, h0c, h16]
        exact ⟨fun ht => absurd (hne16.symm.trans ht) (by decide),
          fun _ => hJ (0#32, ()) m ⟨rfl, by simp [hF]⟩⟩

#assert_std3 asym_is_norm_dir_tag_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
