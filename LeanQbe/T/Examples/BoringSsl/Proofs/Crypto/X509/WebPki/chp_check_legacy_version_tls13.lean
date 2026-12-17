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
# FrameCalc V2.9 WP Proof for `chp_check_legacy_version_tls13`

Proves `chp_check_legacy_version_tls13_wp` against `chpCheckLegacyVersionTls13Spec`
(RFC 8446 §4.1.2 `legacy_version == 0x0303`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `chp_check_legacy_version_tls13`. -/
public theorem chp_check_legacy_version_tls13_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, chpCheckLegacyVersionTls13Spec a m Q X →
      Func.wpRoInd ro Γ Ψ chp_check_legacy_version_tls13_body a m Q X := by
  rintro ⟨legVer, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd chp_check_legacy_version_tls13_body
  dsimp only [chpCheckLegacyVersionTls13Spec, checkClientHelloLegacyVersion,
    ssl3VersionTls12, sslAdProtocolVersion] at hspec
  refine wpRoInd_join_group
    (fun r mj => mj = m ∧
      r.1 = if UInt16.ofBitVec legVer == (0x0303 : UInt16) then 1#32 else -70#32)
    (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by
      subst mj; subst hrc
      by_cases h : (UInt16.ofBitVec legVer == (0x0303 : UInt16)) = true
      · simp only [h, ↓reduceIte] at hspec ⊢; exact hspec
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hspec ⊢; exact hspec)
    fun J hJ => ?_
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i16, i32]
  by_cases heq : legVer = 0x0303#16
  · subst heq
    exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by decide⟩, fun hf => absurd hf (by decide)⟩
  · have hne : (BitVec.setWidth 32 legVer == 771#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      apply heq; apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat h
      rw [Base.bv_zext_toNat (m := 16) (n := 32) (by decide)] at h1
      exact h1
    have hneqU : (UInt16.ofBitVec legVer == (0x0303 : UInt16)) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply heq
      have := congrArg UInt16.toBitVec h; exact this
    exact ⟨fun ht => absurd (hne.symm.trans ht) (by decide),
      fun _ => hJ (-70#32, ()) m ⟨rfl, by simp only [hneqU, Bool.false_eq_true, ↓reduceIte]⟩⟩

#assert_std3 chp_check_legacy_version_tls13_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
