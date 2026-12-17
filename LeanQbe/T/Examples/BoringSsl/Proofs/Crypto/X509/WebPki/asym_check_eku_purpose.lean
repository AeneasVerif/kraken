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
# FrameCalc V2.9 WP Proof for `asym_check_eku_purpose`

Proves `asym_check_eku_purpose_wp` against `asymCheckEkuPurposeSpec` (RFC 5280 §4.2.1.12 / CABF
`serverAuth` / `clientAuth` / `anyEKU` / strict-mode prohibited EKU enforcement).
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

private theorem bv32_and_or_nz (x a b : BitVec 32) :
    ((x &&& (a ||| b)) != 0#32) = (((x &&& a) != 0#32) || ((x &&& b) != 0#32)) := by
  have h : x &&& (a ||| b) = (x &&& a) ||| (x &&& b) := BitVec.and_or_distrib_left ..
  rw [h]
  cases ha : ((x &&& a) == 0#32) <;> cases hb : ((x &&& b) == 0#32)
  · simp only [bne, ha, hb, Bool.not_false, Bool.true_or, Bool.not_eq_true']
    rw [beq_eq_false_iff_ne]; intro hz
    have h1 := congrArg (· &&& (x &&& a)) hz
    have h2 : ((x &&& a) ||| (x &&& b)) &&& (x &&& a) = x &&& a := by
      ext i
      simp only [BitVec.getElem_and, BitVec.getElem_or]
      cases x[i] <;> cases a[i] <;> cases b[i] <;> rfl
    rw [h2, BitVec.zero_and] at h1
    exact absurd (beq_iff_eq.mpr h1) (by rw [ha]; decide)
  · have hbe := beq_iff_eq.mp hb; rw [hbe, BitVec.or_zero]; simp [bne, ha]
  · have hae := beq_iff_eq.mp ha; rw [hae, BitVec.zero_or]; simp [bne, hb]
  · have hae := beq_iff_eq.mp ha; have hbe := beq_iff_eq.mp hb; rw [hae, hbe]; decide

/-- Canonical FrameCalc V2.9 WP proof for `asym_check_eku_purpose`. -/
public theorem asym_check_eku_purpose_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymCheckEkuPurposeSpec a m Q X →
      Func.wpRoInd ro Γ Ψ asym_check_eku_purpose_body a m Q X := by
  rintro ⟨seenEku, ekuMask, isLeaf, flags, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_check_eku_purpose_body
  dsimp only [asymCheckEkuPurposeSpec, verifyFlagsOfMask, ekuMaskToFlags] at hspec
  let reqBit : BitVec 32 := if (flags &&& 8#32) != 0#32 then 2#32 else 1#32
  have hreqMatch : (if ((flags &&& 8#32) != 0#32) = true
      then (ekuMask &&& 2#32) != 0#32 else (ekuMask &&& 1#32) != 0#32) =
      ((ekuMask &&& reqBit) != 0#32) := by
    by_cases hc : ((flags &&& 8#32) != 0#32) = true <;> simp [reqBit, hc]
  refine wpRoInd_join_group
    (fun r mj => mj = m ∧ r.1 = reqBit)
    (fun _ ⟨req, ⟨⟩⟩ mj ⟨hmj, hreq⟩ => by
      subst mj; subst hreq; simp only [Blocks.get]
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32]
      have hdecNe : ∀ v : BitVec 32, decide (v ≠ 0) = (v != 0#32) := fun v => by
        cases h : (v == 0#32)
        · simp [bne, h, beq_eq_false_iff_ne.mp h]
        · simp [bne, beq_iff_eq.mp h]
      by_cases hseen : seenEku = 0#8
      · subst hseen
        simp only [↓reduceIte, checkEkuPurpose] at hspec
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        rintro ⟨J1, ⟨⟩⟩ hJ1
        rw [hdecNe isLeaf]
        cases hleaf : (isLeaf != 0#32)
        · exact ⟨fun ht => absurd ht (by decide),
            fun _ => hJ1.1 (1#32, ()) m
              (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hleaf] using hspec)⟩
        · refine ⟨fun _ => ?_, fun hf' => absurd hf' (by decide)⟩
          rw [show (4 : BitVec 32) = 4#32 from rfl, hdecNe (flags &&& 4#32)]
          cases hstr : ((flags &&& 4#32) != 0#32)
          · exact ⟨fun h => absurd h (by decide),
              fun _ => hJ1.1 (1#32, ()) m
                (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hleaf, hstr] using hspec)⟩
          · exact ⟨fun _ => hJ1.1 (0#32, ()) m
                (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hleaf, hstr] using hspec),
              fun h => absurd h (by decide)⟩
      · have hseenNe : (BitVec.setWidth 32 seenEku == 0#32) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          exact hseen ((bv8_zext32_eq_iff (UInt8.ofBitVec seenEku) 0).mp h |>
            congrArg UInt8.toBitVec)
        simp only [hseen, ↓reduceIte, checkEkuPurpose, hreqMatch] at hspec
        refine ⟨fun ht => absurd (hseenNe.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [hdecNe isLeaf]
        cases hleaf : (isLeaf != 0#32)
        · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hspec
          refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          rintro ⟨J2, ⟨⟩⟩ hJ2
          rw [show (4 : BitVec 32) = 4#32 from rfl,
            hdecNe (ekuMask &&& (reqBit ||| 4#32)), bv32_and_or_nz ekuMask reqBit 4#32]
          cases hok : ((ekuMask &&& reqBit) != 0#32 || (ekuMask &&& 4#32) != 0#32)
          · exact ⟨fun ht => absurd ht (by decide),
              fun _ => hJ2.1 (0#32, ()) m
                (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hok] using hspec)⟩
          · exact ⟨fun _ => hJ2.1 (1#32, ()) m
                (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hok] using hspec),
              fun hf => absurd hf (by decide)⟩
        · simp only [hleaf, ↓reduceIte] at hspec
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          rintro ⟨J2, ⟨⟩⟩ hJ2
          have hJ2Go : (((flags &&& 4#32) != 0#32) &&
              (((ekuMask &&& 8#32) != 0#32) || ((ekuMask &&& 16#32) != 0#32) ||
               ((ekuMask &&& 32#32) != 0#32))) = false → J2 () m := by
            intro hnoProh
            simp only [hnoProh, Bool.false_eq_true, ↓reduceIte] at hspec
            apply hJ2.1 () m
            dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i32]
            rintro ⟨J3, ⟨⟩⟩ hJ3
            rw [hdecNe (ekuMask &&& reqBit)]
            cases hok : ((ekuMask &&& reqBit) != 0#32)
            · exact ⟨fun h => absurd h (by decide),
                fun _ => hJ3.1 (0#32, ()) m
                  (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hok] using hspec)⟩
            · exact ⟨fun _ => hJ3.1 (1#32, ()) m
                  (by dsimp only [wpRoInd, vals, Arg.val]; simpa [hok] using hspec),
                fun h => absurd h (by decide)⟩
          rw [show (4 : BitVec 32) = 4#32 from rfl, hdecNe (flags &&& 4#32)]
          cases hstr : ((flags &&& 4#32) != 0#32)
          · exact ⟨fun h => absurd h (by decide), fun _ => hJ2Go (by simp [hstr])⟩
          · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            rw [show (8 : BitVec 32) = 8#32 from rfl, show (16 : BitVec 32) = 16#32 from rfl,
              show (32 : BitVec 32) = 32#32 from rfl,
              hdecNe (ekuMask &&& ((8#32 ||| 16#32) ||| 32#32)), bv32_and_or_nz, bv32_and_or_nz]
            cases hp : (((ekuMask &&& 8#32) != 0#32) || ((ekuMask &&& 16#32) != 0#32) ||
                ((ekuMask &&& 32#32) != 0#32))
            · exact ⟨fun h => absurd h (by decide), fun _ => hJ2Go (by simp [hstr, hp])⟩
            · simp only [hstr, hp, Bool.and_self, ↓reduceIte] at hspec
              exact ⟨fun _ => hspec, fun h => absurd h (by decide)⟩)
    fun J hJ => ?_
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  cases hc : ((flags &&& 8#32) != 0#32)
  · exact ⟨fun ht => absurd (hc.symm.trans ht) (by decide),
      fun _ => hJ (1#32, ()) m ⟨rfl, by simp [reqBit, hc]⟩⟩
  · exact ⟨fun _ => hJ (2#32, ()) m ⟨rfl, by simp [reqBit, hc]⟩,
      fun hf => absurd (hc.symm.trans hf) (by decide)⟩

#assert_std3 asym_check_eku_purpose_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
