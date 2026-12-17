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
# FrameCalc V2.9 WP Proof for `asym_ascii_eq_nocase`

Proves `asym_ascii_eq_nocase_wp` against `asymAsciiEqNocaseSpec ro` (RFC 6125 case-insensitive
ASCII string equality rejecting NUL and non-ASCII bytes, calling `asym_ascii_lower`).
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

/-- Canonical FrameCalc V2.9 WP proof for `asym_ascii_eq_nocase`. -/
public theorem asym_ascii_eq_nocase_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLower : Γ.Has "asym_ascii_lower" asymAsciiLowerSpec) :
    ∀ a m Q X, asymAsciiEqNocaseSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_ascii_eq_nocase_body a m Q X := by
  rintro ⟨aPtr, bPtr, n, ⟨⟩⟩ m Q X ⟨aBs, bBs, haLen, hbLen, haMem, hbMem, hQ⟩
  unfold Func.wpRoInd asym_ascii_eq_nocase_body
  have hnFit : n.toNat < 2 ^ 64 := n.isLt
  refine wpRoInd_loop_pure (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 i, ())) (μ := fun i => n.toNat - i)
    (Inv := fun i => i ≤ n.toNat ∧ asciiEqNoCase (aBs.drop i) (bBs.drop i) = asciiEqNoCase aBs bBs)
    (hentry := fun J hJ => by
      have h0Eq : BitVec.ofNat 64 0 = (0 : BitVec 64) := rfl
      have h0 := hJ 0 ⟨Nat.zero_le _, rfl⟩
      rwa [h0Eq] at h0)
    (hbody := fun J i ⟨hi, hInv⟩ ih => by
      simp only [Blocks.get]
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64]
      by_cases hlt : i < n.toNat
      · have hUlt : (BitVec.ofNat 64 i).ult n = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            decide_eq_true_eq]; exact hlt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        have hLdA := load_byte_of_bytesReadable haMem (i := i) (by omega) (by omega)
        have hLdB := load_byte_of_bytesReadable hbMem (i := i) (by omega) (by omega)
        let ai := aBs[i]'(by omega); let bi := bBs[i]'(by omega)
        have hDropA : aBs.drop i = ai :: aBs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        have hDropB : bBs.drop i = bi :: bBs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
        rw [hDropA, hDropB, asciiEqNoCase] at hInv
        refine ⟨ai.toBitVec, hLdA, ?_⟩
        by_cases ha0 : ai = 0
        · have heq0 : (BitVec.setWidth 32 ai.toBitVec == 0#32) = true := by rw [ha0]; rfl
          have hF : asciiEqNoCase aBs bBs = false := by rw [← hInv, ha0]; simp
          exact ⟨fun _ => by simpa [hF] using hQ, fun hf => absurd (heq0.symm.trans hf) (by decide)⟩
        · have hne0 : (BitVec.setWidth 32 ai.toBitVec == 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro h; exact ha0 ((bv8_zext32_eq_iff ai 0).mp h)
          refine ⟨fun ht => absurd (hne0.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨ai.toBitVec, hLdA, ?_⟩
          by_cases ha7f : 127 < ai.toNat
          · have hgt : (127 : BitVec 32).ult (BitVec.setWidth 32 ai.toBitVec) = true := by
              simp only [BitVec.ult, show (127 : BitVec 32).toNat = 127 from rfl,
                Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
                decide_eq_true_eq]; exact ha7f
            have hF : asciiEqNoCase aBs bBs = false := by
              rw [← hInv]; simp [show ¬ (ai.toNat ≤ 0x7f) by omega]
            exact ⟨fun _ => by simpa [hF] using hQ,
              fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
          · have hle : (127 : BitVec 32).ult (BitVec.setWidth 32 ai.toBitVec) = false := by
              simp only [BitVec.ult, show (127 : BitVec 32).toNat = 127 from rfl,
                Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
                decide_eq_false_iff_not]; exact ha7f
            refine ⟨fun ht => absurd (hle.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨bi.toBitVec, hLdB, ?_⟩
            by_cases hb0 : bi = 0
            · have heq0 : (BitVec.setWidth 32 bi.toBitVec == 0#32) = true := by rw [hb0]; rfl
              have hF : asciiEqNoCase aBs bBs = false := by rw [← hInv, hb0]; simp
              exact ⟨fun _ => by simpa [hF] using hQ,
                fun hf => absurd (heq0.symm.trans hf) (by decide)⟩
            · have hne0 : (BitVec.setWidth 32 bi.toBitVec == 0#32) = false := by
                rw [beq_eq_false_iff_ne]; intro h; exact hb0 ((bv8_zext32_eq_iff bi 0).mp h)
              refine ⟨fun ht => absurd (hne0.symm.trans ht) (by decide), fun _ => ?_⟩
              refine ⟨bi.toBitVec, hLdB, ?_⟩
              by_cases hb7f : 127 < bi.toNat
              · have hgt : (127 : BitVec 32).ult (BitVec.setWidth 32 bi.toBitVec) = true := by
                  simp only [BitVec.ult, show (127 : BitVec 32).toNat = 127 from rfl,
                    Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
                    decide_eq_true_eq]; exact hb7f
                have hF : asciiEqNoCase aBs bBs = false := by
                  rw [← hInv]; simp [show ¬ (bi.toNat ≤ 0x7f) by omega]
                exact ⟨fun _ => by simpa [hF] using hQ,
                  fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
              · have hle : (127 : BitVec 32).ult (BitVec.setWidth 32 bi.toBitVec) = false := by
                  simp only [BitVec.ult, show (127 : BitVec 32).toNat = 127 from rfl,
                    Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec,
                    decide_eq_false_iff_not]; exact hb7f
                refine ⟨fun ht => absurd (hle.symm.trans ht) (by decide), fun _ => ?_⟩
                refine ⟨ai.toBitVec, hLdA, ?_⟩
                refine ⟨fun r m' => r.1 = (asciiLower ai).toBitVec ∧ m' = m, X,
                  hLower (ai.toBitVec, ()) m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
                rintro ⟨la, ⟨⟩⟩ m1 ⟨hla, hm1⟩; subst m1; subst hla
                refine ⟨bi.toBitVec, hLdB, ?_⟩
                refine ⟨fun r m' => r.1 = (asciiLower bi).toBitVec ∧ m' = m, X,
                  hLower (bi.toBitVec, ()) m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
                rintro ⟨lb, ⟨⟩⟩ m2 ⟨hlb, hm2⟩; subst m2; subst hlb
                by_cases hlow : asciiLower ai = asciiLower bi
                · have heqL : decide (BitVec.setWidth 32 (asciiLower ai).toBitVec ≠
                      BitVec.setWidth 32 (asciiLower bi).toBitVec) = false := by
                    rw [hlow]; simp
                  refine ⟨fun ht => absurd (heqL.symm.trans ht) (by decide), fun _ => ?_⟩
                  have hInv' : asciiEqNoCase (aBs.drop (i + 1)) (bBs.drop (i + 1)) =
                      asciiEqNoCase aBs bBs := by
                    rw [← hInv]; simp [ha0, hb0, show ai.toNat ≤ 0x7f by omega,
                      show bi.toNat ≤ 0x7f by omega, hlow]
                  rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq i (by omega)]
                  exact ih (i + 1) (by omega) ⟨by omega, hInv'⟩
                · have hneL : decide (BitVec.setWidth 32 (asciiLower ai).toBitVec ≠
                      BitVec.setWidth 32 (asciiLower bi).toBitVec) = true := by
                    rw [decide_eq_true_eq]; intro h
                    exact hlow ((bv8_zext32_eq_iff (asciiLower ai) (asciiLower bi)).mp h)
                  have hF : asciiEqNoCase aBs bBs = false := by rw [← hInv]; simp [hlow]
                  exact ⟨fun _ => by simpa [hF] using hQ,
                    fun hf => absurd (hneL.symm.trans hf) (by decide)⟩
      · have hieq : i = n.toNat := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 n.toNat).ult n = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnFit, Nat.lt_irrefl,
            decide_false]
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega),
          asciiEqNoCase] at hInv
        simpa [← hInv] using hQ)

#assert_std3 asym_ascii_eq_nocase_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
