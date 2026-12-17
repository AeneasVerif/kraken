/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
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
# FrameCalc WP Proof for `bssl_x509_is_ecdsa_sha256_alg_seq`

Proves `bssl_x509_is_ecdsa_sha256_alg_seq_wp` against `bsslX509IsEcdsaSha256AlgSeqSpec ro`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem isEcdsaSha256AlgSeq_iff10 (bs : List UInt8) (hlen : bs.length = 10) :
    isEcdsaSha256AlgSeq bs = true ↔
      bs[0]'(by omega) = 0x06 ∧ bs[1]'(by omega) = 0x08 ∧
      (bs.drop 2).take 8 = kOidEcdsaWithSha256 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrL : rest.length = 8 := by simp at hlen; omega
    simp only [isEcdsaSha256AlgSeq, derGetTlv, List.getElem_cons_zero, List.getElem_cons_succ,
      List.drop_succ_cons, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hrL)]
    by_cases h0 : b0 = 0x06
    · subst h0
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases h1 : b1 = 0x08
      · subst h1
        rw [show (0x08 : UInt8).toNat = 8 from rfl]
        simp only [show (8 : Nat) < 0x80 by decide, ↓reduceIte,
          show ¬ (rest.length < 8) by omega,
          List.drop_eq_nil_of_le (by omega : rest.length ≤ 8),
          List.take_of_length_le (by omega : rest.length ≤ 8), beq_iff_eq, true_and]
      · simp only [h1, false_and, iff_false]
        by_cases hlt : b1.toNat < 0x80
        · simp only [hlt, ↓reduceIte]
          by_cases hsh : rest.length < b1.toNat
          · simp [hsh]
          · simp only [hsh, ↓reduceIte]
            have hne : b1.toNat ≠ 8 := fun heq => h1 (by
              apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact heq)
            have hneNil : rest.drop b1.toNat ≠ [] := by
              intro hnil; have := congrArg List.length hnil; simp [hrL] at this; omega
            cases hdrop : rest.drop b1.toNat with
            | nil => exact absurd hdrop hneNil
            | cons _ _ => simp
        · simp only [hlt, ↓reduceIte]
          by_cases h81 : b1 = 0x81
          · subst h81
            simp only [beq_self_eq_true, ↓reduceIte]
            rcases rest with _ | ⟨r0, tl⟩
            · simp at hrL
            · have htlL : tl.length = 7 := by simp at hrL; omega
              by_cases hr0 : r0.toNat < 0x80
              · simp [hr0]
              · simp [hr0, show tl.length < r0.toNat by omega]
          · simp only [beq_eq_false_iff_ne.mpr h81, Bool.false_eq_true, ↓reduceIte]
            by_cases h82 : b1 = 0x82
            · subst h82
              simp only [beq_self_eq_true, ↓reduceIte]
              rcases rest with _ | ⟨r0, _ | ⟨r1, tl⟩⟩
              · simp at hrL
              · simp at hrL
              · have htlL : tl.length = 6 := by simp at hrL; omega
                by_cases h256 : r0.toNat * 256 + r1.toNat < 256
                · simp [h256]
                · simp [h256, show tl.length < r0.toNat * 256 + r1.toNat by omega]
            · simp [beq_eq_false_iff_ne.mpr h82]
    · simp [h0, bne_iff_ne.mpr h0]

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_is_ecdsa_sha256_alg_seq`. -/
public theorem bssl_x509_is_ecdsa_sha256_alg_seq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, bsslX509IsEcdsaSha256AlgSeqSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_is_ecdsa_sha256_alg_seq_body a m Q X := by
  rintro ⟨algPtr, algLen, ⟨⟩⟩ m Q X hspec
  unfold bsslX509IsEcdsaSha256AlgSeqSpec at hspec
  dsimp only at hspec
  unfold Func.wpRoInd bssl_x509_is_ecdsa_sha256_alg_seq_body
  by_cases hBad : algPtr = 0#64 ∨ algLen ≠ 10#64
  · rw [ite_eq_left hBad] at hspec
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i64]
    by_cases hp0 : algPtr = 0#64
    · subst hp0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · have hne10 : algLen ≠ 10#64 := hBad.resolve_left hp0
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
      exact ⟨fun _ => hspec, fun hf => absurd hne10 (decide_eq_false_iff_not.mp hf)⟩
  · rw [ite_eq_right hBad] at hspec
    obtain ⟨hRo, hdisj, bs, hlen, hbA, hQ⟩ := hspec
    have hpNe : algPtr ≠ 0#64 := fun h => hBad (Or.inl h)
    have hLen10 : algLen = 10#64 := Classical.byContradiction fun h => hBad (Or.inr h)
    subst hLen10
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32, i64]
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hpNe, fun _ => ?_⟩
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    have hld0 := load_byte_of_bytesReadable hbA (i := 0) (by omega) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hld0
    have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
    rw [hse0, BitVec.add_zero]
    refine ⟨(bs[0]'(by omega)).toBitVec, hld0, ?_⟩
    by_cases hb0 : bs[0]'(by omega) = 0x06
    · have hne0F : (BitVec.setWidth 32 (bs[0]'(by omega)).toBitVec != 6#32) = false := by
        rw [hb0]; decide
      refine ⟨fun ht => absurd (hne0F.symm.trans ht) (by decide), fun _ => ?_⟩
      rw [hse1]
      have hld1 := load_byte_of_bytesReadable hbA (i := 1) (by omega) (by omega)
      refine ⟨(bs[1]'(by omega)).toBitVec, hld1, ?_⟩
      by_cases hb1 : bs[1]'(by omega) = 0x08
      · have hne1F : (BitVec.setWidth 32 (bs[1]'(by omega)).toBitVec != 8#32) = false := by
          rw [hb1]; decide
        refine ⟨fun ht => absurd (hne1F.symm.trans ht) (by decide), fun _ => ?_⟩
        intro ⟨J, ⟨⟩⟩ hJ
        obtain ⟨pOid, R_ro, hOidAddr, _, hOidMem⟩ := hRo.oid_sig
        refine ⟨pOid, hOidAddr, ?_⟩
        rw [BitVec.add_zero]
        have hbSlice := bytesReadable_slice hbA (off := 2) (len := 8) (by omega) (by omega)
        have hbOid : BytesReadable ro m pOid kOidEcdsaWithSha256 := Or.inr ⟨hdisj, R_ro, hOidMem⟩
        refine ⟨fun r m' => r.1 = (if (bs.drop 2).take 8 =
          kOidEcdsaWithSha256 then 1#64 else 0#64) ∧
            m' = m, X,
          hEq _ _ _ _ ⟨(bs.drop 2).take 8, kOidEcdsaWithSha256, by simp [hlen], rfl, hbSlice,
            hbOid, rfl, rfl⟩,
          fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hm'⟩ => ?_, fun _ _ _ _ hx => hx⟩
        subst hrc; rw [hm']
        by_cases hoid : (bs.drop 2).take 8 = kOidEcdsaWithSha256
        · have hTrue : isEcdsaSha256AlgSeq bs = true :=
            (isEcdsaSha256AlgSeq_iff10 bs hlen).mpr ⟨hb0, hb1, hoid⟩
          rw [hTrue] at hQ; simp only [↓reduceIte] at hQ
          simp only [hoid, ↓reduceIte]
          exact ⟨fun _ => hJ.1 (1#32, ()) m hQ, fun hf => absurd hf (by decide)⟩
        · have hFalse : isEcdsaSha256AlgSeq bs = false := by
            cases h : isEcdsaSha256AlgSeq bs with
            | false => rfl
            | true => exact absurd ((isEcdsaSha256AlgSeq_iff10 bs hlen).mp h).2.2 hoid
          rw [hFalse] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
          simp only [hoid, ↓reduceIte]
          exact ⟨fun ht => absurd ht (by decide), fun _ => hJ.1 (0#32, ()) m hQ⟩
      · have hne1T : (BitVec.setWidth 32 (bs[1]'(by omega)).toBitVec != 8#32) = true := by
          apply bne_iff_ne.mpr; intro heq; apply hb1
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          have := congrArg BitVec.toNat heq
          simpa [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (bs[1]'(by omega)).toBitVec.isLt] using this
        have hFalse : isEcdsaSha256AlgSeq bs = false := by
          cases h : isEcdsaSha256AlgSeq bs with
          | false => rfl
          | true => exact absurd ((isEcdsaSha256AlgSeq_iff10 bs hlen).mp h).2.1 hb1
        rw [hFalse] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        exact ⟨fun _ => hQ, fun hf => absurd (hne1T.symm.trans hf) (by decide)⟩
    · have hne0T : (BitVec.setWidth 32 (bs[0]'(by omega)).toBitVec != 6#32) = true := by
        apply bne_iff_ne.mpr; intro heq; apply hb0
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat heq
        simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (bs[0]'(by omega)).toBitVec.isLt] using this
      have hFalse : isEcdsaSha256AlgSeq bs = false := by
        cases h : isEcdsaSha256AlgSeq bs with
        | false => rfl
        | true => exact absurd ((isEcdsaSha256AlgSeq_iff10 bs hlen).mp h).1 hb0
      rw [hFalse] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      exact ⟨fun _ => hQ, fun hf => absurd (hne0T.symm.trans hf) (by decide)⟩

#assert_std3 bssl_x509_is_ecdsa_sha256_alg_seq_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
