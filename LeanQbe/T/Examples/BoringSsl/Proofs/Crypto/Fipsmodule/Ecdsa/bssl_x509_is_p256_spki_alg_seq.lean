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
# FrameCalc WP Proof for `bssl_x509_is_p256_spki_alg_seq`

Proves `bssl_x509_is_p256_spki_alg_seq_wp` against `bsslX509IsP256SpkiAlgSeqSpec ro`.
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

private theorem isP256SpkiAlgSeq_iff19 (bs : List UInt8) (hlen : bs.length = 19) :
    isP256SpkiAlgSeq bs = true ↔
      bs[0]'(by omega) = 0x06 ∧ bs[1]'(by omega) = 0x07 ∧
      (bs.drop 2).take 7 = kOidEcPublicKey ∧
      bs[9]'(by omega) = 0x06 ∧ bs[10]'(by omega) = 0x08 ∧
      (bs.drop 11).take 8 = kOidPrime256v1 := by
  have hk1 : kOidEcPublicKey.length = 7 := rfl
  have hk2 : kOidPrime256v1.length = 8 := rfl
  constructor
  · intro h
    unfold isP256SpkiAlgSeq at h
    rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩ <;> try (simp at hlen; done)
    have hrL : rest.length = 17 := by simp at hlen; omega
    unfold derGetTlv at h
    by_cases h0 : b0 = 0x06
    · subst h0
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt1 : b1.toNat < 0x80
      · simp only [hlt1, ↓reduceIte] at h
        by_cases hsh1 : rest.length < b1.toNat
        · simp [hsh1] at h
        · simp only [hsh1, ↓reduceIte] at h
          by_cases hoid1 : rest.take b1.toNat = kOidEcPublicKey
          · have hb1n : b1.toNat = 7 := by
              have := congrArg List.length hoid1
              rw [List.length_take_of_le (by omega), hk1] at this; exact this
            have hb1 : b1 = 0x07 := by
              apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hb1n
            subst hb1
            simp only [hoid1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            have hd7L : (rest.drop 7).length = 10 := by simp [hrL]
            rcases hd7 : rest.drop 7 with _ | ⟨c0, _ | ⟨c1, tail⟩⟩
            · simp [hd7] at hd7L
            · simp [hd7] at hd7L
            · have htlL : tail.length = 8 := by simp [hd7] at hd7L; omega
              have hc0 : (0x06 :: 0x07 :: rest)[9]'(by omega) = c0 := by
                have := congrArg (fun l => l[0]?) hd7
                simp only [List.getElem?_drop,
                  List.getElem?_eq_getElem (by omega : 7 < rest.length),
                  List.getElem?_cons_zero, Option.some.injEq] at this
                simpa using this
              have hc1 : (0x06 :: 0x07 :: rest)[10]'(by omega) = c1 := by
                have := congrArg (fun l => l[1]?) hd7
                simp only [List.getElem?_drop,
                  List.getElem?_eq_getElem (by omega : 7 + 1 < rest.length),
                  List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
                simpa using this
              have htail : ((0x06 :: 0x07 :: rest).drop 11).take 8 = tail := by
                simp only [List.drop_succ_cons]
                rw [show (9 : Nat) = 7 + 2 by rfl, ← List.drop_drop, hd7]
                simp [List.take_of_length_le (Nat.le_of_eq htlL)]
              rw [show (0x07 : UInt8).toNat = 7 from rfl, hd7] at h
              by_cases h0' : c0 = 0x06
              · subst h0'
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hlt2 : c1.toNat < 0x80
                · simp only [hlt2, ↓reduceIte] at h
                  by_cases hsh2 : tail.length < c1.toNat
                  · simp [hsh2] at h
                  · simp only [hsh2, ↓reduceIte] at h
                    cases hdt : tail.drop c1.toNat with
                    | cons _ _ => simp [hdt] at h
                    | nil =>
                      simp only [hdt, beq_iff_eq] at h
                      have hc1n : c1.toNat = 8 := by
                        have := congrArg List.length hdt; simp [htlL] at this; omega
                      have hc1eq : c1 = 0x08 := by
                        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hc1n
                      subst hc1eq
                      rw [List.take_of_length_le (by omega)] at h
                      exact ⟨rfl, rfl, hoid1, hc0, hc1, htail.trans h⟩
                · simp only [hlt2, ↓reduceIte] at h
                  by_cases h81 : c1 = 0x81
                  · subst h81; simp only [beq_self_eq_true, ↓reduceIte] at h
                    rcases tail with _ | ⟨t0, tl2⟩
                    · simp at htlL
                    · have htl2 : tl2.length = 7 := by simp at htlL; omega
                      by_cases ht0 : t0.toNat < 0x80
                      · simp [ht0] at h
                      · simp [ht0, show tl2.length < t0.toNat by omega] at h
                  · simp only [beq_eq_false_iff_ne.mpr h81, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h82 : c1 = 0x82
                    · subst h82; simp only [beq_self_eq_true, ↓reduceIte] at h
                      rcases tail with _ | ⟨t0, _ | ⟨t1, tl2⟩⟩
                      · simp at htlL
                      · simp at htlL
                      · have htl2 : tl2.length = 6 := by simp at htlL; omega
                        by_cases ht : t0.toNat * 256 + t1.toNat < 256
                        · simp [ht] at h
                        · simp [ht, show tl2.length < t0.toNat * 256 + t1.toNat by omega] at h
                    · simp [beq_eq_false_iff_ne.mpr h82] at h
              · simp [bne_iff_ne.mpr h0'] at h
          · simp [bne_iff_ne.mpr hoid1] at h
      · simp only [hlt1, ↓reduceIte] at h
        by_cases h81 : b1 = 0x81
        · subst h81; simp only [beq_self_eq_true, ↓reduceIte] at h
          rcases rest with _ | ⟨r0, tl⟩
          · simp at hrL
          · have htl : tl.length = 16 := by simp at hrL; omega
            by_cases hr0 : r0.toNat < 0x80
            · simp [hr0] at h
            · simp [hr0, show tl.length < r0.toNat by omega] at h
        · simp only [beq_eq_false_iff_ne.mpr h81, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h82 : b1 = 0x82
          · subst h82; simp only [beq_self_eq_true, ↓reduceIte] at h
            rcases rest with _ | ⟨r0, _ | ⟨r1, tl⟩⟩
            · simp at hrL
            · simp at hrL
            · have htl : tl.length = 15 := by simp at hrL; omega
              by_cases hr : r0.toNat * 256 + r1.toNat < 256
              · simp [hr] at h
              · simp [hr, show tl.length < r0.toNat * 256 + r1.toNat by omega] at h
          · simp [beq_eq_false_iff_ne.mpr h82] at h
    · simp [bne_iff_ne.mpr h0] at h
  · rintro ⟨h0, h1, hoid1, h9, h10, hoid2⟩
    rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩ <;> try (simp at hlen; done)
    have hrL : rest.length = 17 := by simp at hlen; omega
    simp only [List.getElem_cons_zero, List.getElem_cons_succ,
      List.drop_succ_cons, List.drop_zero] at h0 h1 hoid1 h9 h10 hoid2
    subst h0; subst h1
    have hd7L : (rest.drop 7).length = 10 := by simp [hrL]
    rcases hd7 : rest.drop 7 with _ | ⟨c0, _ | ⟨c1, tail⟩⟩
    · simp [hd7] at hd7L
    · simp [hd7] at hd7L
    · have htlL : tail.length = 8 := by simp [hd7] at hd7L; omega
      have hc0 : c0 = 0x06 := by
        have := congrArg (fun l => l[0]?) hd7
        simp only [List.getElem?_drop, List.getElem?_eq_getElem (by omega : 7 < rest.length),
          List.getElem?_cons_zero, Option.some.injEq] at this
        exact this.symm.trans h9
      have hc1 : c1 = 0x08 := by
        have := congrArg (fun l => l[1]?) hd7
        simp only [List.getElem?_drop, List.getElem?_eq_getElem (by omega : 7 + 1 < rest.length),
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        exact this.symm.trans h10
      have htail : tail = kOidPrime256v1 := by
        rw [show (9 : Nat) = 7 + 2 by rfl, ← List.drop_drop, hd7] at hoid2
        simpa [List.take_of_length_le (Nat.le_of_eq htlL)] using hoid2
      subst hc0; subst hc1; subst htail
      unfold isP256SpkiAlgSeq derGetTlv
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show (0x07 : UInt8).toNat < 0x80 by decide,
        show ¬ (rest.length < (0x07 : UInt8).toNat) by rw [hrL]; decide,
        show rest.take (0x07 : UInt8).toNat = kOidEcPublicKey from hoid1,
        show rest.drop (0x07 : UInt8).toNat = 0x06 :: 0x08 :: kOidPrime256v1 from hd7,
        show (0x08 : UInt8).toNat < 0x80 by decide,
        show ¬ (kOidPrime256v1.length < (0x08 : UInt8).toNat) by decide,
        List.drop_eq_nil_of_le (show (0x08 : UInt8).toNat ≥ kOidPrime256v1.length by decide),
        List.take_of_length_le (show kOidPrime256v1.length ≤ (0x08 : UInt8).toNat by decide),
        beq_self_eq_true]

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_is_p256_spki_alg_seq`. -/
public theorem bssl_x509_is_p256_spki_alg_seq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, bsslX509IsP256SpkiAlgSeqSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_is_p256_spki_alg_seq_body a m Q X := by
  rintro ⟨algPtr, algLen, ⟨⟩⟩ m Q X hspec
  unfold bsslX509IsP256SpkiAlgSeqSpec at hspec
  dsimp only at hspec
  unfold Func.wpRoInd bssl_x509_is_p256_spki_alg_seq_body
  by_cases hBad : algPtr = 0#64 ∨ algLen ≠ 19#64
  · rw [ite_eq_left hBad] at hspec
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i64]
    by_cases hp0 : algPtr = 0#64
    · subst hp0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · have hne19 : algLen ≠ 19#64 := hBad.resolve_left hp0
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
      exact ⟨fun _ => hspec, fun hf => absurd hne19 (decide_eq_false_iff_not.mp hf)⟩
  · rw [ite_eq_right hBad] at hspec
    obtain ⟨hRo, hdisj, bs, hlen, hbA, hQ⟩ := hspec
    have hpNe : algPtr ≠ 0#64 := fun h => hBad (Or.inl h)
    have hLen19 : algLen = 19#64 := Classical.byContradiction fun h => hBad (Or.inr h)
    subst hLen19
    have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
    have hse9 : BitVec.signExtend 64 (9 : BitVec 32) = 9#64 := by decide
    have hse10 : BitVec.signExtend 64 (10 : BitVec 32) = 10#64 := by decide
    have hneByte : ∀ (b c : UInt8), b ≠ c →
        (BitVec.setWidth 32 b.toBitVec != BitVec.setWidth 32 c.toBitVec) = true := by
      intro b c hne; apply bne_iff_ne.mpr; intro heq; apply hne
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat heq
      simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.toBitVec.isLt,
        Nat.mod_eq_of_lt c.toBitVec.isLt] using this
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32, i64]
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hpNe, fun _ => ?_⟩
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    rw [hse0, BitVec.add_zero]
    have hld0 := load_byte_of_bytesReadable hbA (i := 0) (by omega) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hld0
    refine ⟨(bs[0]'(by omega)).toBitVec, hld0, ?_⟩
    by_cases hb0 : bs[0]'(by omega) = 0x06
    · have h0F : (BitVec.setWidth 32 (bs[0]'(by omega)).toBitVec != 6#32) = false := by
        rw [hb0]; decide
      refine ⟨fun ht => absurd (h0F.symm.trans ht) (by decide), fun _ => ?_⟩
      rw [hse1]
      refine ⟨(bs[1]'(by omega)).toBitVec,
        load_byte_of_bytesReadable hbA (i := 1) (by omega) (by omega), ?_⟩
      by_cases hb1 : bs[1]'(by omega) = 0x07
      · have h1F : (BitVec.setWidth 32 (bs[1]'(by omega)).toBitVec != 7#32) = false := by
          rw [hb1]; decide
        refine ⟨fun ht => absurd (h1F.symm.trans ht) (by decide), fun _ => ?_⟩
        obtain ⟨pEc, R_ec, hEcAddr, _, hEcMem⟩ := hRo.oid_ec
        refine ⟨pEc, hEcAddr, ?_⟩
        rw [BitVec.add_zero]
        have hbS1 := bytesReadable_slice hbA (off := 2) (len := 7) (by omega) (by omega)
        have hbEc : BytesReadable ro m pEc kOidEcPublicKey := Or.inr ⟨hdisj, R_ec, hEcMem⟩
        refine ⟨fun r m' => r.1 = (if (bs.drop 2).take 7 = kOidEcPublicKey then 1#64 else 0#64) ∧
            m' = m, X,
          hEq _ _ _ _ ⟨(bs.drop 2).take 7, kOidEcPublicKey, by simp [hlen], rfl, hbS1, hbEc,
            rfl, rfl⟩,
          fun ⟨rc1, ⟨⟩⟩ m1 ⟨hrc1, hm1⟩ => ?_, fun _ _ _ _ hx => hx⟩
        subst hrc1; rw [hm1]
        by_cases hoid1 : (bs.drop 2).take 7 = kOidEcPublicKey
        · simp only [hoid1, ↓reduceIte]
          refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          rw [hse9]
          refine ⟨(bs[9]'(by omega)).toBitVec,
            load_byte_of_bytesReadable hbA (i := 9) (by omega) (by omega), ?_⟩
          by_cases hb9 : bs[9]'(by omega) = 0x06
          · have h9F : (BitVec.setWidth 32 (bs[9]'(by omega)).toBitVec != 6#32) = false := by
              rw [hb9]; decide
            refine ⟨fun ht => absurd (h9F.symm.trans ht) (by decide), fun _ => ?_⟩
            rw [hse10]
            refine ⟨(bs[10]'(by omega)).toBitVec,
              load_byte_of_bytesReadable hbA (i := 10) (by omega) (by omega), ?_⟩
            by_cases hb10 : bs[10]'(by omega) = 0x08
            · have h10F : (BitVec.setWidth 32 (bs[10]'(by omega)).toBitVec != 8#32) = false := by
                rw [hb10]; decide
              refine ⟨fun ht => absurd (h10F.symm.trans ht) (by decide), fun _ => ?_⟩
              intro ⟨J, ⟨⟩⟩ hJ
              obtain ⟨pP, R_p, hPAddr, _, hPMem⟩ := hRo.oid_p256
              refine ⟨pP, hPAddr, ?_⟩
              rw [BitVec.add_zero]
              have hbS2 := bytesReadable_slice hbA (off := 11) (len := 8) (by omega) (by omega)
              have hbP : BytesReadable ro m pP kOidPrime256v1 := Or.inr ⟨hdisj, R_p, hPMem⟩
              refine ⟨fun r m' => r.1 = (if (bs.drop 11).take 8 =
                kOidPrime256v1 then 1#64 else 0#64) ∧
                  m' = m, X,
                hEq _ _ _ _ ⟨(bs.drop 11).take 8, kOidPrime256v1, by simp [hlen], rfl, hbS2, hbP,
                  rfl, rfl⟩,
                fun ⟨rc2, ⟨⟩⟩ m2 ⟨hrc2, hm2⟩ => ?_, fun _ _ _ _ hx => hx⟩
              subst hrc2; rw [hm2]
              by_cases hoid2 : (bs.drop 11).take 8 = kOidPrime256v1
              · have hT : isP256SpkiAlgSeq bs = true :=
                  (isP256SpkiAlgSeq_iff19 bs hlen).mpr ⟨hb0, hb1, hoid1, hb9, hb10, hoid2⟩
                rw [hT] at hQ; simp only [↓reduceIte] at hQ
                simp only [hoid2, ↓reduceIte]
                exact ⟨fun _ => hJ.1 (1#32, ()) m hQ, fun hf => absurd hf (by decide)⟩
              · have hF : isP256SpkiAlgSeq bs = false := by
                  cases h : isP256SpkiAlgSeq bs with
                  | false => rfl
                  | true => exact absurd ((isP256SpkiAlgSeq_iff19 bs hlen).mp h).2.2.2.2.2 hoid2
                rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                simp only [hoid2, ↓reduceIte]
                exact ⟨fun ht => absurd ht (by decide), fun _ => hJ.1 (0#32, ()) m hQ⟩
            · have hF : isP256SpkiAlgSeq bs = false := by
                cases h : isP256SpkiAlgSeq bs with
                | false => rfl
                | true => exact absurd ((isP256SpkiAlgSeq_iff19 bs hlen).mp h).2.2.2.2.1 hb10
              rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
              have ht := hneByte (bs[10]'(by omega)) 0x08 hb10
              exact ⟨fun _ => hQ, fun hf => absurd (ht.symm.trans hf) (by decide)⟩
          · have hF : isP256SpkiAlgSeq bs = false := by
              cases h : isP256SpkiAlgSeq bs with
              | false => rfl
              | true => exact absurd ((isP256SpkiAlgSeq_iff19 bs hlen).mp h).2.2.2.1 hb9
            rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
            have ht := hneByte (bs[9]'(by omega)) 0x06 hb9
            exact ⟨fun _ => hQ, fun hf => absurd (ht.symm.trans hf) (by decide)⟩
        · have hF : isP256SpkiAlgSeq bs = false := by
            cases h : isP256SpkiAlgSeq bs with
            | false => rfl
            | true => exact absurd ((isP256SpkiAlgSeq_iff19 bs hlen).mp h).2.2.1 hoid1
          rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
          simp only [hoid1, ↓reduceIte]
          exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩
      · have hF : isP256SpkiAlgSeq bs = false := by
          cases h : isP256SpkiAlgSeq bs with
          | false => rfl
          | true => exact absurd ((isP256SpkiAlgSeq_iff19 bs hlen).mp h).2.1 hb1
        rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        have ht := hneByte (bs[1]'(by omega)) 0x07 hb1
        exact ⟨fun _ => hQ, fun hf => absurd (ht.symm.trans hf) (by decide)⟩
    · have hF : isP256SpkiAlgSeq bs = false := by
        cases h : isP256SpkiAlgSeq bs with
        | false => rfl
        | true => exact absurd ((isP256SpkiAlgSeq_iff19 bs hlen).mp h).1 hb0
      rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      have ht := hneByte (bs[0]'(by omega)) 0x06 hb0
      exact ⟨fun _ => hQ, fun hf => absurd (ht.symm.trans hf) (by decide)⟩

#assert_std3 bssl_x509_is_p256_spki_alg_seq_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
