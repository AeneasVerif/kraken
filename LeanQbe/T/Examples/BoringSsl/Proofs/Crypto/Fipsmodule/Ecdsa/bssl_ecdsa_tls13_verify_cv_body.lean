/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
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
# FrameCalc WP Proof for `bssl_ecdsa_tls13_verify_cv_body`

Proves `bssl_ecdsa_tls13_verify_cv_body_wp` against `bsslEcdsaTls13VerifyCvBodySpec ro`,
refining `Spec.tls13VerifyCv0403` (RFC 8446 §4.4.3 `0x0403` `CertificateVerify`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem bv_getLsbD_ge_false {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))]
  decide

private theorem nat_shl_or_eq_add : ∀ (k x y : Nat), y < 2 ^ k → (x <<< k ||| y) = x * 2 ^ k + y
  | 0, x, y, hy => by
    have : y = 0 := by omega
    subst this; simp
  | k + 1, x, y, hy => by
    have ih := nat_shl_or_eq_add k x (y / 2) (by rw [Nat.pow_succ] at hy; omega)
    have hdiv : (x <<< (k + 1) ||| y) / 2 = (x <<< k ||| y / 2) := by
      rw [Nat.or_div_two, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (by decide)]
    have hmod : (x <<< (k + 1) ||| y) % 2 = y % 2 := by
      rw [Nat.or_mod_two, Nat.shiftLeft_eq, Nat.pow_succ, ← Nat.mul_assoc,
        Nat.mul_mod_left, Nat.zero_or]
    have hdm := Nat.div_add_mod (x <<< (k + 1) ||| y) 2
    rw [hdiv, hmod, ih] at hdm
    rw [← hdm, Nat.pow_succ, ← Nat.mul_assoc]; omega

private theorem u16_be_combine (b0 b1 : UInt8) :
    let v : BitVec 16 :=
      BitVec.setWidth 16
        (BitVec.setWidth 32 (BitVec.setWidth 16 b0.toBitVec) <<< ((8 : BitVec 32).toNat % 32) |||
         BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec))
    v.toNat = b0.toNat * 256 + b1.toNat := by
  intro v
  have hEq : v = b0.toBitVec ++ b1.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    dsimp only [v]
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    simp only [show (8 : BitVec 32).toNat % 32 = 8 from rfl, hk, decide_true,
      show k < 32 by omega, Bool.true_and]
    by_cases h8 : k < 8
    · simp [h8]
    · simp [h8, show 8 ≤ k by omega, show k - 8 < 32 by omega, show k - 8 < 16 by omega]
  rw [hEq, BitVec.toNat_append]
  have h1 : b1.toBitVec.toNat < 2 ^ 8 := b1.toBitVec.isLt
  simpa [show (2 : Nat) ^ 8 =
    256 from rfl] using nat_shl_or_eq_add 8 b0.toBitVec.toNat b1.toBitVec.toNat h1

private theorem u64_be_combine (b2 b3 : UInt8) :
    let v : BitVec 64 :=
      (BitVec.setWidth 64 b2.toBitVec <<< ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)) |||
      BitVec.setWidth 64 b3.toBitVec
    v.toNat = b2.toNat * 256 + b3.toNat := by
  intro v
  have hsh : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
  have hEq : v = BitVec.setWidth 64 (b2.toBitVec ++ b3.toBitVec) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    dsimp only [v]; rw [hsh, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append]
    simp only [hk, decide_true, Bool.true_and]
    by_cases h8 : k < 8
    · simp [h8]
    · by_cases h16 : k < 16
      · simp [h8, show 8 ≤ k by omega, show k - 8 < 64 by omega]
      · have hgt0 : b2.toBitVec.getLsbD (k - 8) = false :=
          bv_getLsbD_ge_false b2.toBitVec (by omega)
        simp [h8, show 8 ≤ k by omega, hgt0]
  rw [hEq, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (b2.toBitVec ++ b3.toBitVec).isLt (by decide : 2 ^ 16 < 2 ^ 64)),
    BitVec.toNat_append]
  have h3 : b3.toBitVec.toNat < 2 ^ 8 := b3.toBitVec.isLt
  simpa [show (2 : Nat) ^ 8 =
    256 from rfl] using nat_shl_or_eq_add 8 b2.toBitVec.toNat b3.toBitVec.toNat h3

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_tls13_verify_cv_body`. -/
public theorem bssl_ecdsa_tls13_verify_cv_body_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hVer : Γ.Has "bssl_ecdsa_verify_p256_sha256" (bsslEcdsaVerifyP256Sha256Spec ro)) :
    ∀ a m Q X, bsslEcdsaTls13VerifyCvBodySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_tls13_verify_cv_body_body a m Q X := by
  rintro ⟨pubPtr, sigInPtr, sigInLen, cvPtr, cvLen, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaTls13VerifyCvBodySpec at hspec
  dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_tls13_verify_cv_body_body
  by_cases hNull : pubPtr = 0#64 ∨ sigInPtr = 0#64 ∨ cvPtr = 0#64
  · rw [ite_eq_left hNull] at hspec
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    intro ⟨K_null, ⟨⟩⟩ hKnull
    have hRetNull : K_null () m := by
      apply hKnull.1
      dsimp only [Blocks.get, wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i32]
      exact hspec
    by_cases hp0 : pubPtr = 0#64
    · subst hp0; exact ⟨fun _ => hRetNull, fun hf => absurd hf (by decide)⟩
    · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
      by_cases hs0 : sigInPtr = 0#64
      · subst hs0; exact ⟨fun _ => hRetNull, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hs0, fun _ => ?_⟩
        have hc0 : cvPtr = 0#64 := by
          rcases hNull with h | h | h
          · exact absurd h hp0
          · exact absurd h hs0
          · exact h
        subst hc0
        exact ⟨fun _ => hRetNull, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hNull] at hspec
    obtain ⟨hRo, hdisj, hres, hcv4Ne, pubBs, sigInBs, cvBs, hpubL, hsigL, hcvL, hbits,
      hpubR, hsigR, hcvR, hQ⟩ := hspec
    have hpNe : pubPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hsNe : sigInPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hcNe : cvPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr h))
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i16, i32, i64]
    intro ⟨K_null, ⟨⟩⟩ _
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hpNe, fun _ => ?_⟩
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hsNe, fun _ => ?_⟩
    refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hcNe, fun _ => ?_⟩
    by_cases hlt4 : cvBs.length < 4
    · have hUlt : cvLen.ult (4 : BitVec 64) = true := by
        simp only [BitVec.ult, ← hcvL, show (4 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]
        exact hlt4
      refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
      have hspecOut : tls13VerifyCv0403 pubBs sigInBs cvBs = some sslAdDecodeError := by
        unfold tls13VerifyCv0403 tls13VerifyCv0403WithHash; simp [hlt4]
      rw [hspecOut] at hQ; exact hQ
    · have hge4 : 4 ≤ cvBs.length := by omega
      have hUltF : cvLen.ult (4 : BitVec 64) = false := by
        simp only [BitVec.ult, ← hcvL, show (4 : BitVec 64).toNat = 4 from rfl,
          decide_eq_false_iff_not]
        omega
      refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
      rcases cvBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, derBs⟩⟩⟩⟩ <;> try (simp at hge4; done)
      have hderLen_eq : (b0 :: b1 :: b2 :: b3 :: derBs).length = 4 + derBs.length := by
        simp; omega
      have hcvLe : (b0 :: b1 :: b2 :: b3 :: derBs).length ≤ 2 ^ 64 := by
        rw [hcvL]; exact Nat.le_of_lt cvLen.isLt
      have hcvLt : (b0 :: b1 :: b2 :: b3 :: derBs).length < 2 ^ 64 := by
        rw [hcvL]; exact cvLen.isLt
      have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
      have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      have hse2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
      have hse3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := by decide
      rw [hse0, BitVec.add_zero]
      have hld0 := load_byte_of_bytesReadable hcvR (i := 0) (by simp) hcvLt
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hld0
      refine ⟨b0.toBitVec, hld0, ?_⟩
      rw [hse1]
      refine ⟨b1.toBitVec, load_byte_of_bytesReadable hcvR (i := 1) (by simp) hcvLt, ?_⟩
      rw [hse2]
      refine ⟨b2.toBitVec, load_byte_of_bytesReadable hcvR (i := 2) (by simp) hcvLt, ?_⟩
      rw [hse3]
      refine ⟨b3.toBitVec, load_byte_of_bytesReadable hcvR (i := 3) (by simp) hcvLt, ?_⟩
      let algBv : BitVec 16 :=
        BitVec.setWidth 16
          (BitVec.setWidth 32 (BitVec.setWidth 16 b0.toBitVec) <<< ((8 : BitVec 32).toNat % 32) |||
           BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec))
      let slenBv : BitVec 64 :=
        (BitVec.setWidth 64 b2.toBitVec <<< ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)) |||
        BitVec.setWidth 64 b3.toBitVec
      have halgNat : algBv.toNat = b0.toNat * 256 + b1.toNat := u16_be_combine b0 b1
      have hslenNat : slenBv.toNat = b2.toNat * 256 + b3.toNat := u64_be_combine b2 b3
      have hdecAlg : decodeU16BE ((b0 :: b1 :: b2 :: b3 :: derBs).take 2) =
          some (b0.toNat * 256 + b1.toNat) := by
        simp [decodeU16BE]
      have hdecLen : decodeU16BE (((b0 :: b1 :: b2 :: b3 :: derBs).drop 2).take 2) =
          some (b2.toNat * 256 + b3.toNat) := by
        simp [decodeU16BE]
      have h4add : ((4 : BitVec 64) + slenBv).toNat = 4 + (b2.toNat * 256 + b3.toNat) := by
        rw [BitVec.toNat_add, hslenNat, show (4 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by have := b2.toNat_lt; have := b3.toNat_lt; omega)]
      by_cases hlenEq : 4 + (b2.toNat * 256 + b3.toNat) = (b0 :: b1 :: b2 :: b3 :: derBs).length
      · have hneF : ((4 : BitVec 64) + slenBv != cvLen) = false := by
          apply bne_eq_false_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; rw [h4add, ← hcvL]
          exact hlenEq
        refine ⟨fun ht => absurd (hneF.symm.trans ht) (by decide), fun _ => ?_⟩
        by_cases halgOk : b0.toNat * 256 + b1.toNat = sigAlgEcdsaSecp256r1Sha256.toNat
        · have halgF : (BitVec.setWidth 32 algBv != (1027 : BitVec 32)) = false := by
            apply bne_eq_false_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, halgNat,
              Nat.mod_eq_of_lt (by have := b0.toNat_lt; have := b1.toNat_lt; omega),
              halgOk]; decide
          refine ⟨fun ht => absurd (halgF.symm.trans ht) (by decide), fun _ => ?_⟩
          intro ⟨K_dec, ⟨⟩⟩ hKdec
          have hRetDec : tls13VerifyCv0403 pubBs sigInBs (b0 :: b1 :: b2 :: b3 :: derBs) =
              some sslAdDecryptError → K_dec () m := fun hsp => by
            apply hKdec.1
            dsimp only [Blocks.get, wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i32]
            rw [hsp] at hQ; exact hQ
          by_cases hsRange : 8 ≤ b2.toNat * 256 + b3.toNat ∧ b2.toNat * 256 + b3.toNat ≤ 72
          · have hlt8F : slenBv.ult (8 : BitVec 64) = false := by
              simp only [BitVec.ult, hslenNat, show (8 : BitVec 64).toNat = 8 from rfl,
                decide_eq_false_iff_not]; omega
            have hgt72F : (72 : BitVec 64).ult slenBv = false := by
              simp only [BitVec.ult, hslenNat, show (72 : BitVec 64).toNat = 72 from rfl,
                decide_eq_false_iff_not]; omega
            refine ⟨fun ht => absurd (hlt8F.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨fun ht => absurd (hgt72F.symm.trans ht) (by decide), fun _ => ?_⟩
            have hderL : derBs.length = slenBv.toNat := by rw [hslenNat]; omega
            have hderR : BytesReadable ro m (cvPtr + (4 : BitVec 64)) derBs := by
              have hsl := bytesReadable_slice hcvR (off := 4) (len := derBs.length)
                (by omega) hcvLe
              simpa [List.take_of_length_le (Nat.le_refl _)] using hsl
            have hVerPre : bsslEcdsaVerifyP256Sha256Spec ro
                (pubPtr, sigInPtr, sigInLen, cvPtr + (4 : BitVec 64), slenBv, ()) m
                (fun r m' => r.1 =
                  (if ecdsaP256VerifySha256 pubBs sigInBs derBs then 1#32 else 0#32) ∧
                  m' = m) X := by
              unfold bsslEcdsaVerifyP256Sha256Spec; dsimp only
              rw [ite_eq_right (by intro h; rcases h with h | h | ⟨_, h⟩
                                   · exact hpNe h
                                   · exact hcv4Ne h
                                   · exact hsNe h)]
              exact ⟨hRo, hdisj, hres, pubBs, sigInBs, derBs, hpubL, hsigL, hderL, hbits,
                hpubR, hsigR, hderR, ⟨rfl, rfl⟩⟩
            refine ⟨_, _, hVer _ _ _ _ hVerPre, fun ⟨ok, ⟨⟩⟩ m' ⟨hok, hm'⟩ => ?_,
              fun _ _ _ _ hx => hx⟩
            subst hok; rw [hm']
            dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
              CmpOp.evalBits, i32, i64]
            have hspecEq : tls13VerifyCv0403 pubBs sigInBs (b0 :: b1 :: b2 :: b3 :: derBs) =
                if ecdsaP256VerifySha256 pubBs sigInBs derBs then none else some sslAdDecryptError
                  := by
              unfold tls13VerifyCv0403 tls13VerifyCv0403WithHash ecdsaP256VerifySha256
              have hnot4 : ¬((b0 :: b1 :: b2 :: b3 :: derBs).length < 4) := by omega
              have h1 : (4 + (b2.toNat * 256 + b3.toNat) !=
                (b0 :: b1 :: b2 :: b3 :: derBs).length) =
                  false := bne_eq_false_iff_eq.mpr hlenEq
              have h2 : (b0.toNat * 256 + b1.toNat != sigAlgEcdsaSecp256r1Sha256.toNat) =
                  false := bne_eq_false_iff_eq.mpr halgOk
              have h3 : ((b2.toNat * 256 + b3.toNat < 8) ||
                  (b2.toNat * 256 + b3.toNat > ecdsaP256MaxDerLen)) = false := by
                unfold ecdsaP256MaxDerLen; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                omega
              rw [hdecAlg, hdecLen]
              simp only [hnot4, ↓reduceIte, h1, h2, h3, Bool.false_eq_true,
                List.drop_succ_cons, List.drop_zero]
            rw [hspecEq] at hQ
            intro ⟨J, ⟨⟩⟩ hJ
            cases hv : ecdsaP256VerifySha256 pubBs sigInBs derBs with
            | true =>
              rw [hv] at hQ; simp only [↓reduceIte] at hQ ⊢
              exact ⟨fun _ => hJ.1 (1#32, ()) m hQ, fun hf => absurd hf (by decide)⟩
            | false =>
              rw [hv] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ ⊢
              exact ⟨fun ht => absurd ht (by decide),
                fun _ => hJ.1 (0#32 - BitVec.setWidth 32 (51 : UInt8).toBitVec, ()) m hQ⟩
          · have hspecOut : tls13VerifyCv0403 pubBs sigInBs (b0 :: b1 :: b2 :: b3 :: derBs) =
                some sslAdDecryptError := by
              unfold tls13VerifyCv0403 tls13VerifyCv0403WithHash
              have hnot4 : ¬((b0 :: b1 :: b2 :: b3 :: derBs).length < 4) := by omega
              simp only [hnot4, ↓reduceIte, hdecAlg, hdecLen,
                show (4 + (b2.toNat * 256 + b3.toNat) != (b0 :: b1 :: b2 :: b3 :: derBs).length) =
                  false by simp [hlenEq],
                show (b0.toNat * 256 + b1.toNat != sigAlgEcdsaSecp256r1Sha256.toNat) = false by
                  simp [halgOk],
                show ((b2.toNat * 256 + b3.toNat < 8) ||
                  (b2.toNat * 256 + b3.toNat > ecdsaP256MaxDerLen)) = true by
                  unfold ecdsaP256MaxDerLen; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega,
                Bool.false_eq_true]
            by_cases hlt8 : b2.toNat * 256 + b3.toNat < 8
            · have hlt8T : slenBv.ult (8 : BitVec 64) = true := by
                simp only [BitVec.ult, hslenNat, show (8 : BitVec 64).toNat = 8 from rfl,
                  decide_eq_true_eq]; exact hlt8
              exact ⟨fun _ => hRetDec hspecOut, fun hf => absurd (hlt8T.symm.trans hf) (by decide)⟩
            · have hlt8F : slenBv.ult (8 : BitVec 64) = false := by
                simp only [BitVec.ult, hslenNat, show (8 : BitVec 64).toNat = 8 from rfl,
                  decide_eq_false_iff_not]; omega
              have hgt72T : (72 : BitVec 64).ult slenBv = true := by
                simp only [BitVec.ult, hslenNat, show (72 : BitVec 64).toNat = 72 from rfl,
                  decide_eq_true_eq]; omega
              refine ⟨fun ht => absurd (hlt8F.symm.trans ht) (by decide), fun _ => ?_⟩
              exact ⟨fun _ => hRetDec hspecOut, fun hf => absurd (hgt72T.symm.trans hf) (by decide)⟩
        · have halgT : (BitVec.setWidth 32 algBv != (1027 : BitVec 32)) = true := by
            apply bne_iff_ne.mpr; intro heq; apply halgOk
            have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_setWidth, halgNat,
              Nat.mod_eq_of_lt (by have := b0.toNat_lt; have := b1.toNat_lt; omega)] at this
            exact this
          have hspecOut : tls13VerifyCv0403 pubBs sigInBs (b0 :: b1 :: b2 :: b3 :: derBs) =
              some sslAdIllegalParameter := by
            unfold tls13VerifyCv0403 tls13VerifyCv0403WithHash
            have hnot4 : ¬((b0 :: b1 :: b2 :: b3 :: derBs).length < 4) := by omega
            simp only [hnot4, ↓reduceIte, hdecAlg, hdecLen,
              show (4 + (b2.toNat * 256 + b3.toNat) != (b0 :: b1 :: b2 :: b3 :: derBs).length) =
                false by simp [hlenEq],
              show (b0.toNat * 256 + b1.toNat != sigAlgEcdsaSecp256r1Sha256.toNat) = true by
                simp [halgOk],
              Bool.false_eq_true]
          rw [hspecOut] at hQ
          exact ⟨fun _ => hQ, fun hf => absurd (halgT.symm.trans hf) (by decide)⟩
      · have hneT : ((4 : BitVec 64) + slenBv != cvLen) = true := by
          apply bne_iff_ne.mpr; intro heq; apply hlenEq
          have := congrArg BitVec.toNat heq; rw [h4add, ← hcvL] at this; exact this
        have hspecOut : tls13VerifyCv0403 pubBs sigInBs (b0 :: b1 :: b2 :: b3 :: derBs) =
            some sslAdDecodeError := by
          unfold tls13VerifyCv0403 tls13VerifyCv0403WithHash
          have hnot4 : ¬((b0 :: b1 :: b2 :: b3 :: derBs).length < 4) := by omega
          simp only [hnot4, ↓reduceIte, hdecAlg, hdecLen,
            show (4 + (b2.toNat * 256 + b3.toNat) != (b0 :: b1 :: b2 :: b3 :: derBs).length) =
              true from bne_iff_ne.mpr hlenEq]
        rw [hspecOut] at hQ
        exact ⟨fun _ => hQ, fun hf => absurd (hneT.symm.trans hf) (by decide)⟩

#assert_std3 bssl_ecdsa_tls13_verify_cv_body_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
