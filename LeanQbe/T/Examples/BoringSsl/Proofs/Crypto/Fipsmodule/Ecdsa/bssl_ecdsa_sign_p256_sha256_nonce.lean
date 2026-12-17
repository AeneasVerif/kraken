/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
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
# FrameCalc WP Proof for `bssl_ecdsa_sign_p256_sha256_nonce`

Proves `bssl_ecdsa_sign_p256_sha256_nonce_wp` against `bsslEcdsaSignP256Sha256NonceSpec ro`,
refining `Spec.ecdsaP256SignSha256Nonce` via `ecdsa_sha256_one_shot`,
`bssl_ecdsa_sign_p256_fixed_nonce`, `bssl_ecdsa_sig_der_encode`, and `bssl_memzero_u8`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem der_encode_len_le_72 {rs64 der : List UInt8}
    (h : ecdsaDerEncodeSig rs64 = some der) : der.length ≤ 72 := by
  have hdec := ecdsaDerDecodeSig_encode h
  unfold ecdsaDerDecodeSig at hdec
  split at hdec
  · simp at hdec
  · rename_i hlen
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlen
    unfold ecdsaP256MaxDerLen at hlen
    omega

private theorem sign_fixed_length_64 {priv dig nonce rs64 : List UInt8}
    (h : ecdsaP256SignFixedWithNonce priv dig nonce = some rs64) : rs64.length = 64 := by
  unfold ecdsaP256SignFixedWithNonce at h
  repeat (first | split at h | dsimp only at h) <;> try (simp at h; done)
  simp only [Option.some.injEq] at h; subst h
  simp [ecdsaNatToBe32_length]

private theorem stackalloc_nonnull_of_res {ro : RoState} {m mA : Mem 64} {p : BitVec 64}
    {n : Nat} (hn : 0 < n) (hres : ecdsaNullReserved ro m)
    (hmA : (region p n ⋆ Eq m) mA) (hdisjA : mA.inter ro.mem = ∅) : p ≠ 0#64 := by
  intro hp0; subst hp0
  obtain ⟨bs, hlen, hAt⟩ := sep_region_to_bytes hmA
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hAt
  subst hmr
  have h0in : (0#64 : BitVec 64) ∈ ml := by
    rw [← hml]; exact (mem_At_iff bs 0#64 0#64).mpr ⟨0, by omega, by simp⟩
  rcases hres with h0m | h0ro
  · have hnone : (ml.inter m)[0#64]? = none := by rw [hd]; simp
    simp [Std.ExtHashMap.getElem?_inter, h0m] at hnone; exact hnone h0in
  · have h0A : (0#64 : BitVec 64) ∈ mA := by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h0in
    have hnone : (mA.inter ro.mem)[0#64]? = none := by rw [hdisjA]; simp
    simp [Std.ExtHashMap.getElem?_inter, h0ro] at hnone; exact hnone h0A

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_sign_p256_sha256_nonce`. -/
public theorem bssl_ecdsa_sign_p256_sha256_nonce_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha : Γ.Has "ecdsa_sha256_one_shot" ecdsaSha256OneShotSpec)
    (hSign : Γ.Has "bssl_ecdsa_sign_p256_fixed_nonce" (bsslEcdsaSignP256FixedNonceSpec ro))
    (hEnc : Γ.Has "bssl_ecdsa_sig_der_encode" bsslEcdsaSigDerEncodeSpec)
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslEcdsaSignP256Sha256NonceSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_sign_p256_sha256_nonce_body a m Q X := by
  rintro ⟨privPtr, msgPtr, msgLen, noncePtr, outDerPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  unfold bsslEcdsaSignP256Sha256NonceSpec at hspec
  dsimp only at hspec
  unfold Func.wpRoInd bssl_ecdsa_sign_p256_sha256_nonce_body
  by_cases hol0 : outLenPtr = 0#64
  · rw [ite_eq_left hol0] at hspec; subst hol0
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    intro ⟨J, ⟨⟩⟩ hJ
    refine ⟨fun ht => absurd ht (by decide), fun _ => hJ.1 () m ?_⟩
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    by_cases hp0 : privPtr = 0#64
    · subst hp0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
    · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
      by_cases hn0 : noncePtr = 0#64
      · subst hn0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hn0, fun _ => ?_⟩
        by_cases hd0 : outDerPtr = 0#64
        · subst hd0; exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
        · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hd0, fun _ => ?_⟩
          exact ⟨fun _ => hspec, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right hol0] at hspec
    have holNe : (outLenPtr != (0 : BitVec 64)) = true := bne_iff_ne.mpr hol0
    by_cases hBad : privPtr = 0#64 ∨ noncePtr = 0#64 ∨ outDerPtr = 0#64 ∨
        (msgLen ≠ 0#64 ∧ msgPtr = 0#64)
    · rw [ite_eq_left hBad] at hspec
      obtain ⟨R, hm0, hQ⟩ := hspec
      obtain ⟨vL0, hmL0⟩ := region_to_cell64 hm0
      obtain ⟨hstL, hm1⟩ := store_cell64 0#64 hmL0
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      intro ⟨J, ⟨⟩⟩ hJ
      refine ⟨fun _ => ⟨hstL, hJ.1 () _ ?_⟩, fun hf => absurd (holNe.symm.trans hf) (by decide)⟩
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      have hQ1 := hQ _ hm1
      by_cases hp0 : privPtr = 0#64
      · subst hp0; exact ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩
      · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hp0, fun _ => ?_⟩
        by_cases hn0 : noncePtr = 0#64
        · subst hn0; exact ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩
        · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hn0, fun _ => ?_⟩
          by_cases hd0 : outDerPtr = 0#64
          · subst hd0; exact ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩
          · refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hd0, fun _ => ?_⟩
            refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hol0, fun _ => ?_⟩
            have ⟨hml, hmp⟩ : msgLen ≠ 0#64 ∧ msgPtr = 0#64 := by
              rcases hBad with h | h | h | h
              · exact absurd h hp0
              · exact absurd h hn0
              · exact absurd h hd0
              · exact h
            subst hmp
            have hpos : (0#64 : BitVec 64).ult msgLen = true := by
              simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
              exact Nat.pos_of_ne_zero fun hz => hml (BitVec.eq_of_toNat_eq hz)
            intro ⟨J2, ⟨⟩⟩ hJ2
            exact ⟨fun _ => ⟨fun _ => hQ1, fun hf => absurd hf (by decide)⟩,
              fun hf => absurd (hpos.symm.trans hf) (by decide)⟩
    · rw [ite_eq_right hBad] at hspec
      obtain ⟨hRo, hdisj, hres, privBs, msgBs, nonceBs, R, hprivL, hmsgL, hnonceL, hbits,
        hm0, hprivR, hmsgR, hnonceR, hQ⟩ := hspec
      have hpNe : privPtr ≠ 0#64 := fun h => hBad (Or.inl h)
      have hnNe : noncePtr ≠ 0#64 := fun h => hBad (Or.inr (Or.inl h))
      have hdNe : outDerPtr ≠ 0#64 := fun h => hBad (Or.inr (Or.inr (Or.inl h)))
      have hmOk : msgLen = 0#64 ∨ msgPtr ≠ 0#64 := by
        by_cases h0 : msgLen = 0#64
        · exact Or.inl h0
        · exact Or.inr fun h => hBad (Or.inr (Or.inr (Or.inr ⟨h0, h⟩)))
      obtain ⟨vL0, hmL0⟩ := region_to_cell64 (by fperm hm0 :
        (region outLenPtr 8 ⋆ (region outDerPtr 72 ⋆ R)) m)
      obtain ⟨hstL, hm1⟩ := store_cell64 0#64 hmL0
      let m1 := storeMem m i64 outLenPtr 0#64
      have hdisj1 : m1.inter ro.mem = ∅ := storeMem_inter_eq_empty_of_disjoint hdisj hstL
      have hres1 : ecdsaNullReserved ro m1 := by
        rcases hres with h0m | h0ro
        · left
          obtain ⟨mR0, hmR0, _⟩ := sep_exists_split (by fperm hmL0 :
            ((region outDerPtr 72 ⋆ R) ⋆ cell64 outLenPtr vL0) m)
          have h1 := store_cell64 0#64 (by fperm hmR0 : (cell64 outLenPtr vL0 ⋆ Eq mR0) m)
          obtain ⟨a1, b1, hua1, _, ha1, hb1⟩ := sep_iff.mp (array64_to_bytes_sep (xs := [vL0])
            (by show 8 * 1 ≤ 2 ^ 64; decide)
            (by simp [array64]; fperm hmR0 : (array64 outLenPtr [vL0] ⋆ Eq mR0) m))
          obtain ⟨a2, b2, hua2, _, ha2, hb2⟩ := sep_iff.mp (array64_to_bytes_sep (xs := [0#64])
            (by show 8 * 1 ≤ 2 ^ 64; decide)
            (by simp [array64]; fperm h1.2 : (array64 outLenPtr [0#64] ⋆ Eq mR0) m1))
          rw [← hua1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at h0m
          rw [← hua2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          rcases h0m with ha | hb
          · left; rw [← ha1] at ha; rw [← ha2]
            obtain ⟨j, hj, hjEq⟩ := (mem_At_iff _ _ _).mp ha
            exact (mem_At_iff _ _ _).mpr ⟨j, by simp [bytes64_length] at hj ⊢; omega, hjEq⟩
          · exact Or.inr (by rw [← hb2, hb1]; exact hb)
        · exact Or.inr h0ro
      have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      intro ⟨J, ⟨⟩⟩ hJ
      refine ⟨fun _ => ⟨hstL, hJ.1 () m1 ?_⟩, fun hf => absurd (holNe.symm.trans hf) (by decide)⟩
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64]
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hpNe, fun _ => ?_⟩
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hnNe, fun _ => ?_⟩
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hdNe, fun _ => ?_⟩
      refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hol0, fun _ => ?_⟩
      intro ⟨J2, ⟨⟩⟩ hJ2
      have hAfterGuard : J2 () m1 := by
        apply hJ2.1
        refine wpRoInd_sa_z1 32 3 (H := Eq m1) rfl hdisj1
          fun pDig m2 hm2 hd2 doneD hdoneD => ?_
        have hpDigNe : pDig ≠ 0#64 := stackalloc_nonnull_of_res (by decide) hres1 hm2 hd2
        have hres2 : ecdsaNullReserved ro m2 := by
          rcases hres1 with h0m | h0ro
          · obtain ⟨_, _, hu, _, _, hmr⟩ := sep_iff.mp hm2
            left; rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
            exact Or.inr (hmr ▸ h0m)
          · exact Or.inr h0ro
        refine wpRoInd_sa_z1 64 7 (H := Eq m2) rfl hd2
          fun pRs m3 hm3 hd3 doneR hdoneR => ?_
        have hpRsNe : pRs ≠ 0#64 := stackalloc_nonnull_of_res (by decide) hres2 hm3 hd3
        let X2 : XPost := fun g cs xs mo => ((X g cs xs ⋆ region pDig 32) ⋆ region pRs 64) mo
        have hm3Unp : (region pRs 64 ⋆ region pDig 32 ⋆ cell64 outLenPtr 0#64 ⋆
            region outDerPtr 72 ⋆ R) m3 := by
          have h1 := sep_subst_eq_l (by fperm hm3 : (Eq m2 ⋆ region pRs 64) m3) hm2
          have h2 := sep_subst_eq_l (by fperm h1 : (Eq m1 ⋆ (region pDig 32 ⋆
            region pRs 64)) m3) hm1
          fperm h2
        -- 1. `ecdsa_sha256_one_shot(pDig, msgPtr, msgLen)`
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        simp only [hse0, BitVec.add_zero]
        obtain ⟨mR3, hm3Eq, hmR3⟩ := sep_exists_split (by fperm hm3Unp :
          ((region pRs 64 ⋆ cell64 outLenPtr 0#64 ⋆ region outDerPtr 72 ⋆ R) ⋆
            region pDig 32) m3)
        obtain ⟨bsD0, hbsD0L, hm3At⟩ := sep_region_to_bytes (by fperm hm3Eq :
          (region pDig 32 ⋆ Eq mR3) m3)
        let digBs := Sha256.sha256Digest msgBs
        have hdigL : digBs.length = 32 := rfl
        have hmsgR3 : msgLen ≠ 0#64 → EcdsaRamReadable m3 msgPtr msgBs := fun hne => by
          obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hm3Unp :
            (R ⋆ (region pRs 64 ⋆ region pDig 32 ⋆ cell64 outLenPtr 0#64 ⋆ region outDerPtr 72)) m3)
          obtain ⟨Rm, hRm⟩ := hmsgR hne mR hmRP
          exact ⟨Rm ⋆ _, by have h := sep_subst_eq_l hmREq hRm; fperm h⟩
        refine ⟨fun _ m4 => (Eq (digBs.At pDig) ⋆ region pRs 64 ⋆ cell64 outLenPtr 0#64 ⋆
            region outDerPtr 72 ⋆ R) m4 ∧ m4.inter ro.mem = ∅, X2,
          hSha _ _ _ _ ⟨msgBs, Eq mR3, hmsgL, hbits, by fperm hm3Eq, hmsgR3, fun m4 hm4 => ⟨by
            have h := sep_subst_eq_l (by fperm hm4 : (Eq mR3 ⋆ Eq (digBs.At pDig)) m4) hmR3
            fperm h,
            sep_inter_empty_replace (by rw [hbsD0L, hdigL]) hd3 hm3At hm4⟩⟩,
          fun ⟨⟩ m4 ⟨hm4, hd4⟩ => ?_, fun _ _ _ _ hx => hx⟩
        -- 2. `bssl_ecdsa_sign_p256_fixed_nonce(privPtr, pDig, noncePtr, pRs)`
        have hpriv4 : EcdsaRamReadable m4 privPtr privBs := by
          obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hm4 :
            (R ⋆ (Eq (digBs.At pDig) ⋆ region pRs 64 ⋆ cell64 outLenPtr 0#64 ⋆
              region outDerPtr 72)) m4)
          obtain ⟨Rp, hRp⟩ := hprivR mR hmRP
          exact ⟨Rp ⋆ _, by have h := sep_subst_eq_l hmREq hRp; fperm h⟩
        have hnonce4 : EcdsaRamReadable m4 noncePtr nonceBs := by
          obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hm4 :
            (R ⋆ (Eq (digBs.At pDig) ⋆ region pRs 64 ⋆ cell64 outLenPtr 0#64 ⋆
              region outDerPtr 72)) m4)
          obtain ⟨Rn, hRn⟩ := hnonceR mR hmRP
          exact ⟨Rn ⋆ _, by have h := sep_subst_eq_l hmREq hRn; fperm h⟩
        have hdig4 : EcdsaRamReadable m4 pDig digBs := ⟨_, by fperm hm4⟩
        let signRes := ecdsaP256SignFixedWithNonce privBs digBs nonceBs
        have hSignPre : bsslEcdsaSignP256FixedNonceSpec ro (privPtr, pDig, noncePtr, pRs, ()) m4
            (fun r m5 => match signRes with
              | some rs64 => r.1 = 1#32 ∧
                  (Eq (rs64.At pRs) ⋆ Eq (digBs.At pDig) ⋆ cell64 outLenPtr 0#64 ⋆
                    region outDerPtr 72 ⋆ R) m5
              | none => r.1 = 0#32 ∧
                  (Eq ((List.replicate 64 (0 : UInt8)).At pRs) ⋆ Eq (digBs.At pDig) ⋆
                    cell64 outLenPtr 0#64 ⋆ region outDerPtr 72 ⋆ R) m5) X2 := by
          unfold bsslEcdsaSignP256FixedNonceSpec; dsimp only
          rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                               · exact hpNe h
                               · exact hpDigNe h
                               · exact hnNe h
                               · exact hpRsNe h)]
          refine ⟨hRo, hd4, privBs, digBs, nonceBs,
            Eq (digBs.At pDig) ⋆ cell64 outLenPtr 0#64 ⋆ region outDerPtr 72 ⋆ R,
            hprivL, hdigL, hnonceL, by fperm hm4, hpriv4, hdig4, hnonce4, ?_⟩
          cases hsr : signRes with
          | some rs64 =>
            dsimp only [signRes] at hsr; rw [hsr]
            exact fun m5 hm5 => ⟨rfl, by fperm hm5⟩
          | none =>
            dsimp only [signRes] at hsr; rw [hsr]
            exact fun m5 hm5 => ⟨rfl, by fperm hm5⟩
        refine ⟨_, _, hSign _ _ _ _ hSignPre, fun ⟨ok, ⟨⟩⟩ m5 hm5 => ?_, fun _ _ _ _ hx => hx⟩
        -- 3. `if (ok == 1) { enc_ok = bssl_ecdsa_sig_der_encode(&rs64[0], out_der, 72,
        -- out_der_len); }`
        intro ⟨J3, ⟨⟩⟩ hJ3
        -- Shared cleanup `bssl_memzero_u8(&digest[0], 32); bssl_memzero_u8(&rs64[0], 64); return
        -- enc_ok;`
        have hClean : ∀ (encOk : BitVec 32) (P_out : Mem 64 → Prop) (m6 : Mem 64),
            (region pDig 32 ⋆ region pRs 64 ⋆ P_out) m6 →
            (∀ m_fin, P_out m_fin → Q (encOk, ()) m_fin) →
            J3 (encOk, ()) m6 := by
          intro encOk P_out m6 hm6 hq6
          apply hJ3.1
          dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          simp only [hse0, BitVec.add_zero]
          refine ⟨fun _ m7 => (Eq ((List.replicate 32 (0 : UInt8)).At pDig) ⋆
              (region pRs 64 ⋆ P_out)) m7, X2,
            hMz _ _ _ _ ⟨region pRs 64 ⋆ P_out, by fperm hm6, fun _ h => h⟩,
            fun ⟨⟩ m7 hm7 => ?_, fun _ _ _ _ hx => hx⟩
          dsimp only at hm7
          refine ⟨fun _ m8 => (Eq ((List.replicate 64 (0 : UInt8)).At pRs) ⋆
              (Eq ((List.replicate 32 (0 : UInt8)).At pDig) ⋆ P_out)) m8, X2,
            hMz _ _ _ _ ⟨Eq ((List.replicate 32 (0 : UInt8)).At pDig) ⋆ P_out,
              by fperm hm7, fun _ h => h⟩,
            fun ⟨⟩ m8 hm8 => ?_, fun _ _ _ _ hx => hx⟩
          dsimp only at hm8
          have hregR : ((P_out ⋆ region pDig 32) ⋆ region pRs 64) m8 := by
            have h1 := eq_At_to_region_sep (bs := List.replicate 64 0) (n := 64) (by decide) hm8
            have h2 := eq_At_to_region_sep (bs := List.replicate 32 0) (n := 32) (by decide)
              (by fperm h1 : (Eq ((List.replicate 32 (0 : UInt8)).At pDig) ⋆ _) m8)
            fperm h2
          exact hdoneR (encOk, ()) m8 (P_out ⋆ region pDig 32) hregR fun m9 hm9 =>
            hdoneD (encOk, ()) m9 P_out hm9 hq6
        cases hsr : signRes with
        | none =>
          rw [hsr] at hm5
          rcases hm5 with ⟨rfl, hm5⟩
          dsimp only [signRes] at hsr
          have hspecN : ecdsaP256SignSha256Nonce privBs msgBs nonceBs = none := by
            simp [ecdsaP256SignSha256Nonce, ecdsaP256SignDerNonceWithHash, digBs, hsr]
          rw [hspecN] at hQ
          refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
          have hreg5 : (region pDig 32 ⋆ region pRs 64 ⋆
              (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R)) m5 := by
            have h1 := eq_At_to_region_sep (bs := List.replicate 64 0) (n := 64) (by decide)
              (by fperm hm5 : (Eq ((List.replicate 64 (0 : UInt8)).At pRs) ⋆ _) m5)
            have h2 := eq_At_to_region_sep (n := 32) hdigL (by fperm h1 : (Eq (digBs.At pDig) ⋆
              _) m5)
            fperm h2
          exact hClean 0#32 _ m5 hreg5 hQ
        | some rs64 =>
          rw [hsr] at hm5
          rcases hm5 with ⟨rfl, hm5⟩
          dsimp only [signRes] at hsr
          have h64 : rs64.length = 64 := sign_fixed_length_64 hsr
          refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
          have hm5Enc : (region outDerPtr 72 ⋆ region outLenPtr 8 ⋆
              (Eq (rs64.At pRs) ⋆ Eq (digBs.At pDig) ⋆ R)) m5 := by
            have h1 := sep_mono (fun _ h => cell_to_region (b := 8)
              (by simpa only [cell64_eq_cell] using h))
              (by fperm hm5 : (cell64 outLenPtr 0#64 ⋆ _) m5)
            fperm h1
          have hEncPre : bsslEcdsaSigDerEncodeSpec (pRs, outDerPtr, 72#64, outLenPtr, ()) m5
              (fun r m6 => match ecdsaDerEncodeSig rs64 with
                | none => r.1 = 0#32 ∧ (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆
                    (Eq (rs64.At pRs) ⋆ Eq (digBs.At pDig) ⋆ R)) m6
                | some derBs => r.1 = 1#32 ∧
                    (Eq (derBs.At outDerPtr) ⋆
                      region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                      cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆
                      (Eq (rs64.At pRs) ⋆ Eq (digBs.At pDig) ⋆ R)) m6) X2 := by
            unfold bsslEcdsaSigDerEncodeSpec; dsimp only
            rw [ite_eq_right hol0,
              ite_eq_right (by intro h; rcases h with h | h; exact hpRsNe h; exact hdNe h)]
            refine ⟨rs64, Eq (rs64.At pRs) ⋆ Eq (digBs.At pDig) ⋆ R, h64, hm5Enc,
              fun mr hmr => ⟨Eq (digBs.At pDig) ⋆ R, by fperm hmr⟩, ?_⟩
            cases henc : ecdsaDerEncodeSig rs64 with
            | none => exact fun m6 hm6 => ⟨rfl, hm6⟩
            | some derBs =>
              dsimp only
              have hle72 : derBs.length ≤ 72 := der_encode_len_le_72 henc
              rw [show (72#64 : BitVec 64).toNat = 72 from rfl, ite_eq_left hle72]
              exact fun m6 hm6 => ⟨rfl, hm6⟩
          refine ⟨_, _, hEnc _ _ _ _ hEncPre, fun ⟨rc, ⟨⟩⟩ m6 hm6 => ?_, fun _ _ _ _ hx => hx⟩
          cases henc : ecdsaDerEncodeSig rs64 with
          | none =>
            rw [henc] at hm6; rcases hm6 with ⟨rfl, hm6⟩
            have hspecN : ecdsaP256SignSha256Nonce privBs msgBs nonceBs = none := by
              simp [ecdsaP256SignSha256Nonce, ecdsaP256SignDerNonceWithHash, digBs, hsr, henc]
            rw [hspecN] at hQ
            have hreg6 : (region pDig 32 ⋆ region pRs 64 ⋆
                (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R)) m6 := by
              have h1 := eq_At_to_region_sep h64 (by fperm hm6 : (Eq (rs64.At pRs) ⋆ _) m6)
              have h2 := eq_At_to_region_sep hdigL (by fperm h1 : (Eq (digBs.At pDig) ⋆ _) m6)
              fperm h2
            exact hClean 0#32 _ m6 hreg6 hQ
          | some derBs =>
            rw [henc] at hm6; rcases hm6 with ⟨rfl, hm6⟩
            have hspecS : ecdsaP256SignSha256Nonce privBs msgBs nonceBs = some derBs := by
              simp [ecdsaP256SignSha256Nonce, ecdsaP256SignDerNonceWithHash, digBs, hsr, henc]
            rw [hspecS] at hQ
            have hreg6 : (region pDig 32 ⋆ region pRs 64 ⋆
                (Eq (derBs.At outDerPtr) ⋆
                  region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R)) m6 := by
              have h1 := eq_At_to_region_sep h64 (by fperm hm6 : (Eq (rs64.At pRs) ⋆ _) m6)
              have h2 := eq_At_to_region_sep hdigL (by fperm h1 : (Eq (digBs.At pDig) ⋆ _) m6)
              fperm h2
            exact hClean 1#32 _ m6 hreg6 hQ
      rcases hmOk with h0 | hmpNe
      · subst h0; exact ⟨fun ht => absurd ht (by decide), fun _ => hAfterGuard⟩
      · by_cases h0 : msgLen = 0#64
        · subst h0; exact ⟨fun ht => absurd ht (by decide), fun _ => hAfterGuard⟩
        · have hpos : (0#64 : BitVec 64).ult msgLen = true := by
            simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
            exact Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
          exact ⟨fun _ => ⟨fun ht => absurd (beq_iff_eq.mp ht) hmpNe, fun _ => hAfterGuard⟩,
            fun hf => absurd (hpos.symm.trans hf) (by decide)⟩

#assert_std3 bssl_ecdsa_sign_p256_sha256_nonce_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
