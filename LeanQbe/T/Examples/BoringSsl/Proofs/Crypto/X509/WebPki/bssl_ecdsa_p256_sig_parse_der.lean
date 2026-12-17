/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `bssl_ecdsa_p256_sig_parse_der`

Proves `bssl_ecdsa_p256_sig_parse_der_wp` against `bsslEcdsaP256SigParseDerSpec ro`
(`parseEcdsaDerSigP256`, strict DER `Ecdsa-Sig-Value` decoder producing `64`-byte `r || s`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem slice_take_drop {α : Type} {bs : List α} {o1 l1 o2 l2 : Nat}
    (hfit : o2 + l2 ≤ l1) :
    (((bs.drop o1).take l1).drop o2).take l2 = (bs.drop (o1 + o2)).take l2 := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem parseDerP256Scalar32_length {bs s32 : List UInt8}
    (h : parseDerP256Scalar32 bs = some s32) : s32.length = 32 := by
  unfold parseDerP256Scalar32 at h
  split at h
  · cases h
  · dsimp only at h
    generalize hb :
      (if (decide (bs.length > 1) && (bs.getD 0 0 == 0x00)) = true then bs.drop 1 else bs) =
        body at h
    split at h
    · cases h
    · rename_i hnb
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnb
      split at h
      · injection h with hEq; subst hEq
        simp only [List.length_append, List.length_replicate]; omega
      · cases h

private theorem wpRoInd_call_der_p256_scalar {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {inPtr outPtr : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hSc : Γ.Has "asym_der_p256_scalar_to_be32" (asymDerP256ScalarToBe32Spec ro))
    (hiNe : inPtr ≠ 0#64) (hNull : webPkiNullReserved ro m)
    (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At inPtr) ⋆ region outPtr 32 ⋆ R) m)
    (hfb : WebPkiFrameBytesReadable ro m R cbs.data bs)
    (hkNone : ∀ m', parseDerP256Scalar32 bs = none →
      (Eq (cbs.At inPtr) ⋆ region outPtr 32 ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k (0#32, ())) m')
    (hkSome : ∀ s32 m', parseDerP256Scalar32 bs = some s32 → s32.length = 32 →
      (Eq (cbs.At inPtr) ⋆ Eq (s32.At outPtr) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_der_p256_scalar_to_be32"
      (Arg.var inPtr, Arg.var outPtr, ()) k) m := by
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hm :
    (R ⋆ (Eq (cbs.At inPtr) ⋆ region outPtr 32)) m)
  have hmEq : (Eq (cbs.At inPtr) ⋆ region outPtr 32 ⋆ Eq mR) m := by fperm hmSplit
  have hfbEq : WebPkiFrameBytesReadable ro m (Eq mR) cbs.data bs := by
    rcases hfb with hram | hro
    · exact Or.inl fun mr hmr => hmr ▸ hram mR hR
    · exact Or.inr hro
  let PostS : Post [i32] := fun r m' =>
    match parseDerP256Scalar32 bs with
    | none => r.1 = 0#32 ∧ (Eq (cbs.At inPtr) ⋆ region outPtr 32 ⋆ Eq mR) m'
    | some s32 => r.1 = 1#32 ∧ (Eq (cbs.At inPtr) ⋆ Eq (s32.At outPtr) ⋆ Eq mR) m'
  refine wpRoInd_call_has hSc PostS ?_ ?_
  · dsimp only [asymDerP256ScalarToBe32Spec, vals, Arg.val]
    rw [ite_eq_right hiNe]; refine ⟨hNull, cbs, Eq mR, hmEq, ?_⟩
    by_cases hl0 : cbs.len = 0#64
    · rw [ite_eq_left hl0]
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbsLen, hl0]; rfl)
      subst hnil
      dsimp only [PostS]; rw [show parseDerP256Scalar32 [] = none from rfl]
      exact ⟨rfl, hmEq⟩
    · rw [ite_eq_right hl0]; refine ⟨bs, hbsLen, hfbEq, ?_⟩
      cases hP : parseDerP256Scalar32 bs with
      | none => exact fun m' hm' => by dsimp only [PostS]; rw [hP]; exact ⟨rfl, hm'⟩
      | some s32 => exact fun m' hm' => by dsimp only [PostS]; rw [hP]; exact ⟨rfl, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostS] at hPost
    cases hP : parseDerP256Scalar32 bs with
    | none =>
      rw [hP] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ => region_same_dom)) hmEq hm'Eq
      exact hkNone m' hP (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom
    | some s32 =>
      rw [hP] at hPost; obtain ⟨rfl, hm'Eq⟩ := hPost
      have hsLen := parseDerP256Scalar32_length hP
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_eq_same_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ => bytes_region_same_dom hsLen)) hmEq hm'Eq
      exact hkSome s32 m' hP hsLen
        (by have h := sep_subst_eq_l (by fperm hm'Eq) hR; fperm h) hdom

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ecdsa_p256_sig_parse_der`. -/
public theorem bssl_ecdsa_p256_sig_parse_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hSc : Γ.Has "asym_der_p256_scalar_to_be32" (asymDerP256ScalarToBe32Spec ro)) :
    ∀ a m Q X, bsslEcdsaP256SigParseDerSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ecdsa_p256_sig_parse_der_body a m Q X := by
  rintro ⟨sigPtr, sigLen, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_ecdsa_p256_sig_parse_der_body
  dsimp only [bsslEcdsaP256SigParseDerSpec] at hspec
  by_cases hs0 : sigPtr = 0#64
  · subst hs0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hs0 ?_
  by_cases ho0 : outPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne ho0 ?_
  by_cases hlt8 : sigLen.ult 8#64 = true
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inl hlt8)))] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd (hlt8.symm.trans hf) (by decide)⟩
  have hlt8F : sigLen.ult 8#64 = false := Bool.eq_false_iff.mpr hlt8
  refine ⟨fun ht => absurd (hlt8F.symm.trans ht) (by decide), fun _ => ?_⟩
  by_cases hgt72 : (72#64 : BitVec 64).ult sigLen = true
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr hgt72)))] at hspec
    exact ⟨fun _ => hspec, fun hf => absurd (hgt72.symm.trans hf) (by decide)⟩
  have hgt72F : (72#64 : BitVec 64).ult sigLen = false := Bool.eq_false_iff.mpr hgt72
  refine ⟨fun ht => absurd (hgt72F.symm.trans ht) (by decide), fun _ => ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                       · exact hs0 h
                       · exact ho0 h
                       · exact hlt8 h
                       · exact hgt72 h)] at hspec
  obtain ⟨hNull, bs, R, hbsLen, hNoWrap, hmReg, hfb0, hMatch⟩ := hspec
  have hLenGe8 : 8 ≤ bs.length := by
    simp only [BitVec.ult, show (8#64 : BitVec 64).toNat = 8 from rfl,
      decide_eq_false_iff_not] at hlt8F; omega
  have hLenLe72 : bs.length ≤ 72 := by
    simp only [BitVec.ult, show (72#64 : BitVec 64).toNat = 72 from rfl,
      decide_eq_false_iff_not] at hgt72F; omega
  have hBoundsF : (decide (bs.length < 8) || decide (bs.length > 72)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  refine wpRoInd_sa_cbs_zero hmReg fun pOuter m1 hm1 hDisj1 hNull1 dOut hdOut => ?_
  obtain ⟨hNull1', hpOutNe⟩ := hNull1 hNull
  refine wpRoInd_sa_cbs_zero hm1 fun pSeq m2 hm2 hDisj2 hNull2 dSeq hdSeq => ?_
  obtain ⟨hNull2', hpSeqNe⟩ := hNull2 hNull1'
  refine wpRoInd_sa_cbs_zero hm2 fun pR m3 hm3 hDisj3 hNull3 dR hdR => ?_
  obtain ⟨hNull3', hpRNe⟩ := hNull3 hNull2'
  refine wpRoInd_sa_cbs_zero hm3 fun pS m4 hm4 hDisj4 hNull4 dS hdS => ?_
  obtain ⟨hNull4', hpSNe⟩ := hNull4 hNull3'
  have hUnw : ∀ (rc : BitVec 32) (P : Mem 64 → Prop) (m_out : Mem 64),
      (P ⋆ region pOuter 16 ⋆ region pSeq 16 ⋆ region pR 16 ⋆ region pS 16) m_out →
      (∀ m', P m' → Q (rc, ()) m') → dS (rc, ()) m_out := fun rc P m_out hmOut hQP =>
    hdS (rc, ()) m_out (P ⋆ region pOuter 16 ⋆ region pSeq 16 ⋆ region pR 16) (by fperm hmOut)
      fun _ h1 => hdR (rc, ()) _ (P ⋆ region pOuter 16 ⋆ region pSeq 16) (by fperm h1)
        fun _ h2 => hdSeq (rc, ()) _ (P ⋆ region pOuter 16) (by fperm h2)
          fun _ h3 => hdOut (rc, ()) _ P h3 hQP
  have hDisj4All : m.inter ro.mem = ∅ → m4.inter ro.mem = ∅ :=
    fun hd => hDisj4 (hDisj3 (hDisj2 (hDisj1 hd)))
  have hfb4 : WebPkiFrameBytesReadable ro m4 R sigPtr bs :=
    frameBytesReadable_ro_inter hfb0 hDisj4All
  refine wpRoInd_call_cbs_init hInit (by fperm hm4) fun m5 hm5 hdom5 => ?_
  have hNull5 : webPkiNullReserved ro m5 := nullReserved_of_same_dom hdom5 hNull4'
  have hfb5 : WebPkiFrameBytesReadable ro m5 R sigPtr bs :=
    frameBytesReadable_ro_inter hfb4 (mem_inter_ro_of_same_dom hdom5)
  have hTag30 : UInt8.ofBitVec ((48 : BitVec 32).setWidth 8) = 0x30 := rfl
  have hTag02 : UInt8.ofBitVec ((2 : BitVec 32).setWidth 8) = 0x02 := rfl
  have hfb5W : WebPkiFrameBytesReadable ro m5
      (region pR 16 ⋆ region pS 16 ⋆ region outPtr 64 ⋆ R) sigPtr bs :=
    frameBytesReadable_weaken_R hfb5 fun mr hmr =>
      ⟨region pR 16 ⋆ region pS 16 ⋆ region outPtr 64, by fperm hmr⟩
  refine wpRoInd_call_der24_u32_jnz
    (R := region pR 16 ⋆ region pS 16 ⋆ region outPtr 64 ⋆ R)
    hDer hpOutNe hpSeqNe hs0 hbsLen (by fperm hm5) hfb5W ?_ ?_
  · intro hNone; rw [hTag30] at hNone
    have hP : parseEcdsaDerSigP256 bs = none := by
      unfold parseEcdsaDerSigP256; rw [hBoundsF]; simp [hNone]
    rw [hP] at hMatch
    have rO := cbs_At_to_region (p := pOuter) (by fperm hm5)
    exact hUnw 0#32 (region outPtr 64 ⋆ R) m5 (by fperm rO) hMatch
  · intro seqBs rem0 m6 hSome0 _ hSum0 _ _ hm6 hdom6 _ hfbSeq6
    rw [hTag30] at hSome0
    have hNull6 : webPkiNullReserved ro m6 := nullReserved_of_same_dom hdom6 hNull5
    refine ⟨BitVec.ofNat 64 rem0.length, load_cbs_len_ro (p := pOuter) (by fperm hm6), ?_⟩
    cases rem0 with
    | cons r0 rs =>
      have hNe0 : (BitVec.ofNat 64 (r0 :: rs).length != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have h0 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (r0 :: rs).length < 2 ^ 64)] at h0
        simp at h0
      have hP : parseEcdsaDerSigP256 bs = none := by
        unfold parseEcdsaDerSigP256; rw [hBoundsF]; simp [hSome0]
      rw [hP] at hMatch
      refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      have rO := cbs_At_to_region (p := pOuter) (by fperm hm6)
      have rS := cbs_At_to_region (p := pSeq) (by fperm rO)
      exact hUnw 0#32 (region outPtr 64 ⋆ R) m6 (by fperm rS) hMatch
    | nil =>
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      let hdr0 := bs.length - (seqBs.length + ([] : List UInt8).length)
      let seqPtr := sigPtr + BitVec.ofNat 64 hdr0
      have hSeqPtrNe : seqPtr ≠ 0#64 := ptr_add_ne_zero hs0 hNoWrap (by omega)
      have hSeqNoWrap : seqPtr.toNat + seqBs.length < 2 ^ 64 := ptr_add_no_wrap hNoWrap (by omega)
      have hSeqLen : seqBs.length = (BitVec.ofNat 64 seqBs.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : seqBs.length < 2 ^ 64)]
      let cOuter : CBS :=
        ⟨sigPtr + BitVec.ofNat 64 hdr0 + BitVec.ofNat 64 seqBs.length,
          BitVec.ofNat 64 ([] : List UInt8).length⟩
      have hSeqSl : seqBs = (bs.drop hdr0).take seqBs.length :=
        (derGetTlv24_some_slice hSome0).2.2.1
      have hfbSeq6W : WebPkiFrameBytesReadable ro m6
          (region pS 16 ⋆ Eq (cOuter.At pOuter) ⋆ region outPtr 64 ⋆ R) seqPtr seqBs := by
        have hfb6R : WebPkiFrameBytesReadable ro m6 R seqPtr seqBs := by
          have hs := frameBytesReadable_slice
            (frameBytesReadable_ro_inter hfb5 (mem_inter_ro_of_same_dom hdom6))
            (off := hdr0) (len := seqBs.length) (by omega) (by omega)
          exact hSeqSl.symm ▸ hs
        exact frameBytesReadable_weaken_R hfb6R fun mr hmr =>
          ⟨region pS 16 ⋆ Eq (cOuter.At pOuter) ⋆ region outPtr 64, by fperm hmr⟩
      refine wpRoInd_call_der24_u32_jnz
        (R := region pS 16 ⋆ Eq (cOuter.At pOuter) ⋆ region outPtr 64 ⋆ R)
        hDer hpSeqNe hpRNe hSeqPtrNe hSeqLen (by fperm hm6) hfbSeq6W ?_ ?_
      · intro hNone1; rw [hTag02] at hNone1
        have hP : parseEcdsaDerSigP256 bs = none := by
          unfold parseEcdsaDerSigP256; rw [hBoundsF]; simp [hSome0, hNone1]
        rw [hP] at hMatch
        have rO := cbs_At_to_region (p := pOuter) (by fperm hm6)
        have rS := cbs_At_to_region (p := pSeq) (by fperm rO)
        exact hUnw 0#32 (region outPtr 64 ⋆ R) m6 (by fperm rS) hMatch
      · intro rBs seq1 m7 hSome1 _ hSum1 _ _ hm7 hdom7 hfbSeq1_7 hfbR7
        rw [hTag02] at hSome1
        have hNull7 : webPkiNullReserved ro m7 := nullReserved_of_same_dom hdom7 hNull6
        let hdr1 := seqBs.length - (rBs.length + seq1.length)
        let seq1Ptr := seqPtr + BitVec.ofNat 64 hdr1 + BitVec.ofNat 64 rBs.length
        have hSeq1PtrNe : seq1Ptr ≠ 0#64 := by
          have hEq : seq1Ptr = seqPtr + BitVec.ofNat 64 (hdr1 + rBs.length) := by
            simp only [seq1Ptr, BitVec.ofNat_add, BitVec.add_assoc]
          rw [hEq]; exact ptr_add_ne_zero hSeqPtrNe hSeqNoWrap (by omega)
        have hSeq1Len : seq1.length = (BitVec.ofNat 64 seq1.length).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : seq1.length < 2 ^ 64)]
        have hfb7R : WebPkiFrameBytesReadable ro m7 R sigPtr bs :=
          frameBytesReadable_ro_inter hfb5
            (mem_inter_ro_of_same_dom fun a => (hdom6 a).trans (hdom7 a))
        have hSeq1Sl : seq1 = (bs.drop (hdr0 + hdr1 + rBs.length)).take seq1.length := by
          calc seq1 = seqBs.drop (hdr1 + rBs.length) := (derGetTlv24_some_slice hSome1).2.2.2
            _ = ((bs.drop hdr0).take seqBs.length).drop (hdr1 + rBs.length) := by rw [← hSeqSl]
            _ = (bs.drop (hdr0 + (hdr1 + rBs.length))).take
                  (seqBs.length - (hdr1 + rBs.length)) := by
              rw [List.drop_take, List.drop_drop]
            _ = (bs.drop (hdr0 + hdr1 + rBs.length)).take seq1.length := by
              rw [show hdr0 + (hdr1 + rBs.length) = hdr0 + hdr1 + rBs.length by omega,
                show seqBs.length - (hdr1 + rBs.length) = seq1.length by omega]
        have hfbSeq1_7R : WebPkiFrameBytesReadable ro m7 R seq1Ptr seq1 := by
          have h1 := frameBytesReadable_slice hfb7R
            (off := hdr0 + hdr1 + rBs.length) (len := seq1.length) (by omega) (by omega)
          have hOff : sigPtr + BitVec.ofNat 64 (hdr0 + hdr1 + rBs.length) = seq1Ptr := by
            simp only [seq1Ptr, seqPtr, BitVec.ofNat_add, BitVec.add_assoc]
          rw [hOff, ← hSeq1Sl] at h1; exact h1
        let cR : CBS := ⟨seqPtr + BitVec.ofNat 64 hdr1, BitVec.ofNat 64 rBs.length⟩
        have hfbSeq1_7W : WebPkiFrameBytesReadable ro m7
            (Eq (cR.At pR) ⋆ Eq (cOuter.At pOuter) ⋆ region outPtr 64 ⋆ R) seq1Ptr seq1 :=
          frameBytesReadable_weaken_R hfbSeq1_7R fun mr hmr =>
            ⟨Eq (cR.At pR) ⋆ Eq (cOuter.At pOuter) ⋆ region outPtr 64, by fperm hmr⟩
        refine wpRoInd_call_der24_u32_jnz
          (R := Eq (cR.At pR) ⋆ Eq (cOuter.At pOuter) ⋆ region outPtr 64 ⋆ R)
          hDer hpSeqNe hpSNe hSeq1PtrNe hSeq1Len (by fperm hm7) hfbSeq1_7W ?_ ?_
        · intro hNone2; rw [hTag02] at hNone2
          have hP : parseEcdsaDerSigP256 bs = none := by
            unfold parseEcdsaDerSigP256; rw [hBoundsF]; simp [hSome0, hSome1, hNone2]
          rw [hP] at hMatch
          have rO := cbs_At_to_region (p := pOuter) (by fperm hm7)
          have rS := cbs_At_to_region (p := pSeq) (by fperm rO)
          have rR := cbs_At_to_region (p := pR) (by fperm rS)
          exact hUnw 0#32 (region outPtr 64 ⋆ R) m7 (by fperm rR) hMatch
        · intro sBs rem2 m8 hSome2 _ hSum2 _ _ hm8 hdom8 _ _
          rw [hTag02] at hSome2
          have hNull8 : webPkiNullReserved ro m8 := nullReserved_of_same_dom hdom8 hNull7
          refine ⟨BitVec.ofNat 64 rem2.length, load_cbs_len_ro (p := pSeq) (by fperm hm8), ?_⟩
          cases rem2 with
          | cons r2 rs2 =>
            have hNe0 : (BitVec.ofNat 64 (r2 :: rs2).length != 0#64) = true := by
              rw [bne_iff_ne]; intro heq
              have h0 := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : (r2 :: rs2).length < 2 ^ 64)] at h0
              simp at h0
            have hP : parseEcdsaDerSigP256 bs = none := by
              unfold parseEcdsaDerSigP256; rw [hBoundsF]; simp [hSome0, hSome1, hSome2]
            rw [hP] at hMatch
            refine ⟨fun _ => ?_, fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
            have rO := cbs_At_to_region (p := pOuter) (by fperm hm8)
            have rSeq := cbs_At_to_region (p := pSeq) (by fperm rO)
            have rR := cbs_At_to_region (p := pR) (by fperm rSeq)
            have rS := cbs_At_to_region (p := pS) (by fperm rR)
            exact hUnw 0#32 (region outPtr 64 ⋆ R) m8 (by fperm rS) hMatch
          | nil =>
            refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
            have hOutSplit : region outPtr 64 =
                (region outPtr 32 ⋆ region (outPtr + 32#64) 32) :=
              region_split (a := outPtr) (n1 := 32) (n2 := 32) (by decide)
            have hfb8R : WebPkiFrameBytesReadable ro m8 R sigPtr bs :=
              frameBytesReadable_ro_inter hfb7R (mem_inter_ro_of_same_dom hdom8)
            have hRSl : rBs = (bs.drop (hdr0 + hdr1)).take rBs.length := by
              calc rBs = (seqBs.drop hdr1).take rBs.length := (derGetTlv24_some_slice hSome1).2.2.1
                _ = (((bs.drop hdr0).take seqBs.length).drop hdr1).take rBs.length := by
                  rw [← hSeqSl]
                _ = (bs.drop (hdr0 + hdr1)).take rBs.length := slice_take_drop (by omega)
            have hfbR8R : WebPkiFrameBytesReadable ro m8 R
                (seqPtr + BitVec.ofNat 64 hdr1) rBs := by
              have h1 := frameBytesReadable_slice hfb8R
                (off := hdr0 + hdr1) (len := rBs.length) (by omega) (by omega)
              have hOff : sigPtr + BitVec.ofNat 64 (hdr0 + hdr1) =
                  seqPtr + BitVec.ofNat 64 hdr1 := by
                simp only [seqPtr, BitVec.ofNat_add, BitVec.add_assoc]
              rw [hOff, ← hRSl] at h1; exact h1
            let hdr2 := seq1.length - (sBs.length + ([] : List UInt8).length)
            have hSSl : sBs = (bs.drop (hdr0 + hdr1 + rBs.length + hdr2)).take sBs.length := by
              calc sBs = (seq1.drop hdr2).take sBs.length := (derGetTlv24_some_slice hSome2).2.2.1
                _ = (((bs.drop (hdr0 + hdr1 + rBs.length)).take seq1.length).drop hdr2).take
                      sBs.length := by rw [← hSeq1Sl]
                _ = (bs.drop (hdr0 + hdr1 + rBs.length + hdr2)).take sBs.length :=
                  slice_take_drop (by omega)
            have hfbS8R : WebPkiFrameBytesReadable ro m8 R
                (seq1Ptr + BitVec.ofNat 64 hdr2) sBs := by
              have h1 := frameBytesReadable_slice hfb8R
                (off := hdr0 + hdr1 + rBs.length + hdr2) (len := sBs.length)
                (by omega) (by omega)
              have hOff : sigPtr + BitVec.ofNat 64 (hdr0 + hdr1 + rBs.length + hdr2) =
                  seq1Ptr + BitVec.ofNat 64 hdr2 := by
                simp only [seq1Ptr, seqPtr, BitVec.ofNat_add, BitVec.add_assoc]
              rw [hOff, ← hSSl] at h1; exact h1
            have hRLen : rBs.length = (BitVec.ofNat 64 rBs.length).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rBs.length < 2 ^ 64)]
            have hSLen : sBs.length = (BitVec.ofNat 64 sBs.length).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sBs.length < 2 ^ 64)]
            have hm8S := hm8; rw [hOutSplit] at hm8S
            let cSeq2 : CBS :=
              ⟨seq1Ptr + BitVec.ofNat 64 hdr2 + BitVec.ofNat 64 sBs.length,
                BitVec.ofNat 64 ([] : List UInt8).length⟩
            let cS : CBS := ⟨seq1Ptr + BitVec.ofNat 64 hdr2, BitVec.ofNat 64 sBs.length⟩
            have hfbR8W : WebPkiFrameBytesReadable ro m8
                (region (outPtr + 32#64) 32 ⋆ Eq (cSeq2.At pSeq) ⋆ Eq (cS.At pS) ⋆
                 Eq (cOuter.At pOuter) ⋆ R) (seqPtr + BitVec.ofNat 64 hdr1) rBs :=
              frameBytesReadable_weaken_R hfbR8R fun mr hmr =>
                ⟨region (outPtr + 32#64) 32 ⋆ Eq (cSeq2.At pSeq) ⋆ Eq (cS.At pS) ⋆
                 Eq (cOuter.At pOuter), by fperm hmr⟩
            refine wpRoInd_call_der_p256_scalar
              (R := region (outPtr + 32#64) 32 ⋆ Eq (cSeq2.At pSeq) ⋆ Eq (cS.At pS) ⋆
                Eq (cOuter.At pOuter) ⋆ R)
              hSc hpRNe hNull8 hRLen (by fperm hm8S) hfbR8W ?_ ?_
            · intro m9 hRNone hm9 _
              refine wpRoInd_jnz_ne0_0 ?_
              have hP : parseEcdsaDerSigP256 bs = none := by
                unfold parseEcdsaDerSigP256; rw [hBoundsF]; simp [hSome0, hSome1, hSome2, hRNone]
              rw [hP] at hMatch
              have rO := cbs_At_to_region (p := pOuter) (by fperm hm9)
              have rSeq := cbs_At_to_region (p := pSeq) (by fperm rO)
              have rR := cbs_At_to_region (p := pR) (by fperm rSeq)
              have rS := cbs_At_to_region (p := pS) (by fperm rR)
              have hm9Join : ((region outPtr 64 ⋆ R) ⋆ region pOuter 16 ⋆ region pSeq 16 ⋆
                  region pR 16 ⋆ region pS 16) m9 := by rw [hOutSplit]; fperm rS
              exact hUnw 0#32 (region outPtr 64 ⋆ R) m9 hm9Join hMatch
            · intro r32 m9 hRSome hr32Len hm9 hdom9
              refine wpRoInd_jnz_ne0_1 ?_
              have hNull9 : webPkiNullReserved ro m9 := nullReserved_of_same_dom hdom9 hNull8
              have hfbS9R : WebPkiFrameBytesReadable ro m9 R
                  (seq1Ptr + BitVec.ofNat 64 hdr2) sBs :=
                frameBytesReadable_ro_inter hfbS8R (mem_inter_ro_of_same_dom hdom9)
              have hfbS9W : WebPkiFrameBytesReadable ro m9
                  (Eq (r32.At outPtr) ⋆ Eq (cR.At pR) ⋆ Eq (cSeq2.At pSeq) ⋆
                   Eq (cOuter.At pOuter) ⋆ R) (seq1Ptr + BitVec.ofNat 64 hdr2) sBs :=
                frameBytesReadable_weaken_R hfbS9R fun mr hmr =>
                  ⟨Eq (r32.At outPtr) ⋆ Eq (cR.At pR) ⋆ Eq (cSeq2.At pSeq) ⋆
                   Eq (cOuter.At pOuter), by fperm hmr⟩
              change wpRoInd ro Γ Ψ _ _
                (.call (as := [i64, i64]) (bs := [i32]) "asym_der_p256_scalar_to_be32"
                  (Arg.var pS, Arg.var (outPtr + BitVec.signExtend 64 (32 : BitVec 32)), ()) _) m9
              rw [show BitVec.signExtend 64 (32 : BitVec 32) = 32#64 by decide]
              refine wpRoInd_call_der_p256_scalar
                (R := Eq (r32.At outPtr) ⋆ Eq (cR.At pR) ⋆ Eq (cSeq2.At pSeq) ⋆
                  Eq (cOuter.At pOuter) ⋆ R)
                hSc hpSNe hNull9 hSLen (by fperm hm9) hfbS9W ?_ ?_
              · intro m10 hSNone hm10 _
                refine wpRoInd_jnz_ne0_0 ?_
                have hP : parseEcdsaDerSigP256 bs = none := by
                  unfold parseEcdsaDerSigP256; rw [hBoundsF]
                  simp [hSome0, hSome1, hSome2, hRSome, hSNone]
                rw [hP] at hMatch
                have rO := cbs_At_to_region (p := pOuter) (by fperm hm10)
                have rSeq := cbs_At_to_region (p := pSeq) (by fperm rO)
                have rR := cbs_At_to_region (p := pR) (by fperm rSeq)
                have rS := cbs_At_to_region (p := pS) (by fperm rR)
                have rOut1 := bytes_to_region_sep hr32Len (by fperm rS :
                  (Eq (r32.At outPtr) ⋆ _) m10)
                have hm10Join : ((region outPtr 64 ⋆ R) ⋆ region pOuter 16 ⋆ region pSeq 16 ⋆
                    region pR 16 ⋆ region pS 16) m10 := by rw [hOutSplit]; fperm rOut1
                exact hUnw 0#32 (region outPtr 64 ⋆ R) m10 hm10Join hMatch
              · intro s32 m10 hSSome hs32Len hm10 _
                refine wpRoInd_jnz_ne0_1 ?_
                have hP : parseEcdsaDerSigP256 bs = some (r32 ++ s32) := by
                  unfold parseEcdsaDerSigP256; rw [hBoundsF]
                  simp [hSome0, hSome1, hSome2, hRSome, hSSome]
                rw [hP] at hMatch
                have rO := cbs_At_to_region (p := pOuter) (by fperm hm10)
                have rSeq := cbs_At_to_region (p := pSeq) (by fperm rO)
                have rR := cbs_At_to_region (p := pR) (by fperm rSeq)
                have rS := cbs_At_to_region (p := pS) (by fperm rR)
                have hApp := Mem.At_append_sep r32 s32 outPtr (by rw [hr32Len, hs32Len]; decide)
                rw [hr32Len] at hApp
                have hm10Join : ((Eq ((r32 ++ s32).At outPtr) ⋆ R) ⋆ region pOuter 16 ⋆
                    region pSeq 16 ⋆ region pR 16 ⋆ region pS 16) m10 := by
                  rw [hApp]; fperm rS
                exact hUnw 1#32 (Eq ((r32 ++ s32).At outPtr) ⋆ R) m10 hm10Join hMatch

#assert_std3 bssl_ecdsa_p256_sig_parse_der_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
