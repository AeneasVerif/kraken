/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_rsa_pss_verify_hash`

Proves `bssl_rsa_pss_verify_hash_wp` against `bsslRsaPssVerifyHashSpec ro`: composes
`bssl_rsa_verify_raw` and `bssl_rsa_verify_pkcs1_pss_mgf1` over stack `u8 em[512]`,
refining end-to-end `Ref.RsaPss.rsaPssVerifyHash`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

private theorem stack_ptr_ne_zero {ro : RoState} {m m1 : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hres : rsaNullReserved ro m)
    (hlen : 0 < bs.length) (hall : (Eq m ⋆ bytes p bs) m1)
    (h1disj : m1.inter ro.mem = ∅) : p ≠ 0#64 := by
  intro hp0; subst hp0
  rw [bytes_eq_eq_At] at hall
  rcases sep_iff.mp hall with ⟨mL, mR, hu, hd, rfl, hR⟩
  have hmemR : (0#64 : BitVec 64) ∈ mR := by
    rw [← hR, mem_At_iff]; exact ⟨0, hlen, by simp⟩
  rcases hres with h0m | h0ro
  · have hinter : (0#64 : BitVec 64) ∈ m.inter mR := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0m, hmemR⟩
    rw [hd] at hinter; exact absurd hinter (by simp)
  · have hmem1 : (0#64 : BitVec 64) ∈ m1 := by
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hmemR
    have hinter : (0#64 : BitVec 64) ∈ m1.inter ro.mem := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmem1, h0ro⟩
    rw [h1disj] at hinter; exact absurd hinter (by simp)

private theorem mem_inter_empty_of_union {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) : (m1.union m2).inter r = ∅ := by
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.getElem?_empty]
  cases hk : ((m1.union m2).inter r)[k]? with
  | none => rfl
  | some _ =>
    have hm := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at hm
    rcases hm with ⟨h1m | h2m, hkr⟩
    · have hi : k ∈ m1.inter r := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1m, hkr⟩
      rw [h1] at hi; exact absurd hi (by simp)
    · have hi : k ∈ m2.inter r := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h2m, hkr⟩
      rw [h2] at hi; exact absurd hi (by simp)

private theorem rsaVerifyRaw_em_length {pub : RsaPubKey} {sig em : List UInt8}
    (h : rsaVerifyRaw pub sig = some em) : em.length = (pub.nBits + 7) / 8 := by
  unfold rsaVerifyRaw at h
  by_cases h1 : (!rsaPubKeyValid pub) = true
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : (sig.length != (pub.nBits + 7) / 8) = true
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : os2ip sig ≥ pub.n
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  cases Option.some.inj h; simp [i2osp]

private theorem rsaPubKeyStructValid_bits_bounds {nLimbs : List (BitVec 64)} {e : BitVec 64}
    {nBits nLimbsCnt : BitVec 32} (h : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = true) :
    rsaMinBits ≤ nBits.toNat ∧ nBits.toNat ≤ rsaMaxBits := by
  unfold rsaPubKeyStructValid at h
  by_cases h1 : (decide (nBits.toNat < rsaMinBits) || decide (nBits.toNat > rsaMaxBits)) = true
  · simp [h1] at h
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    exact ⟨Nat.le_of_not_lt h1.1, Nat.le_of_not_lt h1.2⟩

private theorem bytesReadable_of_sep_eq {ro : RoState} {m m2 : Mem 64} {P : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hsep : (P ⋆ Eq m) m2) (hdisj2 : m2.inter ro.mem = ∅)
    (hr : BytesReadable ro m p bs) : BytesReadable ro m2 p bs := by
  rcases hr with ⟨Rs, hRs⟩ | ⟨_, hroS⟩
  · left
    rcases sep_iff.mp hsep with ⟨mL, mR, hu, hd, _, rfl⟩
    have h1 : (Eq mL ⋆ (Eq (bs.At p) ⋆ Rs)) m2 := sep_iff.mpr ⟨mL, m, hu, hd, rfl, hRs⟩
    exact ⟨Rs ⋆ Eq mL, by fperm h1⟩
  · exact Or.inr ⟨hdisj2, hroS⟩

private theorem rsaNullReserved_of_sep_eq {ro : RoState} {m m2 : Mem 64} {P : Mem 64 → Prop}
    (hsep : (P ⋆ Eq m) m2) (hres : rsaNullReserved ro m) : rsaNullReserved ro m2 := by
  rcases hres with h0m | h0ro
  · left
    rcases sep_iff.mp hsep with ⟨mL, mR, hu, _, _, rfl⟩
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr h0m
  · exact Or.inr h0ro

private theorem frame_read_of_eq_sep {P1 P2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P1 ⋆ P2) m) {p : BitVec 64} {bs : List UInt8}
    (hr : DigestFrameBytesReadable P2 p bs) :
    DigestFrameBytesReadable (Eq m) p bs := by
  intro mr hmr; subst hmr
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, _, h2⟩
  obtain ⟨R', hR'⟩ := hr m2 h2
  have h1 : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR'⟩
  exact ⟨R' ⋆ Eq m1, by fperm h1⟩

private theorem sep_eq_m_reclaim_em {p : BitVec 64} {em : List UInt8} {m m3 : Mem 64}
    (hlen : em.length ≤ 512)
    (hm3 : (Eq (em.At p) ⋆ region (p + BitVec.ofNat 64 em.length) (512 - em.length) ⋆ Eq m) m3) :
    (Eq m ⋆ region p 512) m3 := by
  have h1 := eq_At_to_region_sep (p := p) (bs := em) (n := em.length) rfl (by fperm hm3)
  have h2 : (region p 512 ⋆ Eq m) m3 := by
    rw [show (512 : Nat) = em.length + (512 - em.length) by omega,
      region_split (a := p) (n1 := em.length) (n2 := 512 - em.length) (by omega)]
    fperm h1
  fperm h2

/-- FrameCalc V2.9 WP proof for `bssl_rsa_pss_verify_hash`. -/
public theorem bssl_rsa_pss_verify_hash_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRaw : Γ.Has "bssl_rsa_verify_raw" (bsslRsaVerifyRawSpec ro))
    (hPss : Γ.Has "bssl_rsa_verify_pkcs1_pss_mgf1" (bsslRsaVerifyPkcs1PssMgf1Spec ro)) :
    ∀ a m Q X, bsslRsaPssVerifyHashSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_pss_verify_hash_body a m Q X := by
  rintro ⟨pubPtr, hashId, mHashPtr, mHashLen, sigPtr, sigLen, ⟨⟩⟩ m Q X
    ⟨hRo, hDisj, hNull, hspec⟩
  unfold Func.wpRoInd bssl_rsa_pss_verify_hash_body
  by_cases hptr0 : pubPtr = 0#64 ∨ mHashPtr = 0#64 ∨ sigPtr = 0#64
  · rw [ite_eq_left hptr0] at hspec
    rcases hptr0 with rfl | rfl | rfl
    · sym => fsteps_nogrp
    · by_cases hp : pubPtr = 0#64
      · subst hp; sym => fsteps_nogrp
      · sym => fsteps_nogrp
    · by_cases hp : pubPtr = 0#64
      · subst hp; sym => fsteps_nogrp
      · by_cases hm0 : mHashPtr = 0#64
        · subst hm0; sym => fsteps_nogrp
        · sym => fsteps_nogrp
  · rw [ite_eq_right hptr0] at hspec
    have hpubNe : pubPtr ≠ 0#64 := fun h => hptr0 (Or.inl h)
    have hmhNe : mHashPtr ≠ 0#64 := fun h => hptr0 (Or.inr (Or.inl h))
    have hsigNe : sigPtr ≠ 0#64 := fun h => hptr0 (Or.inr (Or.inr h))
    obtain ⟨nLimbs, e, nBits, nLimbsCnt, mHashBs, sigBs, R, hnL, hmhL, hsigL,
      hm, hmhRead, hsigRead, hBody⟩ := hspec
    sym => fsteps_nogrp; tactic =>
      rename_i emPtr emBs _ hemL hdisjEm m1 hm1 _ _
      have hdisj1 : m1.inter ro.mem = ∅ := by
        have hm1' := hm1; rw [bytes_eq_eq_At] at hm1'
        rcases sep_iff.mp hm1' with ⟨mL, mR, hu, _, rfl, hR⟩
        rw [← hu, ← hR]; exact mem_inter_empty_of_union hDisj hdisjEm
      have hemNe : emPtr ≠ 0#64 := stack_ptr_ne_zero hNull (by omega) hm1 hdisj1
      have hm1Eq : (Eq (emBs.At emPtr) ⋆ Eq m) m1 := by
        rw [bytes_eq_eq_At] at hm1; fperm hm1
      refine wpRoInd_zero_init_loop (by decide) hemL hm1Eq fun m2 hm2 hdisj2fn => ?_
      have hdisj2 : m2.inter ro.mem = ∅ := hdisj2fn hdisj1
      have hm2r : (region emPtr 512 ⋆ Eq m) m2 :=
        eq_At_to_region_sep (bs := List.replicate 512 0) (n := 512) List.length_replicate hm2
      have hNull2 : rsaNullReserved ro m2 := rsaNullReserved_of_sep_eq hm2r hNull
      have hsigRead2 : BytesReadable ro m2 sigPtr sigBs :=
        bytesReadable_of_sep_eq hm2r hdisj2 hsigRead
      have hpubFrame : ∀ mr, Eq m mr →
          ∃ R', (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ R') mr :=
        fun _ hmr => ⟨R, hmr ▸ hm⟩
      let valid := rsaPubKeyStructValid nLimbs e nBits nLimbsCnt
      let pub := rsaPubKeyOfStruct nLimbs e nBits
      have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
      have h512 : (512 : BitVec 64).toNat = 512 := rfl
      sym => fsteps_nogrp; tactic =>
        cases hvalid : valid with
        | false =>
          refine rsa_wpRoInd_call_has hRaw (fun r m3 => r.1 = 0#32 ∧ m3 = m2)
            (by
              dsimp only [bsslRsaVerifyRawSpec, vals, Arg.val]
              rw [hsext0, BitVec.add_zero, h512]
              have hneAll : ¬ (pubPtr = 0#64 ∨ emPtr = 0#64 ∨ sigPtr = 0#64) := by
                intro h; rcases h with h | h | h; exact hpubNe h; exact hemNe h; exact hsigNe h
              rw [ite_eq_right hneAll]
              refine ⟨nLimbs, e, nBits, nLimbsCnt, sigBs, Eq m, hnL, hsigL, hNull2, hm2r,
                hpubFrame, hsigRead2, ?_⟩
              have hvF : (!rsaPubKeyStructValid nLimbs e nBits nLimbsCnt ||
                  decide (512 < (nBits.toNat + 7) / 8)) = true := by
                simp [valid] at hvalid; simp [hvalid]
              rw [ite_eq_left hvF]; exact ⟨rfl, rfl⟩)
            fun ⟨rc, ⟨⟩⟩ m3 ⟨hrc, hm3⟩ => by
              subst hrc; subst hm3
              sym => fsteps_nogrp; tactic =>
                refine ⟨m, by fperm hm2r, ?_⟩
                sym => fsteps_nogrp; tactic =>
                  cases hAlg : RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
                  | none => rw [hAlg] at hBody; exact hBody
                  | some alg =>
                    rw [hAlg] at hBody; dsimp only at hBody
                    have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = false := hvalid
                    simp only [hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hBody
                    exact hBody
        | true =>
          have hbits := rsaPubKeyStructValid_bits_bounds hvalid
          have hcapOk : ¬ (512 < (nBits.toNat + 7) / 8) := by
            simp only [rsaMaxBits] at hbits; omega
          cases hraw : rsaVerifyRaw pub sigBs with
          | none =>
            refine rsa_wpRoInd_call_has hRaw (fun r m3 => r.1 = 0#32 ∧ m3 = m2)
              (by
                dsimp only [bsslRsaVerifyRawSpec, vals, Arg.val]
                rw [hsext0, BitVec.add_zero, h512]
                have hneAll : ¬ (pubPtr = 0#64 ∨ emPtr = 0#64 ∨ sigPtr = 0#64) := by
                  intro h; rcases h with h | h | h; exact hpubNe h; exact hemNe h; exact hsigNe h
                rw [ite_eq_right hneAll]
                refine ⟨nLimbs, e, nBits, nLimbsCnt, sigBs, Eq m, hnL, hsigL, hNull2, hm2r,
                  hpubFrame, hsigRead2, ?_⟩
                have hvF : ¬ ((!rsaPubKeyStructValid nLimbs e nBits nLimbsCnt ||
                    decide (512 < (nBits.toNat + 7) / 8)) = true) := by
                  simp [valid] at hvalid; simp [hvalid, hcapOk]
                rw [ite_eq_right hvF,
                  show rsaVerifyRaw (rsaPubKeyOfStruct nLimbs e nBits) sigBs = none
                  from hraw]
                exact ⟨rfl, rfl⟩)
              fun ⟨rc, ⟨⟩⟩ m3 ⟨hrc, hm3⟩ => by
                subst hrc; subst hm3
                sym => fsteps_nogrp; tactic =>
                  refine ⟨m, by fperm hm2r, ?_⟩
                  sym => fsteps_nogrp; tactic =>
                    cases hAlg : RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
                    | none => rw [hAlg] at hBody; exact hBody
                    | some alg =>
                      rw [hAlg] at hBody; dsimp only at hBody
                      have hrF : rsaPssVerifyHash (rsaHashDigest alg) alg.digestLen
                          (rsaPubKeyOfStruct nLimbs e nBits) mHashBs sigBs = false := by
                        unfold rsaPssVerifyHash; rw [show rsaVerifyRaw _ sigBs = none from hraw]
                      simp only [hrF, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hBody
                      exact hBody
          | some em =>
            have hemLen : em.length = (nBits.toNat + 7) / 8 := rsaVerifyRaw_em_length hraw
            have hemLe512 : em.length ≤ 512 := by omega
            refine rsa_wpRoInd_call_has hRaw
              (fun r m3 => r.1 = 1#32 ∧ m3.inter ro.mem = ∅ ∧
                (Eq (em.At emPtr) ⋆ region (emPtr + BitVec.ofNat 64 em.length) (512 - em.length) ⋆
                  Eq m) m3)
              (by
                dsimp only [bsslRsaVerifyRawSpec, vals, Arg.val]
                rw [hsext0, BitVec.add_zero, h512]
                have hneAll : ¬ (pubPtr = 0#64 ∨ emPtr = 0#64 ∨ sigPtr = 0#64) := by
                  intro h; rcases h with h | h | h; exact hpubNe h; exact hemNe h; exact hsigNe h
                rw [ite_eq_right hneAll]
                refine ⟨nLimbs, e, nBits, nLimbsCnt, sigBs, Eq m, hnL, hsigL, hNull2, hm2r,
                  hpubFrame, hsigRead2, ?_⟩
                have hvF : ¬ ((!rsaPubKeyStructValid nLimbs e nBits nLimbsCnt ||
                    decide (512 < (nBits.toNat + 7) / 8)) = true) := by
                  simp [valid] at hvalid; simp [hvalid, hcapOk]
                rw [ite_eq_right hvF,
                  show rsaVerifyRaw (rsaPubKeyOfStruct nLimbs e nBits) sigBs = some em
                  from hraw]
                intro m3 hm3
                have hm3Disj : m3.inter ro.mem = ∅ := by
                  have hrec := sep_eq_m_reclaim_em hemLe512 hm3
                  -- Both m2 and m3 have exact same domain `m ∪ [emPtr..emPtr+512)`
                  rcases sep_iff.mp hm2r with ⟨m2L, m2R, hu2, _, hreg2, rfl⟩
                  rcases sep_iff.mp hrec with ⟨m3L, m3R, hu3, _, rfl, hreg3⟩
                  apply ExtHashMap.ext_getElem?; intro k
                  rw [ExtHashMap.getElem?_empty]
                  cases hk : (m3.inter ro.mem)[k]? with
                  | none => rfl
                  | some _ =>
                    have hmem := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
                    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hmem
                    rcases hmem with ⟨hk3, hkro⟩
                    rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk3
                    have hk2 : k ∈ m2 := by
                      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
                      rcases hk3 with hkm | hkr3
                      · exact Or.inr hkm
                      · left
                        obtain ⟨bs3, hbs3L, hbs3⟩ := hreg3; subst hbs3
                        obtain ⟨bs2, hbs2L, hbs2⟩ := hreg2; subst hbs2
                        rw [mem_At_iff] at hkr3 ⊢
                        rcases hkr3 with ⟨i, hi, rfl⟩
                        exact ⟨i, by omega, rfl⟩
                    have hbad : k ∈ m2.inter ro.mem := by
                      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk2, hkro⟩
                    rw [hdisj2] at hbad; exact absurd hbad (by simp)
                exact ⟨rfl, hm3Disj, hm3⟩)
              fun ⟨rc, ⟨⟩⟩ m3 ⟨hrc, hdisj3, hm3⟩ => by
                subst hrc
                have hldBits :
                    loadVal (roLoadMem ro.mem m3) i32 (pubPtr + 520#64) = some nBits := by
                  have h1 : (Eq m ⋆ (Eq (em.At emPtr) ⋆
                      region (emPtr + BitVec.ofNat 64 em.length) (512 - em.length))) m3 := by
                    fperm hm3
                  rcases sep_iff.mp h1 with ⟨_, mR, hu, hd, rfl, _⟩
                  have h2 : ((BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ R) ⋆ Eq mR) m3 :=
                    sep_iff.mpr ⟨m, mR, hu, hd, hm, rfl⟩
                  dsimp only [BsslRsaPubKeyMem] at h2
                  exact load_cell32_ro (by fperm h2)
                have hNull3 : rsaNullReserved ro m3 :=
                  rsaNullReserved_of_sep_eq (by fperm hm3 :
                    ((Eq (em.At emPtr) ⋆ region (emPtr + BitVec.ofNat 64 em.length)
                      (512 - em.length)) ⋆ Eq m) m3) hNull
                have hmodBytes :
                    (BitVec.setWidth 64 ((nBits + (7 : BitVec 32)) >>>
                      ((3 : BitVec 32).toNat % 32))).toNat = (nBits.toNat + 7) / 8 := by
                  have hnb : nBits.toNat ≤ 4096 := hbits.2
                  have h3 : (3 : BitVec 32).toNat % 32 = 3 := rfl
                  have hadd : (nBits + (7 : BitVec 32)).toNat = nBits.toNat + 7 := by
                    rw [BitVec.toNat_add, show (7 : BitVec 32).toNat = 7 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [h3, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hadd,
                    Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hrec3 : (Eq m ⋆ region emPtr 512) m3 := sep_eq_m_reclaim_em hemLe512 hm3
                sym => fsteps_nogrp; tactic =>
                  refine ⟨nBits, hldBits, nBits, hldBits, ?_⟩
                  sym => fsteps_nogrp; tactic =>
                    cases hAlg : RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
                    | none =>
                      rw [hAlg] at hBody; dsimp only at hBody
                      refine rsa_wpRoInd_call_has hPss (fun r m4 => r.1 = 0#32 ∧ m4 = m3)
                        (by
                          dsimp only [bsslRsaVerifyPkcs1PssMgf1Spec, vals, Arg.val]
                          rw [hAlg]; exact ⟨hRo, hdisj3, hNull3, ⟨rfl, rfl⟩⟩)
                        fun ⟨r4, ⟨⟩⟩ m4 ⟨hr4, hm4⟩ => by
                          subst hr4; subst hm4
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨m, hrec3, ?_⟩
                            sym => fsteps_nogrp
                    | some alg =>
                      rw [hAlg] at hBody; dsimp only at hBody
                      have hvT : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = true := hvalid
                      simp only [hvT, Bool.true_and] at hBody
                      have hpssEq : rsaPssVerifyHash (rsaHashDigest alg) alg.digestLen
                          (rsaPubKeyOfStruct nLimbs e nBits) mHashBs sigBs =
                          emsaPssVerify (rsaHashDigest alg) alg.digestLen mHashBs em
                            nBits.toNat alg.digestLen := by
                        unfold rsaPssVerifyHash; rw [show rsaVerifyRaw _ sigBs = some em from hraw]
                        rfl
                      rw [hpssEq] at hBody
                      by_cases hmhEq : mHashLen.toNat = alg.digestLen
                      · let okRes := emsaPssVerify (rsaHashDigest alg) alg.digestLen mHashBs em
                            nBits.toNat alg.digestLen
                        refine rsa_wpRoInd_call_has hPss
                          (fun r m4 => r.1 = (if okRes then 1#32 else 0#32) ∧ m4 = m3)
                          (by
                            dsimp only [bsslRsaVerifyPkcs1PssMgf1Spec, vals, Arg.val, lift2, i32]
                            rw [hsext0, BitVec.add_zero, hAlg]; dsimp only
                            refine ⟨hRo, hdisj3, hNull3, ?_⟩
                            have hnoBad : ¬ (nBits.toNat < rsaMinBits ∨ nBits.toNat > rsaMaxBits ∨
                                mHashPtr = 0#64 ∨ emPtr = 0#64 ∨ mHashLen.toNat ≠ alg.digestLen ∨
                                (BitVec.setWidth 64 ((nBits + (7 : BitVec 32)) >>>
                                  ((3 : BitVec 32).toNat % 32))).toNat ≠
                                  (nBits.toNat + 7) / 8) := by
                              intro h; rcases h with h | h | h | h | h | h
                              · exact absurd h (Nat.not_lt.mpr hbits.1)
                              · exact absurd h (Nat.not_lt.mpr hbits.2)
                              · exact hmhNe h
                              · exact hemNe h
                              · exact h hmhEq
                              · exact h hmodBytes
                            rw [ite_eq_right hnoBad]
                            refine ⟨mHashBs, em, Eq m3, hmhL, by rw [hmodBytes]; exact hemLen, rfl,
                              ?_, ?_, ⟨rfl, rfl⟩⟩
                            · intro mr hmr; subst hmr
                              have h1 := frame_read_of_eq_sep hm hmhRead
                              rcases sep_iff.mp (by fperm hm3 :
                                ((Eq (em.At emPtr) ⋆ region (emPtr + BitVec.ofNat 64 em.length)
                                  (512 - em.length)) ⋆ Eq m) m3) with ⟨mL, mR, hu, hd, _, rfl⟩
                              obtain ⟨R', hR'⟩ := h1 m rfl
                              have h2 : (Eq mL ⋆ (Eq (mHashBs.At mHashPtr) ⋆ R')) m3 :=
                                sep_iff.mpr ⟨mL, m, hu, hd, rfl, hR'⟩
                              exact ⟨R' ⋆ Eq mL, by fperm h2⟩
                            · intro mr hmr; subst hmr
                              exact ⟨region (emPtr + BitVec.ofNat 64 em.length) (512 - em.length) ⋆
                                Eq m, by fperm hm3⟩)
                          fun ⟨r4, ⟨⟩⟩ m4 ⟨hr4, hm4⟩ => by
                            subst hr4; subst hm4
                            sym => fsteps_nogrp; tactic =>
                              refine ⟨m, hrec3, ?_⟩
                              sym => fsteps_nogrp
                      · have hbad : nBits.toNat < rsaMinBits ∨ nBits.toNat > rsaMaxBits ∨
                            mHashPtr = 0#64 ∨ emPtr = 0#64 ∨ mHashLen.toNat ≠ alg.digestLen ∨
                            (BitVec.setWidth 64 ((nBits + (7 : BitVec 32)) >>>
                              ((3 : BitVec 32).toNat % 32))).toNat ≠
                              (nBits.toNat + 7) / 8 :=
                          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmhEq))))
                        have hpssF : emsaPssVerify (rsaHashDigest alg) alg.digestLen mHashBs em
                            nBits.toNat alg.digestLen = false := by
                          unfold emsaPssVerify
                          have hne : (mHashBs.length != alg.digestLen) = true := by
                            rw [hmhL]; exact bne_iff_ne.mpr hmhEq
                          by_cases h1 : (decide (nBits.toNat < rsaMinBits) ||
                              decide (nBits.toNat > rsaMaxBits) || (alg.digestLen == 0)) = true
                          · rw [ite_eq_left h1]
                          · rw [ite_eq_right h1, ite_eq_left hne]
                        rw [hpssF] at hBody; simp only [Bool.false_eq_true, ↓reduceIte] at hBody
                        refine rsa_wpRoInd_call_has hPss (fun r m4 => r.1 = 0#32 ∧ m4 = m3)
                          (by
                            dsimp only [bsslRsaVerifyPkcs1PssMgf1Spec, vals, Arg.val, lift2, i32]
                            rw [hsext0, BitVec.add_zero, hAlg]; dsimp only
                            refine ⟨hRo, hdisj3, hNull3, ?_⟩
                            rw [ite_eq_left hbad]; exact ⟨rfl, rfl⟩)
                          fun ⟨r4, ⟨⟩⟩ m4 ⟨hr4, hm4⟩ => by
                            subst hr4; subst hm4
                            sym => fsteps_nogrp; tactic =>
                              refine ⟨m, hrec3, ?_⟩
                              sym => fsteps_nogrp

#assert_std3 bssl_rsa_pss_verify_hash_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
