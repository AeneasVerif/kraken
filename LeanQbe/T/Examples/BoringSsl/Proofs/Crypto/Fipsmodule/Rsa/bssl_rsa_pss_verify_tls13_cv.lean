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
# FrameCalc V2.9 WP Proof of `bssl_rsa_pss_verify_tls13_cv`

Proves `bssl_rsa_pss_verify_tls13_cv_wp` against `bsslRsaPssVerifyTls13CvSpec ro`: composes
`bssl_rsa_tls13_scheme_to_hash`, `bssl_rsa_hash_len`, `rsa_hash_{init,update,final}`, and
`bssl_rsa_pss_verify_hash` over stack `hash_id`, `ctx[208]`, and `mhash[64]`, refining
end-to-end TLS 1.3 `CertificateVerify` (`0x0804`/`0x0805`/`0x0806`) verification
`Ref.RsaPss.rsaPssVerify`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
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

private theorem stack_ptr_ne_zero_cv {ro : RoState} {m m1 : Mem 64} {p : BitVec 64}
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

private theorem rsaNullReserved_of_sep_r {ro : RoState} {P : Mem 64 → Prop} {m m1 : Mem 64}
    (h : (Eq m ⋆ P) m1) (hres : rsaNullReserved ro m) : rsaNullReserved ro m1 := by
  rcases hres with h0m | h0ro
  · rcases sep_iff.mp h with ⟨_, _, hu, _, rfl, _⟩
    left; rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h0m
  · exact Or.inr h0ro

private theorem mem_inter_empty_of_union_cv {m1 m2 r : Mem 64}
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

private theorem bytesReadable_of_sep_r_cv {ro : RoState} {P : Mem 64 → Prop} {m m1 : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (h : (Eq m ⋆ P) m1)
    (h1disj : m1.inter ro.mem = ∅) (hr : BytesReadable ro m p bs) :
    BytesReadable ro m1 p bs := by
  rcases hr with ⟨R', hm'⟩ | ⟨_, Rro, hro⟩
  · left
    rcases sep_iff.mp h with ⟨_, mR, hu, hd, rfl, _⟩
    have h1 : ((Eq (bs.At p) ⋆ R') ⋆ Eq mR) m1 := sep_iff.mpr ⟨m, mR, hu, hd, hm', rfl⟩
    exact ⟨R' ⋆ Eq mR, by fperm h1⟩
  · exact Or.inr ⟨h1disj, Rro, hro⟩

private theorem mem_disjoint_preserve_reg {ro : RoState} {m1 m2 : Mem 64} {P : Mem 64 → Prop}
    {p : BitVec 64} {n : Nat}
    (hdisj1 : m1.inter ro.mem = ∅)
    (h1 : (P ⋆ region p n) m1) (h2 : (P ⋆ region p n) m2)
    (hP : ∀ x y, P x → P y → x = y) : m2.inter ro.mem = ∅ := by
  rcases sep_iff.mp h1 with ⟨m1L, m1R, hu1, _, hP1, hreg1⟩
  rcases sep_iff.mp h2 with ⟨m2L, m2R, hu2, _, hP2, hreg2⟩
  have hLeq : m2L = m1L := hP m2L m1L hP2 hP1
  subst hLeq
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.getElem?_empty]
  cases hk : (m2.inter ro.mem)[k]? with
  | none => rfl
  | some _ =>
    have hmem := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hmem
    rcases hmem with ⟨hk2, hkro⟩
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk2
    have hk1 : k ∈ m1 := by
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      rcases hk2 with hkL | hkR
      · exact Or.inl hkL
      · right
        obtain ⟨bs2, hbs2L, hbs2⟩ := hreg2; subst hbs2
        obtain ⟨bs1, hbs1L, hbs1⟩ := hreg1; subst hbs1
        rw [mem_At_iff] at hkR ⊢
        rcases hkR with ⟨i, hi, rfl⟩
        exact ⟨i, by omega, rfl⟩
    have hbad : k ∈ m1.inter ro.mem := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk1, hkro⟩
    rw [hdisj1] at hbad; exact absurd hbad (by simp)

private theorem rsaHashAlg_ofId_toId (alg : RsaHashAlg) :
    RsaHashAlg.ofId? (UInt32.ofBitVec alg.toId.toBitVec) = some alg := by
  cases alg <;> rfl

private theorem rsaHashDigest_len (alg : RsaHashAlg) (bs : List UInt8) :
    (rsaHashDigest alg bs).length = alg.digestLen := by
  cases alg with
  | sha256 => rfl
  | sha384 => exact LeanQbe.T.Examples.Crypto.Sha384.Spec.sha384_length bs
  | sha512 => exact LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512_length bs

private theorem rsaHashDigest_len_le64 (alg : RsaHashAlg) : alg.digestLen ≤ 64 := by
  cases alg <;> decide

private theorem rsa_intro_wp_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64}
    (h : ∀ m_now, m_now = m → wpRoInd ro Γ Ψ Q X e m_now) :
    wpRoInd ro Γ Ψ Q X e m := h m rfl

private theorem rsaHash_digest_eq_verify (alg : RsaHashAlg) (pub : RsaPubKey)
    (cvBs sigBs : List UInt8) :
    rsaPssVerify (rsaHashDigest alg) alg.digestLen pub cvBs sigBs =
      rsaPssVerifyHash (rsaHashDigest alg) alg.digestLen pub (rsaHashDigest alg cvBs) sigBs :=
  rfl

/-- FrameCalc V2.9 WP proof for `bssl_rsa_pss_verify_tls13_cv`. -/
public theorem bssl_rsa_pss_verify_tls13_cv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScheme : Γ.Has "bssl_rsa_tls13_scheme_to_hash" bsslRsaTls13SchemeToHashSpec)
    (hLen : Γ.Has "bssl_rsa_hash_len" bsslRsaHashLenSpec)
    (hHInit : Γ.Has "rsa_hash_init" rsaHashInitSpec)
    (hHUpd : Γ.Has "rsa_hash_update" (rsaHashUpdateSpec ro))
    (hHFin : Γ.Has "rsa_hash_final" rsaHashFinalSpec)
    (hVerH : Γ.Has "bssl_rsa_pss_verify_hash" (bsslRsaPssVerifyHashSpec ro)) :
    ∀ a m Q X, bsslRsaPssVerifyTls13CvSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_pss_verify_tls13_cv_body a m Q X := by
  rintro ⟨pubPtr, sigAlg, cvPtr, cvLen, sigPtr, sigLen, ⟨⟩⟩ m Q X ⟨hRo, hDisj, hNull, hspec⟩
  unfold Func.wpRoInd bssl_rsa_pss_verify_tls13_cv_body
  by_cases hptr0 : pubPtr = 0#64 ∨ sigPtr = 0#64 ∨ (cvLen ≠ 0#64 ∧ cvPtr = 0#64)
  · rw [ite_eq_left hptr0] at hspec
    by_cases hp0 : pubPtr = 0#64
    · subst hp0; sym => fsteps_nogrp
    · by_cases hs0 : sigPtr = 0#64
      · subst hs0; sym => fsteps_nogrp
      · have hcv : cvLen ≠ 0#64 ∧ cvPtr = 0#64 := by
          rcases hptr0 with h | h | h
          · exact absurd h hp0
          · exact absurd h hs0
          · exact h
        rcases hcv with ⟨hcvNe, hcvP0⟩
        subst hcvP0
        have hcvPos : 0 < cvLen.toNat := by
          have : cvLen.toNat ≠ 0 := fun h => hcvNe (BitVec.eq_of_toNat_eq h); omega
        sym => fsteps_nogrp
  · rw [ite_eq_right hptr0] at hspec
    have hpubNe : pubPtr ≠ 0#64 := fun h => hptr0 (Or.inl h)
    have hsigNe : sigPtr ≠ 0#64 := fun h => hptr0 (Or.inr (Or.inl h))
    have hcvOk : ¬ (cvLen ≠ 0#64 ∧ cvPtr = 0#64) := fun h => hptr0 (Or.inr (Or.inr h))
    sym => fsteps_nogrp; all_goals tactic =>
      rename_i hidPtr hidBs _ hhidL hdisjHid m1 hm1 _ _ m1z _ _
      have hdisj1 : m1.inter ro.mem = ∅ := by
        rw [bytes_eq_eq_At] at hm1
        rcases sep_iff.mp hm1 with ⟨_, _, hu, _, rfl, rfl⟩
        rw [← hu]; exact mem_inter_empty_of_union_cv hDisj hdisjHid
      have hhidNe : hidPtr ≠ 0#64 := stack_ptr_ne_zero_cv hNull (by omega) hm1 hdisj1
      have hhidReg1 : (region hidPtr 4 ⋆ Eq m) m1 := by
        rw [bytes_eq_eq_At] at hm1
        exact eq_At_to_region_sep hhidL (by fperm hm1)
      obtain ⟨_, hhidZero2⟩ := store_region_cell32 0#32 hhidReg1
      have hm1zReg : (region hidPtr 4 ⋆ Eq m) m1z := by
        have h1 : (cell (t := i32) hidPtr 0#32 ⋆ Eq m) m1z := by
          have hstEq : storeMem m1 i32 hidPtr 0#32 = Mem.storeInt m1 hidPtr 4 (0#32).toInt := by
            dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i32]; rw [BitVec.setWidth_eq]
          rwa [hstEq] at hhidZero2
        exact sep_mono (fun _ h => cell_to_region (b := 4) h) h1
      have hdisj1z : m1z.inter ro.mem = ∅ :=
        mem_disjoint_preserve_reg hdisj1 (by fperm hhidReg1 : (Eq m ⋆ region hidPtr 4) m1)
          (by fperm hm1zReg) (fun _ _ hx hy => hx.symm.trans hy)
      cases hSch : rsaPssHashAlgOfTlsScheme (UInt16.ofBitVec sigAlg) with
      | none =>
        rw [hSch] at hspec
        refine rsa_wpRoInd_call_has hScheme (fun r m2 => r.1 = 0#32 ∧ m2 = m1z)
          (by
            dsimp only [bsslRsaTls13SchemeToHashSpec, vals, Arg.val]
            rw [ite_eq_right hhidNe, hSch]; exact ⟨rfl, rfl⟩)
          fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => by
            subst hrc; subst hm2
            sym => fsteps_nogrp; tactic =>
              refine ⟨m, by fperm hm1zReg, ?_⟩
              sym => fsteps_nogrp; tactic => exact hspec
      | some alg =>
        rw [hSch] at hspec
        rcases hspec with ⟨nLimbs, e, nBits, nLimbsCnt, cvBs, sigBs, R,
          hnL, hcvL, hcvMax, hsigL, hm, hcvRead, hsigRead, hQ⟩
        refine rsa_wpRoInd_call_has hScheme
          (fun r m2 => r.1 = 1#32 ∧ (cell (t := i32) hidPtr alg.toId.toBitVec ⋆ Eq m) m2)
          (by
            dsimp only [bsslRsaTls13SchemeToHashSpec, vals, Arg.val]
            rw [ite_eq_right hhidNe, hSch]
            exact ⟨Eq m, hm1zReg, fun m2 hm2 => ⟨rfl, hm2⟩⟩)
          fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => by
            subst hrc
            have hm2Reg : (Eq m ⋆ region hidPtr 4) m2 := by
              have h := sep_mono (fun _ h => cell_to_region (b := 4) h) hm2; fperm h
            have hdisj2 : m2.inter ro.mem = ∅ :=
              mem_disjoint_preserve_reg hdisj1z (by fperm hm1zReg) hm2Reg
                (fun _ _ hx hy => hx.symm.trans hy)
            have hNull2 : rsaNullReserved ro m2 := rsaNullReserved_of_sep_r hm2Reg hNull
            have hldHid : loadVal (roLoadMem ro.mem m2) i32 hidPtr = some alg.toId.toBitVec :=
              load_cell32_ro hm2
            sym => fsteps_nogrp; tactic =>
              refine ⟨alg.toId.toBitVec, hldHid, ?_⟩
              refine rsa_wpRoInd_call_has hLen
                (fun r m3 => r.1 = BitVec.ofNat 64 alg.digestLen ∧ m2 = m3)
                (by
                  dsimp only [bsslRsaHashLenSpec, vals, Arg.val]
                  rw [rsaHashAlg_ofId_toId alg]; exact ⟨rfl, rfl⟩)
                fun ⟨hlenV, ⟨⟩⟩ m3' ⟨hhlen, hm3'⟩ => by
                  subst hhlen; cases hm3'
                  sym => fstep; tactic =>
                    rename_i ctxPtr ctxBs _ hctxL hdisjCtx m3 hm3 _ _
                    have hdisj3 : m3.inter ro.mem = ∅ := by
                      rw [bytes_eq_eq_At] at hm3
                      rcases sep_iff.mp hm3 with ⟨_, _, hu, _, rfl, rfl⟩
                      rw [← hu]; exact mem_inter_empty_of_union_cv hdisj2 hdisjCtx
                    sym => fsteps_nogrp; tactic =>
                      rename_i m6 pkMh _ _ hm6 hdisj6
                      have hexSt :
                          ∃ (m4 : Mem 64) (mhPtr : BitVec 64),
                            m4 = _ ∧ mhPtr = _ ∧ (Eq m4 ⋆ bytes mhPtr pkMh) m6 :=
                        ⟨_, _, rfl, rfl, hm6⟩
                      rcases hexSt with ⟨m4, mhPtr, hm4eq, hmheq, hm6'⟩
                      rw [← hmheq]
                      have hexCtx :
                          ∃ pkCtx : List UInt8,
                            (Eq m2 ⋆ bytes ctxPtr pkCtx) m4 ∧ pkCtx.length = 208 :=
                        ⟨_, by rw [hm4eq]; assumption, by omega⟩
                      rcases hexCtx with ⟨pkCtx, hm4, hpkCtxL⟩
                      have hpkMhL : pkMh.length = 64 := by omega
                      have hm3Reg : (Eq m2 ⋆ region ctxPtr 208) m3 := by
                        rw [bytes_eq_eq_At] at hm3
                        exact by fperm (eq_At_to_region_sep hctxL (by fperm hm3))
                      have hm4Reg : (region ctxPtr 208 ⋆ Eq m2) m4 := by
                        rw [bytes_eq_eq_At] at hm4
                        exact eq_At_to_region_sep hpkCtxL (by fperm hm4)
                      have hNull4 : rsaNullReserved ro m4 :=
                        rsaNullReserved_of_sep_r (by fperm hm4Reg) hNull2
                      have hmhNe : mhPtr ≠ 0#64 :=
                        stack_ptr_ne_zero_cv hNull4 (by omega) hm6' hdisj6
                      have hm6Reg : (region mhPtr 64 ⋆ Eq m4) m6 := by
                        rw [bytes_eq_eq_At] at hm6'
                        exact eq_At_to_region_sep hpkMhL (by fperm hm6')
                      have hm6All : (region ctxPtr 208 ⋆ region mhPtr 64 ⋆ Eq m2) m6 := by
                        rcases sep_iff.mp hm6Reg with ⟨mL, _, hu, hd, hmhR, rfl⟩
                        have h1 : (region mhPtr 64 ⋆ (region ctxPtr 208 ⋆ Eq m2)) m6 :=
                          sep_iff.mpr ⟨mL, m4, hu, hd, hmhR, hm4Reg⟩
                        fperm h1
                      have hldHid6 : loadVal (roLoadMem ro.mem m6) i32 hidPtr =
                          some alg.toId.toBitVec := by
                        rcases sep_iff.mp (by fperm hm6All :
                          (Eq m2 ⋆ (region ctxPtr 208 ⋆ region mhPtr 64)) m6) with
                            ⟨_, mR, hu, hd, rfl, _⟩
                        have h1 : ((cell (t := i32) hidPtr alg.toId.toBitVec ⋆ Eq m) ⋆
                            Eq mR) m6 := sep_iff.mpr ⟨m2, mR, hu, hd, hm2, rfl⟩
                        exact load_cell32_ro (by fperm h1)
                      have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
                      -- Clear dead unrolled store hypotheses before stepping remaining calls:
                      clear hm1 hm3 hm4 hm6 hm6' hdisj1 hdisj1z hdisj3 hm3Reg hm4Reg hm6Reg
                        hhidReg1 hhidZero2 hm1zReg
                      refine ⟨alg.toId.toBitVec, hldHid6, ?_⟩
                      refine rsa_wpRoInd_call_has (hint := .auto) hHInit
                          (fun _ m7 => (RsaHashCtxMem alg [] ctxPtr ⋆
                            region mhPtr 64 ⋆ Eq m2) m7)
                          (by
                            dsimp only [rsaHashInitSpec, vals, Arg.val, lift2]
                            rw [rsaHashAlg_ofId_toId alg, hsext0, BitVec.add_zero]
                            exact ⟨region mhPtr 64 ⋆ Eq m2, by fperm hm6All,
                              fun _ h => by fperm h⟩)
                          fun _ m7 hm7 => by
                            refine rsa_wpRoInd_join_group (ts := [])
                              (fun () m8 => (RsaHashCtxMem alg cvBs ctxPtr ⋆
                                region mhPtr 64 ⋆ Eq m2) m8)
                              (fun _ () m8 hm8 => by
                              dsimp only [Blocks.get]
                              have hldHid8 : loadVal (roLoadMem ro.mem m8) i32 hidPtr =
                                  some alg.toId.toBitVec := by
                                rcases sep_iff.mp (by fperm hm8 :
                                  (Eq m2 ⋆ (RsaHashCtxMem alg cvBs ctxPtr ⋆
                                    region mhPtr 64)) m8) with ⟨_, mR, hu, hd, rfl, _⟩
                                have h1 : ((cell (t := i32) hidPtr alg.toId.toBitVec ⋆
                                    Eq m) ⋆ Eq mR) m8 := sep_iff.mpr ⟨m2, mR, hu, hd, hm2, rfl⟩
                                exact load_cell32_ro (by fperm h1)
                              have hdLenLe : alg.digestLen ≤ 64 := rsaHashDigest_len_le64 alg
                              have hspMh : region mhPtr 64 =
                                  (region mhPtr alg.digestLen ⋆
                                    region (mhPtr + BitVec.ofNat 64 alg.digestLen)
                                      (64 - alg.digestLen)) := by
                                have h := region_split (a := mhPtr) (n1 := alg.digestLen)
                                  (n2 := 64 - alg.digestLen) (by omega)
                                rwa [show alg.digestLen + (64 - alg.digestLen) = 64 by omega] at h
                              rw [hspMh] at hm8
                              sym => fsteps_nogrp; tactic =>
                                refine ⟨alg.toId.toBitVec, hldHid8, ?_⟩
                                refine rsa_wpRoInd_call_has (hint := .auto) hHFin
                                  (fun _ m9 =>
                                    (Eq ((rsaHashDigest alg cvBs).At mhPtr) ⋆
                                      region ctxPtr 208 ⋆
                                      region (mhPtr + BitVec.ofNat 64 alg.digestLen)
                                        (64 - alg.digestLen) ⋆ Eq m2) m9)
                                  (by
                                    dsimp only [rsaHashFinalSpec, vals, Arg.val, lift2]
                                    rw [rsaHashAlg_ofId_toId alg, hsext0]
                                    simp only [BitVec.add_zero]
                                    exact ⟨cvBs, region (mhPtr + BitVec.ofNat 64 alg.digestLen)
                                      (64 - alg.digestLen) ⋆ Eq m2, by omega,
                                      by fperm hm8, fun _ h => by fperm h⟩)
                                  fun _ m9 hm9 => by
                                    have hldHid9 : loadVal (roLoadMem ro.mem m9) i32 hidPtr =
                                        some alg.toId.toBitVec := by
                                      rcases sep_iff.mp (by fperm hm9 :
                                        (Eq m2 ⋆ (Eq ((rsaHashDigest alg cvBs).At mhPtr) ⋆
                                          region ctxPtr 208 ⋆
                                          region (mhPtr + BitVec.ofNat 64 alg.digestLen)
                                            (64 - alg.digestLen))) m9) with
                                          ⟨_, mR, hu, hd, rfl, _⟩
                                      have h1 : ((cell (t := i32) hidPtr alg.toId.toBitVec ⋆
                                          Eq m) ⋆ Eq mR) m9 :=
                                        sep_iff.mpr ⟨m2, mR, hu, hd, hm2, rfl⟩
                                      exact load_cell32_ro (by fperm h1)
                                    have hrecMh : (region mhPtr 64 ⋆
                                        (region ctxPtr 208 ⋆ Eq m2)) m9 := by
                                      have h1 := eq_At_to_region_sep (rsaHashDigest_len alg cvBs)
                                        (by fperm hm9 : (Eq ((rsaHashDigest alg cvBs).At mhPtr) ⋆
                                          (region (mhPtr + BitVec.ofNat 64 alg.digestLen)
                                            (64 - alg.digestLen) ⋆ region ctxPtr 208 ⋆
                                            Eq m2)) m9)
                                      rw [hspMh]; fperm h1
                                    have hdisj9 : m9.inter ro.mem = ∅ := by
                                      rcases sep_iff.mp (by fperm hm6All :
                                        (Eq m2 ⋆ (region ctxPtr 208 ⋆ region mhPtr 64)) m6) with
                                          ⟨_, m6S, hu6, _, rfl, h6S⟩
                                      rcases sep_iff.mp (by fperm hrecMh :
                                        (Eq m2 ⋆ (region ctxPtr 208 ⋆ region mhPtr 64)) m9) with
                                          ⟨_, m9S, hu9, _, rfl, h9S⟩
                                      apply ExtHashMap.ext_getElem?; intro k
                                      rw [ExtHashMap.getElem?_empty]
                                      cases hk : (m9.inter ro.mem)[k]? with
                                      | none => rfl
                                      | some _ =>
                                        have hmem :=
                                          ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
                                        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hmem
                                        rcases hmem with ⟨hk9, hkro⟩
                                        rw [← hu9, ExtHashMap.union_eq,
                                          ExtHashMap.mem_union_iff] at hk9
                                        have hk6 : k ∈ m6 := by
                                          rw [← hu6, ExtHashMap.union_eq,
                                            ExtHashMap.mem_union_iff]
                                          rcases hk9 with hkm2 | hkS
                                          · exact Or.inl hkm2
                                          · right
                                            rcases sep_iff.mp h6S with
                                              ⟨m6C, m6M, hu6S, _, ⟨b6C, hl6C, rfl⟩,
                                                ⟨b6M, hl6M, rfl⟩⟩
                                            rcases sep_iff.mp h9S with
                                              ⟨m9C, m9M, hu9S, _, ⟨b9C, hl9C, rfl⟩,
                                                ⟨b9M, hl9M, rfl⟩⟩
                                            rw [← hu9S, ExtHashMap.union_eq,
                                              ExtHashMap.mem_union_iff] at hkS
                                            rw [← hu6S, ExtHashMap.union_eq,
                                              ExtHashMap.mem_union_iff]
                                            rcases hkS with hC | hM
                                            · left; rw [mem_At_iff] at hC ⊢
                                              rcases hC with ⟨i, hi, rfl⟩
                                              exact ⟨i, by omega, rfl⟩
                                            · right; rw [mem_At_iff] at hM ⊢
                                              rcases hM with ⟨i, hi, rfl⟩
                                              exact ⟨i, by omega, rfl⟩
                                        have hbad : k ∈ m6.inter ro.mem := by
                                          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                                          exact ⟨hk6, hkro⟩
                                        rw [hdisj6] at hbad; exact absurd hbad (by simp)
                                    have hNull9 : rsaNullReserved ro m9 :=
                                      rsaNullReserved_of_sep_r (by fperm hrecMh :
                                        (Eq m2 ⋆ (region ctxPtr 208 ⋆ region mhPtr 64)) m9) hNull2
                                    have hsigRead9 : BytesReadable ro m9 sigPtr sigBs := by
                                      have hsig2 : BytesReadable ro m2 sigPtr sigBs :=
                                        bytesReadable_of_sep_r_cv hm2Reg hdisj2 hsigRead
                                      exact bytesReadable_of_sep_r_cv (by fperm hrecMh :
                                        (Eq m2 ⋆ (region ctxPtr 208 ⋆ region mhPtr 64)) m9)
                                        hdisj9 hsig2
                                    have hPub9 :
                                        ∃ R9, (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆
                                          R9) m9 ∧
                                          DigestFrameBytesReadable R9 mhPtr
                                            (rsaHashDigest alg cvBs) := by
                                      rcases sep_iff.mp (by fperm hm9 :
                                        (Eq m2 ⋆ (Eq ((rsaHashDigest alg cvBs).At mhPtr) ⋆
                                          region ctxPtr 208 ⋆
                                          region (mhPtr + BitVec.ofNat 64 alg.digestLen)
                                            (64 - alg.digestLen))) m9) with
                                          ⟨_, mS, huS, hdS, rfl, hmS⟩
                                      rcases sep_iff.mp hm2Reg with ⟨_, mH, huH, hdH, rfl, _⟩
                                      have hmPub : ((BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt
                                          pubPtr ⋆ R) ⋆ Eq mH) m2 :=
                                        sep_iff.mpr ⟨m, mH, huH, hdH, hm, rfl⟩
                                      have hmAll : ((BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt
                                          pubPtr ⋆ (R ⋆ Eq mH)) ⋆ Eq mS) m9 :=
                                        sep_iff.mpr ⟨m2, mS, huS, hdS, by fperm hmPub, rfl⟩
                                      refine ⟨(R ⋆ Eq mH) ⋆ Eq mS, by fperm hmAll, ?_⟩
                                      intro mr hmr
                                      rcases sep_iff.mp hmr with ⟨mRH, _, huR, hdR, _, rfl⟩
                                      have h1 : (Eq mRH ⋆
                                          (Eq ((rsaHashDigest alg cvBs).At mhPtr) ⋆
                                            (region ctxPtr 208 ⋆
                                              region (mhPtr + BitVec.ofNat 64 alg.digestLen)
                                                (64 - alg.digestLen)))) mr :=
                                        sep_iff.mpr ⟨mRH, mS, huR, hdR, rfl, by fperm hmS⟩
                                      exact ⟨(region ctxPtr 208 ⋆
                                        region (mhPtr + BitVec.ofNat 64 alg.digestLen)
                                          (64 - alg.digestLen)) ⋆ Eq mRH, by fperm h1⟩
                                    obtain ⟨R9, hmPub9, hmhRead9⟩ := hPub9
                                    sym => fsteps_nogrp; tactic =>
                                      refine ⟨alg.toId.toBitVec, hldHid9, ?_⟩
                                      let okVal := rsaPubKeyStructValid nLimbs e nBits nLimbsCnt &&
                                        rsaPssVerify (rsaHashDigest alg) alg.digestLen
                                          (rsaPubKeyOfStruct nLimbs e nBits) cvBs sigBs
                                      refine rsa_wpRoInd_call_has (hint := .auto) hVerH
                                        (fun r m10 => r.1 = (if okVal then 1#32 else 0#32) ∧
                                          m9 = m10)
                                        (by
                                          dsimp only [bsslRsaPssVerifyHashSpec, vals, Arg.val,
                                            lift2]
                                          rw [hsext0, BitVec.add_zero]
                                          refine ⟨hRo, hdisj9, hNull9, ?_⟩
                                          have hno0 : ¬ (pubPtr = 0#64 ∨ mhPtr = 0#64 ∨
                                              sigPtr = 0#64) := by
                                            intro h; rcases h with h | h | h
                                            · exact hpubNe h
                                            · exact hmhNe h
                                            · exact hsigNe h
                                          rw [ite_eq_right hno0]
                                          refine ⟨nLimbs, e, nBits, nLimbsCnt,
                                            rsaHashDigest alg cvBs, sigBs, R9,
                                            hnL, by rw [rsaHashDigest_len, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega)], hsigL,
                                            hmPub9, hmhRead9, hsigRead9, ?_⟩
                                          rw [rsaHashAlg_ofId_toId alg]
                                          exact ⟨rfl, rfl⟩)
                                        fun ⟨rv, ⟨⟩⟩ m10 ⟨hrv, hm10⟩ => by
                                          subst hrv; cases hm10
                                          rcases sep_iff.mp (by fperm hrecMh :
                                            ((Eq m2 ⋆ region ctxPtr 208) ⋆
                                              region mhPtr 64) m9) with
                                              ⟨m9a, m9b, hu9a, hd9a, h9a, h9b⟩
                                          have hrec9a : (Eq m9a ⋆ region mhPtr 64) m9 :=
                                            sep_iff.mpr ⟨m9a, m9b, hu9a, hd9a, rfl, h9b⟩
                                          rw [hmheq] at hrec9a
                                          sym => fsteps_nogrp; tactic =>
                                            refine ⟨m9a, hrec9a, ?_⟩
                                            sym => fsteps_nogrp; tactic =>
                                              refine ⟨m2, h9a, ?_⟩
                                              sym => fsteps_nogrp; tactic =>
                                                refine ⟨m, hm2Reg, ?_⟩
                                                sym => fsteps_nogrp; tactic => exact hQ)
                              fun J hJ => by
                                -- Dispatch cv_input_len > 0 vs == 0:
                                by_cases hcv0 : cvLen = 0#64
                                · have hcvNil : cvBs = [] :=
                                    List.eq_nil_of_length_eq_zero (by rw [hcvL, hcv0]; rfl)
                                  subst hcvNil
                                  sym => fsteps_nogrp; try (tactic => exact hm7)
                                · have hcvPos : 0 < cvLen.toNat := by
                                    have : cvLen.toNat ≠ 0 :=
                                      fun h => hcv0 (BitVec.eq_of_toNat_eq h)
                                    omega
                                  have hcvFrame : DigestFrameBytesReadable R cvPtr cvBs := by
                                    rcases hcvRead with h | h
                                    · exact absurd h hcv0
                                    · exact h
                                  have hcvRead7 : DigestFrameBytesReadable
                                      (region mhPtr 64 ⋆ Eq m2) cvPtr cvBs := by
                                    intro mr hmr
                                    rcases sep_iff.mp hmr with ⟨mM, _, huM, hdM, _, rfl⟩
                                    rcases sep_iff.mp hm2Reg with ⟨_, mH, huH, hdH, rfl, _⟩
                                    rcases sep_iff.mp hm with ⟨mPub, mR, huP, hdP, _, hR⟩
                                    obtain ⟨R', hcvR⟩ := hcvFrame mR hR
                                    have h1 : (Eq mPub ⋆ (Eq (cvBs.At cvPtr) ⋆ R')) m :=
                                      sep_iff.mpr ⟨mPub, mR, huP, hdP, rfl, hcvR⟩
                                    have h2 : ((Eq (cvBs.At cvPtr) ⋆ (R' ⋆ Eq mPub)) ⋆ Eq mH) m2 :=
                                      sep_iff.mpr ⟨m, mH, huH, hdH, by fperm h1, rfl⟩
                                    have h3 : (Eq mM ⋆ (Eq (cvBs.At cvPtr) ⋆
                                        ((R' ⋆ Eq mPub) ⋆ Eq mH))) mr :=
                                      sep_iff.mpr ⟨mM, m2, huM, hdM, rfl, by fperm h2⟩
                                    exact ⟨((R' ⋆ Eq mPub) ⋆ Eq mH) ⋆ Eq mM, by fperm h3⟩
                                  have hldHid7 : loadVal (roLoadMem ro.mem m7) i32 hidPtr =
                                      some alg.toId.toBitVec := by
                                    rcases sep_iff.mp (by fperm hm7 :
                                      (Eq m2 ⋆ (RsaHashCtxMem alg [] ctxPtr ⋆
                                        region mhPtr 64)) m7) with ⟨_, mR, hu, hd, rfl, _⟩
                                    have h1 : ((cell (t := i32) hidPtr alg.toId.toBitVec ⋆
                                        Eq m) ⋆ Eq mR) m7 := sep_iff.mpr ⟨m2, mR, hu, hd, hm2, rfl⟩
                                    exact load_cell32_ro (by fperm h1)
                                  sym => fsteps_nogrp; try (tactic =>
                                    refine ⟨alg.toId.toBitVec, hldHid7, ?_⟩
                                    refine rsa_wpRoInd_call_has (hint := .auto) hHUpd
                                      (fun _ m8 => (RsaHashCtxMem alg cvBs ctxPtr ⋆
                                        region mhPtr 64 ⋆ Eq m2) m8)
                                      (by
                                        dsimp only [rsaHashUpdateSpec, vals, Arg.val, lift2]
                                        rw [rsaHashAlg_ofId_toId alg]; dsimp only
                                        rw [ite_eq_right hcv0, hsext0, BitVec.add_zero]
                                        exact ⟨[], cvBs, region mhPtr 64 ⋆ Eq m2, hcvL,
                                          by simp [hcvL, hcvMax], by fperm hm7, hcvRead7,
                                          fun _ h => by
                                            simp only [List.nil_append] at h; fperm h⟩)
                                      fun _ m8 hm8 => by
                                        sym => fsteps_nogrp; tactic => exact hm8)

#assert_std3 bssl_rsa_pss_verify_tls13_cv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
