/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_verify_psk_binder`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

private theorem priorTranscriptPre_sep_extend {ro : RoState} {m m_all : Mem 64}
    {priorTrPtr : BitVec 64} {c : Tls13Cipher} {priorMsgs : List UInt8} {A : Mem 64 → Prop}
    (hp : PriorTranscriptPre ro m priorTrPtr c priorMsgs)
    (hm : (Eq m ⋆ A) m_all) :
    PriorTranscriptPre ro m_all priorTrPtr c priorMsgs := by
  rcases hp with ⟨h0, hnil⟩ | ⟨hnz, tr, bt, cid?, R_tr, htrM, htrStruct, hmd⟩
  · exact Or.inl ⟨h0, hnil⟩
  · refine Or.inr ⟨hnz, tr, bt, cid?, R_tr ⋆ A, ?_, htrStruct, hmd⟩
    have h1 := sep_mono (fun _ heq => heq ▸ htrM) hm
    fperm h1

private theorem wpRoInd_stackalloc_zero48_v {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {k : BitVec 64 → Cont rs → Expr Val Cont rs} {done : Tup Val rs → Expr Val Cont rs}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hdisj : m0.inter ro.mem = ∅)
    (hk : ∀ (p : BitVec 64) (m1 : Mem 64) (d : Cont rs),
      p ≠ 0#64 →
      m1.inter ro.mem = ∅ →
      (∀ mp, region p 48 mp → mp.inter ro.mem = ∅) →
      (region p 48 ⋆ Eq m0) m1 →
      (∀ r mo, (∃ mf, (Eq mf ⋆ region p 48) mo ∧ wpRoInd ro Γ Ψ Q X (done r) mf) → d r mo) →
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ mf, (Eq mf ⋆ region p 48) mo ∧ Q r mf)
        (fun f cs xs => X f cs xs ⋆ region p 48)
        (k p d) m1) :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 48 1 (fun p d =>
        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p, Arg.imm 8#64, ()) } fun a1 =>
            .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a1.fst)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p, Arg.imm 16#64, ()) } fun a2 =>
                .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a2.fst)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p, Arg.imm 24#64, ()) } fun a3 =>
                    .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a3.fst)
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var p, Arg.imm 32#64, ()) } fun a4 =>
                        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a4.fst)
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var p, Arg.imm 40#64, ()) } fun a5 =>
                            .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a5.fst)
                              (k p d)))))))
        done) m0 := by
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p bs _ hbs hro m_all hm_all d hd => ?_
  have hpNz : p ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hro
  have hdisjAll : m_all.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hdisj hm_all hro
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
      rename_i m1 pk6 _ hpk6 hm1 hdisj1
      have hreg : (region p 48 ⋆ Eq m0) m1 := by
        have h1 : (Eq m0 ⋆ region p 48) m1 :=
          sep_mono_r (fun _ h => ⟨pk6, by omega, h.symm⟩) hm1
        fperm h1
      have hroReg := region_inter_ro_of_mem_disj hdisj1 hreg
      exact hk p m1 d hpNz hdisj1 hroReg hreg hd

private theorem computePskBinder_len_pm (h : Tls13Hash) (prior psk ch : List UInt8) :
    (computePskBinder (pmKdf h) prior psk ch).length = h.digestLen :=
  h.hmac_length _ _

private theorem verify_binder_fail_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {pExp pLen : BitVec 64} {m mFail : Mem 64} {Q : Post [i32]} {X : XPost}
    {dLen dExp : Cont [i32]}
    (hdLen : ∀ r mo, (∃ mf, (Eq mf ⋆ region pLen 8) mo ∧
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ mf, (Eq mf ⋆ region pExp 48) mo ∧ Q r mf)
        (fun f cs xs => X f cs xs ⋆ region pExp 48)
        (.jump dExp (Arg.var r.fst, ())) mf) → dLen r mo)
    (hdExp : ∀ r mo, (∃ mf, (Eq mf ⋆ region pExp 48) mo ∧ Q r mf) → dExp r mo)
    (hmFail : (region pExp 48 ⋆ region pLen 8 ⋆ Eq m) mFail)
    (hQ80 : Q (-80#32, ()) m) :
    wpRoInd ro Γ Ψ
      (fun r mo => ∃ mf, (Eq mf ⋆ region pLen 8) mo ∧
        (fun r mo => ∃ mf, (Eq mf ⋆ region pExp 48) mo ∧ Q r mf) r mf)
      (fun f cs xs => (X f cs xs ⋆ region pExp 48) ⋆ region pLen 8)
      (.let_ { sig := [i32], code := OpCode.sext 32 64,
               args := (Arg.imm (0 : Val i32), ()) } fun a0 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pExp, Arg.var a0.fst, ()) } fun a1 =>
        .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
          (Arg.var a1.fst, Arg.imm (48 : Val i64), ()) fun _ =>
        .let_ { sig := [i32], code := OpCode.neg i32,
                args := (Arg.imm (80 : Val i32), ()) } fun neg80 =>
        .jump dLen (Arg.var neg80.fst, ())) mFail := by
  sym =>
    fsteps_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
      dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
      refine ⟨region pLen 8 ⋆ Eq m, by fperm hmFail, fun mz hmz => ?_⟩
      have hrz := bytes_At_to_region (n := 48) List.length_replicate hmz
      obtain ⟨mfL, hmfL, hRL⟩ := pop_stack_1
        (by fperm hrz : (region pLen 8 ⋆ (region pExp 48 ⋆ Eq m)) mz)
      obtain ⟨mfE, hmfE, hRE⟩ := pop_stack_1 hRL
      sym => fsteps; tactic =>
        exact ⟨mfL, hmfL, by
          dsimp only [wpRoInd, vals, Arg.val]
          exact hdExp (-80#32, ()) mfL ⟨mfE, hmfE, hRE ▸ hQ80⟩⟩

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `bssl_tls13_verify_psk_binder`. -/
public theorem bssl_tls13_verify_psk_binder_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hComp : Γ.Has "bssl_tls13_compute_psk_binder" (bsslTls13ComputePskBinderSpec ro))
    (hCtEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13VerifyPskBinderSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_verify_psk_binder_body a m Q X := by
  rintro ⟨priorTrPtr, sessPtr, chPtr, chTruncLen, binderPtr, binderLen, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13VerifyPskBinderSpec] at hPre
  unfold Func.wpRoInd bssl_tls13_verify_psk_binder_body
  by_cases hnull : sessPtr = 0#64 ∨ chPtr = 0#64 ∨ binderPtr = 0#64
  · rw [ite_eq_left hnull] at hPre
    rcases hnull with rfl | rfl | rfl
    · sym => fsteps
    · by_cases hs : sessPtr = 0#64 <;> (try subst hs) <;> sym => fsteps
    · by_cases hs : sessPtr = 0#64 <;> (try subst hs) <;>
      by_cases hc : chPtr = 0#64 <;> (try subst hc) <;> sym => fsteps
  · rw [ite_eq_right hnull] at hPre
    rcases not_or.mp hnull with ⟨hsessNz, hr1⟩
    rcases not_or.mp hr1 with ⟨hchNz, hbindNz⟩
    rcases hPre with ⟨sess, priorMsgs, chBs, binderBs, R, hdisj, hchL, hbindL, hmSess,
      ⟨R_ch, hmCh⟩, hbrBind, hMatch⟩
    sym =>
      fstep; fstep; fstep; fstep; fstep; fstep; fstep
      ftactic =>
        refine wpRoInd_stackalloc_zero48_v hNullRo hdisj
          fun pExp m1 dExp hpExpNz hdisj1 hroExp hm1 hdExp => ?_
        refine FC.Head.head_wpRoInd_stackalloc_direct (size := 8) (align := 8)
          ⟨by decide, by decide, by decide⟩
          fun pLen bsLen _ hbsLen hLenRo m2 hm2 (dLen : Cont [i32]) hdLen => ?_
        have hpLenNz : pLen ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hLenRo
        have hdisj2 : m2.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hdisj1 hm2 hLenRo
        have hroLen : ∀ ma, region pLen 8 ma → ma.inter ro.mem = ∅ := by
          rintro ma ⟨b, hb, rfl⟩; exact bytes_inter_ro_same_len hLenRo (by omega)
        dsimp only [bytes] at hm2
        obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl
          (sep_mono (fun _ h => ⟨bsLen, by rw [hbsLen]; rfl, h.symm⟩)
            (by fperm hm2 : (Eq (bsLen.At pLen) ⋆ _) m2))
        sym =>
          fsteps_nogrp; ftactic =>
            rename_i m3 _ hm3 hdisj3
            change (cell64 pLen 0#64 ⋆ Eq m1) m3 at hm3
            have hregLen3 : (region pLen 8 ⋆ region pExp 48 ⋆ Eq m) m3 := by
              have h1 : (region pLen 8 ⋆ Eq m1) m3 := cell64_eq_region_8 hm3
              have h2 := sep_mono_r (fun _ heq => heq ▸ hm1) h1
              fperm h2
            have hm3_m : (Eq m ⋆ (region pLen 8 ⋆ region pExp 48)) m3 := by fperm hregLen3
            have hstkRo : ∀ ma, (region pLen 8 ⋆ region pExp 48) ma → ma.inter ro.mem = ∅ := by
              intro ma hma
              rcases sep_iff.mp hma with ⟨ma1, ma2, rfl, _, h1, h2⟩
              refine Tls13Enc.mem_inter_empty_iff.mpr fun k hk => ?_
              rcases mem_union_iff.mp hk with hka | hkb
              · exact Tls13Enc.mem_inter_empty_iff.mp (hroLen ma1 h1) k hka
              · exact Tls13Enc.mem_inter_empty_iff.mp (hroExp ma2 h2) k hkb
            have hpopFail := fun (mFail : Mem 64)
                (hmFail : (region pExp 48 ⋆ region pLen 8 ⋆ Eq m) mFail)
                (hQ80 : Q (-80#32, ()) m) =>
              verify_binder_fail_wp hMemzero hdLen hdExp hmFail hQ80
            refine FC.Head.head_wpRoInd_call rfl (hComp _ _ _ _ ?_)
            dsimp only [bsslTls13ComputePskBinderSpec, withZeroOutLen, vals, Arg.val]
            rw [add_sext0, ite_eq_right hpLenNz]
            refine ⟨region pExp 48 ⋆ Eq m, by fperm hregLen3, fun m4 hm4 => ?_⟩
            have hreg4 : (region pExp 48 ⋆ cell64 pLen 0#64 ⋆ Eq m) m4 := by fperm hm4
            have hdisj4 : m4.inter ro.mem = ∅ :=
              inter_ro_empty_of_sep hdisj
                (by have := cell64_eq_region_8 (by fperm hreg4 : (cell64 pLen 0#64 ⋆ _) m4)
                    fperm this)
                hstkRo
            cases hcid : cipherIdToCipher? sess.cipher_id with
            | none =>
              rw [hcid] at hMatch; dsimp only at hMatch
              by_cases hlt4 : chTruncLen.toNat < 4
              · rw [ite_eq_left (Or.inr (Or.inr (Or.inl hlt4)))]
                sym => fsteps_nogrp; ftactic =>
                  exact hpopFail m4
                    (by have := cell64_eq_region_8 (by fperm hreg4 : (cell64 pLen 0#64 ⋆ _) m4)
                        fperm this) hMatch
              · rw [ite_eq_right (by intro h; rcases h with h1 | h1 | h1 | h1 | h1
                                     · exact hsessNz h1
                                     · exact hchNz h1
                                     · exact hlt4 h1
                                     · exact hpExpNz h1
                                     · exact hpLenNz h1)]
                refine ⟨sess, R ⋆ region pExp 48 ⋆ cell64 pLen 0#64, ?_, ?_⟩
                · have := sep_mono (fun _ heq => heq ▸ hmSess)
                    (by fperm hreg4 : (Eq m ⋆ _) m4)
                  fperm this
                · rw [hcid]; dsimp only
                  sym => fsteps_nogrp; ftactic =>
                    exact hpopFail m4
                      (by have := cell64_eq_region_8 (by fperm hreg4 : (cell64 pLen 0#64 ⋆ _) m4)
                          fperm this) hMatch
            | some c =>
              rw [hcid] at hMatch; dsimp only at hMatch
              by_cases hbadC : chTruncLen.toNat < 4 ∨ sess.secret_len.toNat ≠ c.hash.digestLen
              · rw [ite_eq_left hbadC] at hMatch
                by_cases hlt4 : chTruncLen.toNat < 4
                · rw [ite_eq_left (Or.inr (Or.inr (Or.inl hlt4)))]
                  sym => fsteps_nogrp; ftactic =>
                    exact hpopFail m4
                      (by have := cell64_eq_region_8 (by fperm hreg4 : (cell64 pLen 0#64 ⋆ _) m4)
                          fperm this) hMatch
                · rw [ite_eq_right (by intro h; rcases h with h1 | h1 | h1 | h1 | h1
                                       · exact hsessNz h1
                                       · exact hchNz h1
                                       · exact hlt4 h1
                                       · exact hpExpNz h1
                                       · exact hpLenNz h1)]
                  have hsecNe : sess.secret_len.toNat ≠ c.hash.digestLen :=
                    hbadC.resolve_left hlt4
                  refine ⟨sess, R ⋆ region pExp 48 ⋆ cell64 pLen 0#64, ?_, ?_⟩
                  · have := sep_mono (fun _ heq => heq ▸ hmSess)
                      (by fperm hreg4 : (Eq m ⋆ _) m4)
                    fperm this
                  · rw [hcid]; dsimp only; rw [ite_eq_left hsecNe]
                    sym => fsteps_nogrp; ftactic =>
                      exact hpopFail m4
                        (by have := cell64_eq_region_8
                              (by fperm hreg4 : (cell64 pLen 0#64 ⋆ _) m4)
                            fperm this) hMatch
              · rw [ite_eq_right hbadC] at hMatch
                rcases not_or.mp hbadC with ⟨hge4, hsecEq⟩
                rcases hMatch with ⟨hmaxHash, hPrior, hQ⟩
                rw [ite_eq_right (by intro h; rcases h with h1 | h1 | h1 | h1 | h1
                                     · exact hsessNz h1
                                     · exact hchNz h1
                                     · exact hge4 h1
                                     · exact hpExpNz h1
                                     · exact hpLenNz h1)]
                refine ⟨sess, R ⋆ region pExp 48 ⋆ cell64 pLen 0#64, ?_, ?_⟩
                · have := sep_mono (fun _ heq => heq ▸ hmSess)
                    (by fperm hreg4 : (Eq m ⋆ _) m4)
                  fperm this
                · rw [hcid]; dsimp only; rw [ite_eq_right hsecEq]
                  obtain ⟨m_rem, hm_eq, _⟩ := sep_eq_rem_intro hmSess
                  have hsp48 : region pExp 48 =
                      (region pExp c.hash.digestLen ⋆
                        region (pExp + BitVec.ofNat 64 c.hash.digestLen)
                          (48 - c.hash.digestLen)) := by
                    cases c.hash <;> exact RegionBytes.region_split_eq (by decide) (by decide)
                  have hm4_all : (Eq (sess.At sessPtr) ⋆ region pExp c.hash.digestLen ⋆
                      cell64 pLen 0#64 ⋆
                      (Eq m_rem ⋆ region (pExp + BitVec.ofNat 64 c.hash.digestLen)
                        (48 - c.hash.digestLen))) m4 := by
                    rw [hsp48] at hreg4
                    have := sep_mono (fun _ heq => heq ▸ hm_eq)
                      (by fperm hreg4 : (Eq m ⋆ _) m4)
                    fperm this
                  have hm4_ch : ∃ R_ch4, (Eq (chBs.At chPtr) ⋆ R_ch4) m4 := by
                    have := sep_mono (fun _ heq => heq ▸ hmCh)
                      (by fperm hreg4 : (Eq m ⋆ _) m4)
                    exact ⟨_, by fperm this⟩
                  have hPrior4 : PriorTranscriptPre ro m4 priorTrPtr c priorMsgs :=
                    priorTranscriptPre_sep_extend hPrior (by fperm hreg4)
                  refine ⟨priorMsgs, chBs,
                    Eq m_rem ⋆ region (pExp + BitVec.ofNat 64 c.hash.digestLen)
                      (48 - c.hash.digestLen),
                    hdisj4, hchL, hmaxHash, hm4_all, hm4_ch, hPrior4, fun m5 hm5 => ?_⟩
                  let psk := (c0ArrToByteList sess.secret).take c.hash.digestLen
                  let expBs := computePskBinder (pmKdf c.hash) priorMsgs psk chBs
                  have hexpL : expBs.length = c.hash.digestLen :=
                    computePskBinder_len_pm c.hash priorMsgs psk chBs
                  have hdlTo : (BitVec.ofNat 64 c.hash.digestLen).toNat = c.hash.digestLen := by
                    cases c.hash <;> decide
                  have hm5_m : (Eq (expBs.At pExp) ⋆
                      region (pExp + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                      cell64 pLen (BitVec.ofNat 64 c.hash.digestLen) ⋆ Eq m) m5 := by
                    have h1 : ((Eq (sess.At sessPtr) ⋆ Eq m_rem) ⋆
                        (Eq (expBs.At pExp) ⋆
                          region (pExp + BitVec.ofNat 64 c.hash.digestLen)
                            (48 - c.hash.digestLen) ⋆
                          cell64 pLen (BitVec.ofNat 64 c.hash.digestLen))) m5 := by fperm hm5
                    have h2 : (Eq m ⋆
                        (Eq (expBs.At pExp) ⋆
                          region (pExp + BitVec.ofNat 64 c.hash.digestLen)
                            (48 - c.hash.digestLen) ⋆
                          cell64 pLen (BitVec.ofNat 64 c.hash.digestLen))) m5 :=
                      sep_mono (fun _ he => (sep_eq_eq_unique he hm_eq).symm) h1
                    fperm h2
                  have hreg5 : (region pExp 48 ⋆ region pLen 8 ⋆ Eq m) m5 := by
                    have h1 := bytes_At_to_region hexpL
                      (by fperm hm5_m : (Eq (expBs.At pExp) ⋆ _) m5)
                    have h2 := cell64_eq_region_8
                      (by fperm h1 : (cell64 pLen (BitVec.ofNat 64 c.hash.digestLen) ⋆ _) m5)
                    rw [hsp48]; fperm h2
                  have hbrBind5 : BytesReadable ro m5 binderPtr binderBs :=
                    bytesReadable_sep_extend hbrBind (by fperm hreg5) hstkRo
                  sym =>
                    fstep; fstep; ftactic =>
                      refine FC.Head.wpRoInd_join_group
                        (fun (xs : Tup Val [i64]) m_in =>
                          xs.fst = (if binderBs == expBs then 1#64 else 0#64) ∧
                          (region pExp 48 ⋆ region pLen 8 ⋆ Eq m) m_in) ?_ ?_
                      · rintro _ ⟨mArg, ⟨⟩⟩ m_in ⟨rfl, hm_in⟩
                        sym =>
                          fsteps_nogrp; ftactic =>
                            refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                            refine ⟨region pLen 8 ⋆ Eq m, by fperm hm_in, fun mz hmz => ?_⟩
                            have hrz := bytes_At_to_region (n := 48) List.length_replicate hmz
                            obtain ⟨mfL, hmfL, hRL⟩ := pop_stack_1
                              (by fperm hrz : (region pLen 8 ⋆ (region pExp 48 ⋆ Eq m)) mz)
                            obtain ⟨mfE, hmfE, hRE⟩ := pop_stack_1 hRL
                            cases hbeq : (binderBs == expBs)
                            · rw [hbeq] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                              sym => fsteps; tactic =>
                                exact ⟨mfL, hmfL, by
                                  dsimp only [wpRoInd, vals, Arg.val]
                                  exact hdExp (-51#32, ()) mfL ⟨mfE, hmfE, hRE ▸ hQ⟩⟩
                            · rw [hbeq] at hQ; simp only [↓reduceIte] at hQ
                              sym => fsteps; tactic =>
                                exact ⟨mfL, hmfL, by
                                  dsimp only [wpRoInd, vals, Arg.val]
                                  exact hdExp (1#32, ()) mfL ⟨mfE, hmfE, hRE ▸ hQ⟩⟩
                      · intro Jm hJm
                        have hldLen : loadVal (roLoadMem ro.mem m5) i64 pLen =
                            some (BitVec.ofNat 64 c.hash.digestLen) := by
                          have h1 : (cell64 pLen (BitVec.ofNat 64 c.hash.digestLen) ⋆
                              (Eq (expBs.At pExp) ⋆
                                region (pExp + BitVec.ofNat 64 c.hash.digestLen)
                                  (48 - c.hash.digestLen) ⋆ Eq m)) m5 := by fperm hm5_m
                          unfold cell64 at h1
                          have h2 := loadVal_toBytes_bits (n := 64) (a := pLen)
                            (x := (BitVec.ofNat 64 c.hash.digestLen).toInt) (by decide) h1
                          rw [BitVec.ofInt_toInt] at h2
                          exact loadVal_roLoadMem_of_mem h2
                        refine FC.Head.head_wpRoInd_load rfl hldLen ?_
                        by_cases hbl : binderLen = BitVec.ofNat 64 c.hash.digestLen
                        · sym =>
                            fsteps_nogrp
                            all_goals (try (tactic => exfalso; exact absurd hbl ‹_›))
                            ftactic =>
                              refine FC.Head.head_wpRoInd_load rfl hldLen ?_
                              refine FC.Head.head_wpRoInd_call rfl (hCtEq _ _ _ _ ?_)
                              dsimp only [bsslCtMemeqSpec, vals, Arg.val]; rw [add_sext0]
                              refine ⟨binderBs, expBs, by rw [hbindL, hbl],
                                by rw [hexpL, hdlTo], hbrBind5, Or.inl ⟨_, by fperm hm5_m⟩, ?_⟩
                              sym => fsteps; tactic =>
                                refine ⟨?_, hreg5⟩
                                by_cases heq : binderBs = expBs
                                · simp [heq]
                                · simp [heq]
                        · have hne : binderBs ≠ expBs := fun heq => hbl (by
                            apply BitVec.eq_of_toNat_eq
                            rw [← hbindL, heq, hexpL, hdlTo])
                          have hbeqF : (binderBs == expBs) = false :=
                            beq_eq_false_iff_ne.mpr hne
                          sym =>
                            fsteps_nogrp
                            all_goals tactic =>
                              first
                              | exact absurd ‹_› hbl
                              | exact ⟨by rw [hbeqF]; rfl, hreg5⟩

#assert_std3 bssl_tls13_verify_psk_binder_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
