/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stack-Framing Lemmas for Composed `Tls13Client` Specs (`Proofs.Ssl.Tls13Client.Frame`)

Frames the composed inner specifications (`hsShHandleHrrInnerSpec`, `hsShInstallKeysInnerSpec`,
`hsSfInstallAppSpec`, and their components) with arbitrary `ro.mem`-disjoint stack frames `S`,
enabling clean tail-call composition inside `stackalloc`-scoped callers
(`hs_step_server_hello_inner`, `hs_step_server_finished_inner`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open scoped LeanQbe.T.FC

private theorem frame_disj_ro {ro : RoState} {m m_all : Mem 64} {S : Mem 64 → Prop}
    (hdisj : m.inter ro.mem = ∅) (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅)
    (hm_all : (Eq m ⋆ S) m_all) : m_all.inter ro.mem = ∅ := by
  obtain ⟨_, m2, hu, hd, rfl, hS⟩ := sep_iff.mp hm_all
  exact sep_inter_ro_empty hdisj (hS_ro m2 hS) (sep_iff.mpr ⟨m, m2, hu, hd, rfl, rfl⟩)

private theorem frame_extend_sep {A R S : Mem 64 → Prop} {m m_all : Mem 64}
    (hm : (A ⋆ R) m) (hm_all : (Eq m ⋆ S) m_all) : (A ⋆ (R ⋆ S)) m_all := by
  obtain ⟨_, m2, hu, hd, rfl, hS⟩ := sep_iff.mp hm_all
  have h0 : ((A ⋆ R) ⋆ S) m_all := sep_iff.mpr ⟨m, m2, hu, hd, hm, hS⟩
  fperm h0

private theorem frame_tfbr {ro : RoState} {m m_all : Mem 64} {R S : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hfb : TrFrameBytesReadable ro m R p bs) : TrFrameBytesReadable ro m_all (R ⋆ S) p bs := by
  intro mr hmr
  obtain ⟨m1, m2, hu, hd, hR, _⟩ := sep_iff.mp hmr
  obtain ⟨R', h'⟩ := hfb m1 hR
  have h0 : ((Eq (bs.At p) ⋆ R') ⋆ Eq m2) mr := sep_iff.mpr ⟨m1, m2, hu, hd, h', rfl⟩
  exact ⟨R' ⋆ Eq m2, by fperm h0⟩

private theorem frame_lift_post {P R S : Mem 64 → Prop} {Q Q_all : Post [i32]} {rc : BitVec 32}
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hQ : ∀ m', (P ⋆ R) m' → Q (rc, ()) m') :
    ∀ m_out, (P ⋆ (R ⋆ S)) m_out → Q_all (rc, ()) m_out := fun m_out hout => by
  have h0 : ((P ⋆ R) ⋆ S) m_out := by fperm hout
  obtain ⟨m', ms, hu, hd, hm', hS⟩ := sep_iff.mp h0
  exact hdone _ m_out ⟨m', sep_iff.mpr ⟨m', ms, hu, hd, rfl, hS⟩, hQ m' hm'⟩

public theorem hsShHandleHrrInnerSpec_frame {ro : RoState}
    {args : Tup Val [i64, i16, i16, i64, i64, i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsShHandleHrrInnerSpec ro args m Q X) :
    hsShHandleHrrInnerSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, cipher, group, ksLen, inPtr, inLen, ⟨⟩⟩
  rcases hspec with ⟨hs, bt, cid?, msg, R, hv, hdisj, hml, h42, hm, hfb, hrest⟩
  have hdisj_all := frame_disj_ro hdisj hS_ro hm_all
  refine ⟨hs, bt, cid?, msg, R ⋆ S, hv, hdisj_all, hml, h42,
    frame_extend_sep hm hm_all, frame_tfbr hfb, ?_⟩
  by_cases hst : hs.state = 2#32 ∨ hs.hrr_received ≠ 0#8
  · rw [ite_eq_left hst] at hrest ⊢; exact hdone _ m_all ⟨m, hm_all, hrest⟩
  · rw [ite_eq_right hst] at hrest ⊢
    rcases hrest with ⟨hwf, hrest⟩
    refine ⟨hwf, ?_⟩
    cases hck : extractHrrCookiePure msg with
    | none =>
      rw [hck] at hrest
      exact fun hs' m_out heq hout => frame_lift_post hdone (hrest hs' · heq) m_out hout
    | some ckOpt =>
      rw [hck] at hrest; dsimp only at hrest ⊢
      let ch1Grp : BitVec 16 := if hs.selected_group ≠ 0#16 then hs.selected_group else 0x001d#16
      let policyBad : Bool :=
        if group == 0#16 then ckOpt.isNone
        else ksLen != 0#64 || (group != 0x001d#16 && group != 0x0017#16) ||
          (hs.ch1_sent != 0#8 && group == ch1Grp)
      by_cases hbad : policyBad = true
      · rw [ite_eq_left hbad] at hrest ⊢; exact frame_lift_post hdone hrest
      · rw [ite_eq_right hbad] at hrest ⊢
        cases hcip : cipherIdToCipher? cipher with
        | none => rw [hcip] at hrest; exact frame_lift_post hdone hrest
        | some c =>
          rw [hcip] at hrest
          rcases hrest with ⟨hmdRo, hrest⟩
          refine ⟨hmdRo, ?_⟩
          by_cases herr : bt.err = true ∨ (bt.md?.isSome = true ∧ cid? ≠ some c)
          · rw [ite_eq_left herr] at hrest ⊢; exact frame_lift_post hdone hrest
          · rw [ite_eq_right herr] at hrest ⊢
            rcases hrest with ⟨hro, hbuf, h1, h2, hQ⟩
            refine ⟨hro, hbuf, h1, h2, fun hs' m_out heq hout => ?_⟩
            obtain ⟨m1, m2, hu, hd, h1m, h2m⟩ := sep_iff.mp hout
            obtain ⟨mR, mS, hu3, hd3, hRm, hSm⟩ := sep_iff.mp h2m
            have h0 : ((Eq m1 ⋆ Eq mR) ⋆ Eq mS) m_out := by
              have ha : (Eq m1 ⋆ (Eq mR ⋆ Eq mS)) m_out :=
                sep_iff.mpr ⟨m1, m2, hu, hd, rfl, sep_iff.mpr ⟨mR, mS, hu3, hd3, rfl, rfl⟩⟩
              fperm ha
            obtain ⟨m', _, hu', hd', hm', rfl⟩ := sep_iff.mp h0
            refine hdone _ m_out ⟨m', sep_iff.mpr ⟨m', mS, hu', hd', rfl, hSm⟩,
              hQ hs' m' heq ?_⟩
            obtain ⟨_, _, hua, hda, rfl, rfl⟩ := sep_iff.mp hm'
            exact sep_iff.mpr ⟨m1, mR, hua, hda, h1m, hRm⟩

public theorem hsShRunEcdhKsInnerSpec_frame {ro : RoState} {args : Tup Val [i64, i64, i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsShRunEcdhKsInnerSpec ro args m Q X) :
    hsShRunEcdhKsInnerSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, inPtr, inLen, ⟨⟩⟩
  rcases hspec with ⟨hs, bt, cid?, msg, R, hv, hdisj, hml, hm, hfb, hrest⟩
  have hdisj_all := frame_disj_ro hdisj hS_ro hm_all
  refine ⟨hs, bt, cid?, msg, R ⋆ S, hv, hdisj_all, hml,
    frame_extend_sep hm hm_all, frame_tfbr hfb, ?_⟩
  by_cases herr : bt.err = true
  · rw [ite_eq_left herr] at hrest ⊢; exact hdone _ m_all ⟨m, hm_all, hrest⟩
  · rw [ite_eq_right herr] at hrest ⊢
    cases hmd : bt.md? with
    | none =>
      rw [hmd] at hrest
      by_cases hov : bt.bufferCap - bt.buffer.length < msg.length
      · rw [ite_eq_left hov] at hrest ⊢
        exact fun hs' m_out heq => frame_lift_post hdone (hrest hs' · heq) m_out
      · rw [ite_eq_right hov] at hrest ⊢
        cases hecdh : hsEcdhSharedPure hs with
        | none =>
          rw [hecdh] at hrest
          exact fun hs' sh' m_out heq => frame_lift_post hdone (hrest hs' sh' · heq) m_out
        | some sh32 =>
          rw [hecdh] at hrest
          cases hcip : cipherIdToCipher? hs.cipher_id with
          | none =>
            rw [hcip] at hrest
            exact fun hs' m_out heq => frame_lift_post hdone (hrest hs' · heq) m_out
          | some c =>
            rw [hcip] at hrest
            exact fun hs' m_out heq => frame_lift_post hdone (hrest hs' · heq) m_out
    | some h =>
      rw [hmd] at hrest
      rcases hrest with ⟨hmax, hrest⟩
      refine ⟨hmax, ?_⟩
      cases hecdh : hsEcdhSharedPure hs with
      | none =>
        rw [hecdh] at hrest
        exact fun hs' sh' m_out heq => frame_lift_post hdone (hrest hs' sh' · heq) m_out
      | some sh32 =>
        rw [hecdh] at hrest
        cases hcip : cipherIdToCipher? hs.cipher_id with
        | none =>
          rw [hcip] at hrest
          exact fun hs' m_out heq => frame_lift_post hdone (hrest hs' · heq) m_out
        | some c =>
          rw [hcip] at hrest
          exact fun hs' m_out heq => frame_lift_post hdone (hrest hs' · heq) m_out

public theorem hsShSetReadInnerSpec_frame {ro : RoState} {args : Tup Val [i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsShSetReadInnerSpec ro args m Q X) :
    hsShSetReadInnerSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, ⟨⟩⟩
  rcases hspec with ⟨hs, bt, cid?, R, hv, hdisj, hm, htr, hrest⟩
  have hdisj_all := frame_disj_ro hdisj hS_ro hm_all
  refine ⟨hs, bt, cid?, R ⋆ S, hv, hdisj_all, frame_extend_sep hm hm_all, htr, ?_⟩
  cases hcip : cipherIdToCipher? hs.cipher_id with
  | none => rw [hcip] at hrest; exact hdone _ m_all ⟨m, hm_all, hrest⟩
  | some c =>
    rw [hcip] at hrest
    rcases hrest with ⟨hhl, hrest⟩
    refine ⟨hhl, ?_⟩
    cases hgh : bt.getHash with
    | none => rw [hgh] at hrest; exact frame_lift_post hdone hrest
    | some th =>
      rw [hgh] at hrest
      rcases hrest with ⟨hmd, hpm, haead, hrest⟩
      refine ⟨hmd, hpm, haead, ?_⟩
      by_cases hkl : hs.key_len.toNat ≠ c.keyLen
      · rw [ite_eq_left hkl] at hrest ⊢; exact frame_lift_post hdone hrest
      · rw [ite_eq_right hkl] at hrest ⊢
        exact fun actx' m_out hinv hp1 hp2 =>
          frame_lift_post hdone (hrest actx' · hinv hp1 hp2) m_out

public theorem hsShSetWriteInnerSpec_frame {ro : RoState} {args : Tup Val [i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsShSetWriteInnerSpec ro args m Q X) :
    hsShSetWriteInnerSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, ⟨⟩⟩
  rcases hspec with ⟨hs, R, hv, hdisj, hpm, hm, hrest⟩
  have hdisj_all := frame_disj_ro hdisj hS_ro hm_all
  refine ⟨hs, R ⋆ S, hv, hdisj_all, hpm, frame_extend_sep hm hm_all, ?_⟩
  cases hcip : cipherIdToCipher? hs.cipher_id with
  | none => rw [hcip] at hrest; exact hdone _ m_all ⟨m, hm_all, hrest⟩
  | some c =>
    rw [hcip] at hrest
    rcases hrest with ⟨hhl, haead, hrest⟩
    refine ⟨hhl, haead, ?_⟩
    by_cases hkl : hs.key_len.toNat ≠ c.keyLen
    · rw [ite_eq_left hkl] at hrest ⊢; exact frame_lift_post hdone hrest
    · rw [ite_eq_right hkl] at hrest ⊢
      exact fun actx' m_out hinv hp1 hp2 => frame_lift_post hdone (hrest actx' · hinv hp1 hp2) m_out

public theorem hsShInstallKeysInnerSpec_frame {ro : RoState} {args : Tup Val [i64, i64, i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsShInstallKeysInnerSpec ro args m Q X) :
    hsShInstallKeysInnerSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, inPtr, inLen, ⟨⟩⟩
  unfold hsShInstallKeysInnerSpec at hspec ⊢
  refine hsShRunEcdhKsInnerSpec_frame hS_ro hm_all ?_ hspec
  rintro ⟨rc1, ⟨⟩⟩ m_out1 ⟨m1, hm_out1, h1⟩
  dsimp only at h1 ⊢
  by_cases hne : rc1 ≠ 1#32
  · rw [ite_eq_left hne] at h1 ⊢; exact hdone _ m_out1 ⟨m1, hm_out1, h1⟩
  · rw [ite_eq_right hne] at h1 ⊢
    refine hsShSetReadInnerSpec_frame hS_ro hm_out1 ?_ h1
    rintro ⟨rc2, ⟨⟩⟩ m_out2 ⟨m2, hm_out2, h2⟩
    dsimp only at h2 ⊢
    by_cases hne2 : rc2 ≠ 1#32
    · rw [ite_eq_left hne2] at h2 ⊢; exact hdone _ m_out2 ⟨m2, hm_out2, h2⟩
    · rw [ite_eq_right hne2] at h2 ⊢
      exact hsShSetWriteInnerSpec_frame hS_ro hm_out2 hdone h2

public theorem hsSfDeriveAppSpec_frame {ro : RoState} {args : Tup Val [i64, i64, i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsSfDeriveAppSpec ro args m Q X) :
    hsSfDeriveAppSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, outPtr, outLenPtr, ⟨⟩⟩
  rcases hspec with ⟨hs, bt, cid?, R, hv, hdisj, hrest⟩
  have hdisj_all := frame_disj_ro hdisj hS_ro hm_all
  refine ⟨hs, bt, cid?, R ⋆ S, hv, hdisj_all, ?_⟩
  cases hcip : cipherIdToCipher? hs.cipher_id with
  | none =>
    rw [hcip] at hrest
    rcases hrest with ⟨hm, hQ⟩
    exact ⟨frame_extend_sep hm hm_all, frame_lift_post hdone hQ⟩
  | some c =>
    rw [hcip] at hrest
    rcases hrest with ⟨hhl, hm, hrest⟩
    have hm_ext : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆
        region outPtr ((if hs.cert_request_seen ≠ 0#8 then 8 else 0) + 4 + c.hash.digestLen) ⋆
        region outLenPtr 8 ⋆ (R ⋆ S)) m_all := by
      obtain ⟨_, m2, hu, hd, rfl, hS⟩ := sep_iff.mp hm_all
      have h0 : ((HsWithTranscriptMem ro hsPtr hs bt cid? ⋆
          region outPtr ((if hs.cert_request_seen ≠ 0#8 then 8 else 0) + 4 + c.hash.digestLen) ⋆
          region outLenPtr 8 ⋆ R) ⋆ S) m_all := sep_iff.mpr ⟨m, m2, hu, hd, hm, hS⟩
      fperm h0
    refine ⟨hhl, hm_ext, ?_⟩
    cases hgh : bt.getHash with
    | none =>
      rw [hgh] at hrest; dsimp only at hrest ⊢
      intro m_out hout
      obtain ⟨m1, m2, hu, hd, h1m, h2m⟩ := sep_iff.mp hout
      obtain ⟨mR, mS, hu4, hd4, hRm, hSm⟩ := sep_iff.mp h2m
      have h0 : ((Eq m1 ⋆ Eq mR) ⋆ Eq mS) m_out := by
        have ha : (Eq m1 ⋆ (Eq mR ⋆ Eq mS)) m_out :=
          sep_iff.mpr ⟨m1, m2, hu, hd, rfl, sep_iff.mpr ⟨mR, mS, hu4, hd4, rfl, rfl⟩⟩
        fperm ha
      obtain ⟨m', _, hu', hd', hm', rfl⟩ := sep_iff.mp h0
      refine hdone _ m_out ⟨m', sep_iff.mpr ⟨m', mS, hu', hd', rfl, hSm⟩, hrest m' ?_⟩
      obtain ⟨_, _, hua, hda, rfl, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨m1, mR, hua, hda, h1m, hRm⟩
    | some th =>
      rw [hgh] at hrest; dsimp only at hrest ⊢
      rcases hrest with ⟨hmd, hmax, hQ⟩
      refine ⟨hmd, hmax, fun hs' m_out heq hout => ?_⟩
      obtain ⟨m1, m2, hu, hd, h1m, h2m⟩ := sep_iff.mp hout
      obtain ⟨mR, mS, hu4, hd4, hRm, hSm⟩ := sep_iff.mp h2m
      have h0 : ((Eq m1 ⋆ Eq mR) ⋆ Eq mS) m_out := by
        have ha : (Eq m1 ⋆ (Eq mR ⋆ Eq mS)) m_out :=
          sep_iff.mpr ⟨m1, m2, hu, hd, rfl, sep_iff.mpr ⟨mR, mS, hu4, hd4, rfl, rfl⟩⟩
        fperm ha
      obtain ⟨m', _, hu', hd', hm', rfl⟩ := sep_iff.mp h0
      refine hdone _ m_out ⟨m', sep_iff.mpr ⟨m', mS, hu', hd', rfl, hSm⟩, hQ hs' m' heq ?_⟩
      obtain ⟨_, _, hua, hda, rfl, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨m1, mR, hua, hda, h1m, hRm⟩

public theorem bsslTls13DeriveResumptionSecretSpec_frame {ro : RoState} {args : Tup Val [i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : bsslTls13DeriveResumptionSecretSpec ro args m Q X) :
    bsslTls13DeriveResumptionSecretSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, ⟨⟩⟩
  rcases hspec with ⟨hs, bt, cid?, R, hv, hdisj, hm, htr, hrest⟩
  have hdisj_all := frame_disj_ro hdisj hS_ro hm_all
  refine ⟨hs, bt, cid?, R ⋆ S, hv, hdisj_all, frame_extend_sep hm hm_all, htr, ?_⟩
  cases hgh : bt.getHash with
  | none => rw [hgh] at hrest; exact hdone _ m_all ⟨m, hm_all, hrest⟩
  | some th =>
    rw [hgh] at hrest; dsimp only at hrest ⊢
    by_cases h48 : 48 < hs.hash_len.toNat
    · rw [ite_eq_left h48] at hrest ⊢; exact hdone _ m_all ⟨m, hm_all, hrest⟩
    · rw [ite_eq_right h48] at hrest ⊢
      cases hcip : cipherIdToCipher? hs.cipher_id with
      | none => rw [hcip] at hrest; exact hdone _ m_all ⟨m, hm_all, hrest⟩
      | some c =>
        rw [hcip] at hrest
        rcases hrest with ⟨hmd, hQ⟩
        exact ⟨hmd, frame_lift_post hdone hQ⟩

public theorem hsSfSetReadSpec_frame {ro : RoState} {args : Tup Val [i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsSfSetReadSpec ro args m Q X) :
    hsSfSetReadSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, ⟨⟩⟩
  rcases hspec with ⟨hs, R, hv, hdisj, hpm, hm, hrest⟩
  have hdisj_all := frame_disj_ro hdisj hS_ro hm_all
  refine ⟨hs, R ⋆ S, hv, hdisj_all, hpm, frame_extend_sep hm hm_all, ?_⟩
  cases hcip : cipherIdToCipher? hs.cipher_id with
  | none => rw [hcip] at hrest; exact hdone _ m_all ⟨m, hm_all, hrest⟩
  | some c =>
    rw [hcip] at hrest
    rcases hrest with ⟨hhl, haead, hrest⟩
    refine ⟨hhl, haead, ?_⟩
    by_cases hkl : hs.key_len.toNat ≠ c.keyLen
    · rw [ite_eq_left hkl] at hrest ⊢; exact frame_lift_post hdone hrest
    · rw [ite_eq_right hkl] at hrest ⊢
      exact fun actx' m_out hinv hp1 hp2 => frame_lift_post hdone (hrest actx' · hinv hp1 hp2) m_out

public theorem hsSfSetWriteSpec_frame {ro : RoState} {args : Tup Val [i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsSfSetWriteSpec ro args m Q X) :
    hsSfSetWriteSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, ⟨⟩⟩
  rcases hspec with ⟨hs, R, hv, hdisj, hpm, hm, hrest⟩
  have hdisj_all := frame_disj_ro hdisj hS_ro hm_all
  refine ⟨hs, R ⋆ S, hv, hdisj_all, hpm, frame_extend_sep hm hm_all, ?_⟩
  cases hcip : cipherIdToCipher? hs.cipher_id with
  | none => rw [hcip] at hrest; exact hdone _ m_all ⟨m, hm_all, hrest⟩
  | some c =>
    rw [hcip] at hrest
    rcases hrest with ⟨hhl, haead, hrest⟩
    refine ⟨hhl, haead, ?_⟩
    by_cases hkl : hs.key_len.toNat ≠ c.keyLen
    · rw [ite_eq_left hkl] at hrest ⊢; exact frame_lift_post hdone hrest
    · rw [ite_eq_right hkl] at hrest ⊢
      exact fun actx' m_out hinv hp1 hp2 => frame_lift_post hdone (hrest actx' · hinv hp1 hp2) m_out

public theorem hsSfInstallAppSpec_frame {ro : RoState} {args : Tup Val [i64, i64, i64]}
    {m m_all : Mem 64} {S : Mem 64 → Prop} {Q Q_all : Post [i32]} {X X_all : XPost}
    (hS_ro : ∀ ms, S ms → ms.inter ro.mem = ∅) (hm_all : (Eq m ⋆ S) m_all)
    (hdone : ∀ r m_out, (∃ m', (Eq m' ⋆ S) m_out ∧ Q r m') → Q_all r m_out)
    (hspec : hsSfInstallAppSpec ro args m Q X) :
    hsSfInstallAppSpec ro args m_all Q_all X_all := by
  rcases args with ⟨hsPtr, outPtr, outLenPtr, ⟨⟩⟩
  unfold hsSfInstallAppSpec at hspec ⊢
  refine hsSfDeriveAppSpec_frame hS_ro hm_all ?_ hspec
  rintro ⟨rc1, ⟨⟩⟩ m_out1 ⟨m1, hm_out1, h1⟩
  dsimp only at h1 ⊢
  by_cases hne : rc1 ≠ 1#32
  · rw [ite_eq_left hne] at h1 ⊢; exact hdone _ m_out1 ⟨m1, hm_out1, h1⟩
  · rw [ite_eq_right hne] at h1 ⊢
    refine bsslTls13DeriveResumptionSecretSpec_frame hS_ro hm_out1 ?_ h1
    rintro ⟨resOk, ⟨⟩⟩ m_out2 ⟨m2, hm_out2, h2⟩
    dsimp only at h2 ⊢
    by_cases h0 : resOk = 0#32
    · rw [ite_eq_left h0] at h2 ⊢; exact hdone _ m_out2 ⟨m2, hm_out2, h2⟩
    · rw [ite_eq_right h0] at h2 ⊢
      refine hsSfSetReadSpec_frame hS_ro hm_out2 ?_ h2
      rintro ⟨rc2, ⟨⟩⟩ m_out3 ⟨m3, hm_out3, h3⟩
      dsimp only at h3 ⊢
      by_cases hne2 : rc2 ≠ 1#32
      · rw [ite_eq_left hne2] at h3 ⊢; exact hdone _ m_out3 ⟨m3, hm_out3, h3⟩
      · rw [ite_eq_right hne2] at h3 ⊢
        exact hsSfSetWriteSpec_frame hS_ro hm_out3 hdone h3

#assert_std3 hsShHandleHrrInnerSpec_frame
#assert_std3 hsShRunEcdhKsInnerSpec_frame
#assert_std3 hsShSetReadInnerSpec_frame
#assert_std3 hsShSetWriteInnerSpec_frame
#assert_std3 hsShInstallKeysInnerSpec_frame
#assert_std3 hsSfDeriveAppSpec_frame
#assert_std3 bsslTls13DeriveResumptionSecretSpec_frame
#assert_std3 hsSfSetReadSpec_frame
#assert_std3 hsSfSetWriteSpec_frame
#assert_std3 hsSfInstallAppSpec_frame

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
