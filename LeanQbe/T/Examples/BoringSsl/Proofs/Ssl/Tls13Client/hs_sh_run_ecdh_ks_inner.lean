/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `hs_sh_run_ecdh_ks_inner`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.Crypto.X25519
open scoped LeanQbe.T.FC

private theorem wpRoInd_call_q {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : S (vals args) m Q' X)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨Q', X, hS _ _ _ _ hpre, hcont, fun _ _ _ _ hx => hx⟩

/-- Focus 3 disjoint fields `(off1, n1) < (off2, n2) < (off3, n3)` inside `hs.At hsPtr`, allowing
field 2 to be overwritten to `w2` while fields 1 and 3 remain untouched. -/
private theorem hs_focus_3_fields {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    {off1 n1 off2 n2 off3 n3 : Nat} {v1 v2 v3 : List UInt8}
    (h12 : off1 + n1 ≤ off2) (h23 : off2 + n2 ≤ off3) (h3 : off3 + n3 ≤ 2752)
    (hs1 : (hs.toBytes.drop off1).take n1 = v1)
    (hs2 : (hs.toBytes.drop off2).take n2 = v2)
    (hs3 : (hs.toBytes.drop off3).take n3 = v3)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    ∃ R3 : Mem 64 → Prop,
      (Eq (v1.At (hsPtr + BitVec.ofNat 64 off1)) ⋆
        Eq (v2.At (hsPtr + BitVec.ofNat 64 off2)) ⋆
        Eq (v3.At (hsPtr + BitVec.ofNat 64 off3)) ⋆ R3) m ∧
      ∀ (w2 : List UInt8) (hs' : SSL_HANDSHAKE) (m' : Mem 64),
        w2.length = n2 →
        hs.toBytes.take off2 ++ w2 ++ hs.toBytes.drop (off2 + n2) = hs'.toBytes →
        (Eq (v1.At (hsPtr + BitVec.ofNat 64 off1)) ⋆
          Eq (w2.At (hsPtr + BitVec.ofNat 64 off2)) ⋆
          Eq (v3.At (hsPtr + BitVec.ofNat 64 off3)) ⋆ R3) m' →
        (Eq (hs'.At hsPtr) ⋆ R) m' := by
  have hlen : hs.toBytes.length = 2752 := SSL_HANDSHAKE.toBytes_length hs
  have hf2 := hs_focus_field (off := off2) (n := n2) (by omega) hs2 hm
  have hpreL : (hs.toBytes.take off2).length = off2 := List.length_take_of_le (by omega)
  have hpreSl : ((hs.toBytes.take off2).drop off1).take n1 = v1 := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), hs1]
  have hsufL : (hs.toBytes.drop (off2 + n2)).length = 2752 - (off2 + n2) := by
    rw [List.length_drop, hlen]
  have hsufSl : ((hs.toBytes.drop (off2 + n2)).drop (off3 - (off2 + n2))).take n3 = v3 := by
    rw [List.drop_drop, show off2 + n2 + (off3 - (off2 + n2)) = off3 by omega, hs3]
  obtain ⟨m2, mF, hu, hd, rfl, hF⟩ := sep_iff.mp hf2
  unfold hsFieldFrame at hF
  obtain ⟨mPS, mR, hu1, hd1, hPS, hRm⟩ := sep_iff.mp hF
  obtain ⟨mpre, msuf, hu2, hd2, rfl, rfl⟩ := sep_iff.mp hPS
  have hpreF := sep_slice_focus hsPtr (hs.toBytes.take off2) off2 off1 n1 emp
    ((hs.toBytes.take off2).At hsPtr) hpreL (by omega) (by omega) (by rw [sep_emp])
  rw [hpreSl] at hpreF
  have hsufF := sep_slice_focus (hsPtr + BitVec.ofNat 64 off2 + BitVec.ofNat 64 n2)
    (hs.toBytes.drop (off2 + n2)) (2752 - (off2 + n2)) (off3 - (off2 + n2)) n3 emp
    ((hs.toBytes.drop (off2 + n2)).At _) hsufL (by omega) (by omega) (by rw [sep_emp])
  rw [hsufSl] at hsufF
  have hoff3Eq : hsPtr + BitVec.ofNat 64 off2 + BitVec.ofNat 64 n2 +
      BitVec.ofNat 64 (off3 - (off2 + n2)) = hsPtr + BitVec.ofNat 64 off3 := by
    rw [bv64_add_ofNat, bv64_add_ofNat, show off2 + (n2 + (off3 - (off2 + n2))) = off3 by omega]
  rw [hoff3Eq] at hsufF
  let Rpre : Mem 64 → Prop :=
    Eq (((hs.toBytes.take off2).drop (off1 + n1)).At
      (hsPtr + BitVec.ofNat 64 off1 + BitVec.ofNat 64 n1)) ⋆
    (Eq (((hs.toBytes.take off2).take off1).At hsPtr) ⋆ emp)
  let Rsuf : Mem 64 → Prop :=
    Eq (((hs.toBytes.drop (off2 + n2)).drop (off3 - (off2 + n2) + n3)).At
      (hsPtr + BitVec.ofNat 64 off3 + BitVec.ofNat 64 n3)) ⋆
    (Eq (((hs.toBytes.drop (off2 + n2)).take (off3 - (off2 + n2))).At
      (hsPtr + BitVec.ofNat 64 off2 + BitVec.ofNat 64 n2)) ⋆ emp)
  refine ⟨Rpre ⋆ Rsuf ⋆ R, ?_, ?_⟩
  · have hcomb : (Eq (v2.At (hsPtr + BitVec.ofNat 64 off2)) ⋆
        (((Eq (v1.At (hsPtr + BitVec.ofNat 64 off1)) ⋆ Rpre) ⋆
          (Eq (v3.At (hsPtr + BitVec.ofNat 64 off3)) ⋆ Rsuf)) ⋆ R)) m :=
      sep_iff.mpr ⟨_, _, hu, hd, rfl, sep_iff.mpr ⟨_, _, hu1, hd1,
        sep_iff.mpr ⟨_, _, hu2, hd2, hpreF, hsufF⟩, hRm⟩⟩
    fperm hcomb
  · intro w2 hs' m' hw2 hset hm'
    have h1 : (Eq (w2.At (hsPtr + BitVec.ofNat 64 off2)) ⋆
        (((Eq (v1.At (hsPtr + BitVec.ofNat 64 off1)) ⋆ Rpre) ⋆
          (Eq (v3.At (hsPtr + BitVec.ofNat 64 off3)) ⋆ Rsuf)) ⋆ R)) m' := by fperm hm'
    obtain ⟨a, b, hua, hda, ha, hb⟩ := sep_iff.mp h1
    obtain ⟨b12, c2, hub, hdb, hb12, hc2⟩ := sep_iff.mp hb
    obtain ⟨b1, c1, huc, hdc, hb1, hc1⟩ := sep_iff.mp hb12
    have hv1L : v1.length = n1 := by
      rw [← hs1, List.length_take_of_le (by rw [List.length_drop, hlen]; omega)]
    have hv3L : v3.length = n3 := by
      rw [← hs3, List.length_take_of_le (by rw [List.length_drop, hlen]; omega)]
    have hpreRep : (Eq ((hs.toBytes.take off2).At hsPtr) ⋆ emp) b1 :=
      sep_slice_repack hsPtr (hs.toBytes.take off2) v1 (hs.toBytes.take off2) off2 off1 n1 emp b1
        hpreL hv1L (by omega) (by omega)
        (by
          have hsp := (List.take_append_drop off1 (hs.toBytes.take off2)).symm
          have hsp2 := (List.take_append_drop n1 ((hs.toBytes.take off2).drop off1)).symm
          rw [hpreSl, List.drop_drop] at hsp2
          rw [hsp2] at hsp; simpa [List.append_assoc] using hsp.symm) hb1
    rw [sep_emp] at hpreRep
    have hsufRep : (Eq ((hs.toBytes.drop (off2 + n2)).At
        (hsPtr + BitVec.ofNat 64 off2 + BitVec.ofNat 64 n2)) ⋆ emp) c1 :=
      sep_slice_repack (hsPtr + BitVec.ofNat 64 off2 + BitVec.ofNat 64 n2)
        (hs.toBytes.drop (off2 + n2)) v3 (hs.toBytes.drop (off2 + n2)) (2752 - (off2 + n2))
        (off3 - (off2 + n2)) n3 emp c1 hsufL hv3L (by omega) (by omega)
        (by
          let suf := hs.toBytes.drop (off2 + n2)
          have hsp := (List.take_append_drop (off3 - (off2 + n2)) suf).symm
          have hsp2 := (List.take_append_drop n3 (suf.drop (off3 - (off2 + n2)))).symm
          have hdrop : (suf.drop (off3 - (off2 + n2))).drop n3 =
              suf.drop (off3 - (off2 + n2) + n3) := by rw [List.drop_drop, Nat.add_comm]
          rw [hsufSl, hdrop] at hsp2
          rw [hsp2] at hsp
          have hdrop2 : suf.drop (off3 - (off2 + n2) + n3) =
              hs.toBytes.drop (off2 + n2 + (off3 - (off2 + n2) + n3)) := by
            dsimp only [suf]; rw [List.drop_drop]
          rw [hdrop2] at hsp
          simpa [List.append_assoc] using hsp.symm)
        (by rw [hoff3Eq]; exact hc1)
    rw [sep_emp] at hsufRep
    have hfr : (Eq (w2.At (hsPtr + BitVec.ofNat 64 off2)) ⋆ hsFieldFrame hs hsPtr off2 n2 R) m' :=
      sep_iff.mpr ⟨a, b, hua, hda, ha, sep_iff.mpr ⟨b12, c2, hub, hdb,
        sep_iff.mpr ⟨b1, c1, huc, hdc, hpreRep, hsufRep⟩, hc2⟩⟩
    exact hs_repack_field hw2 (by omega) hset hfr

/-- `hs_sh_run_ecdh_ks_inner(hs, in, in_len)` updates transcript, runs X25519 or NIST P-256 ECDH,
and initializes the TLS 1.3 early key schedule (`ksInit c none`). -/
public theorem hs_sh_run_ecdh_ks_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hP256 : Γ.Has "p256_ecdh_sec1" P256Ecc.p256EcdhSec1Spec_wp)
    (hX25519 : Γ.Has "X25519" X25519.x25519EcdhSpec_wp)
    (hInitKs : Γ.Has "bssl_tls13_init_key_schedule" (bsslTls13InitKeyScheduleSpec ro)) :
    ∀ xs m Q X, hsShRunEcdhKsInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_sh_run_ecdh_ks_inner_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X ⟨hs, bt, cid?, msg, R, hv, hdisj, hml, hm, hfb, hrest⟩
  unfold Func.wpRoInd hs_sh_run_ecdh_ks_inner_body
  dsimp only
  have htrF := hsWithTranscriptMem_focus_tr hm
  have hfb_fr : TrFrameBytesReadable ro m (hsFieldFrame hs hsPtr 48 248 R) inPtr msg := by
    unfold hsFieldFrame
    exact trFrameBytesReadable_extend_sep hfb
  rw [wpRoInd.eq_def]
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  -- Unify all transcript-update branches via `wpRoInd_call_q`
  let Q_tr : Post [i32] := fun r m1 =>
    (r.1 = 0#32 ∧ Q (-80#32, ()) m1) ∨
    (r.1 = 1#32 ∧ ∃ (hs1 : SSL_HANDSHAKE) (bt1 : BufferedTranscript) (cid1? : Option Tls13Cipher),
      hs1 = hs.set_transcript hs1.transcript ∧
      (HsWithTranscriptMem ro hsPtr hs1 bt1 cid1? ⋆ R) m1 ∧
      match hsEcdhSharedPure hs with
      | none =>
        ∀ (hs' : SSL_HANDSHAKE) (shared' : C0Arr (BitVec 8) 32) (m' : Mem 64),
          hs' = (hs.set_transcript hs'.transcript).set_ecdhe_shared shared' →
          (HsWithTranscriptMem ro hsPtr hs' bt1 cid1? ⋆ R) m' → Q (-47#32, ()) m'
      | some sh32 =>
        let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 sh32
        match cipherIdToCipher? hs.cipher_id with
        | none =>
          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
            hs' = (hs.set_transcript hs'.transcript).set_ecdhe_shared shArr →
            (HsWithTranscriptMem ro hsPtr hs' bt1 cid1? ⋆ R) m' → Q (-80#32, ()) m'
        | some c =>
          let sec0 := (Spec.ksInit c none).secret
          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
            hs' = { hs with
              transcript := hs'.transcript
              ecdhe_shared := shArr
              hash_len := BitVec.ofNat 8 c.hash.digestLen
              key_len := BitVec.ofNat 8 c.keyLen
              secret := c0ArrSetPrefix hs.secret sec0 } →
            (HsWithTranscriptMem ro hsPtr hs' bt1 cid1? ⋆ R) m' → Q (1#32, ()) m')
  refine wpRoInd_call_q (Q' := Q_tr) hTrUpd ?_ ?_
  · dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
    by_cases herr : bt.err = true
    · rw [ite_eq_left herr] at hrest
      refine ⟨bt, cid?, hs.transcript.buffer,
        (if bt.md?.isNone then TranscriptBufMem hs.transcript.buffer bt else emp) ⋆
          hsFieldFrame hs hsPtr 48 248 R, ?_⟩
      rw [ite_eq_left herr]
      exact ⟨htrF, Or.inl ⟨rfl, hrest⟩⟩
    · rw [ite_eq_right herr] at hrest
      cases hmd : bt.md? with
      | none =>
        rw [hmd] at hrest
        have hcid : cid? = none := by
          obtain ⟨htr, _⟩ := hsWithTranscriptMem_to_hs hm
          unfold TranscriptStructMem at htr; rw [hmd] at htr; exact htr.2.2.1
        subst hcid
        simp only [hmd, Option.isNone_none, ↓reduceIte] at htrF
        by_cases hov : bt.bufferCap - bt.buffer.length < msg.length
        · rw [ite_eq_left hov] at hrest
          refine ⟨bt, none, hs.transcript.buffer,
            TranscriptBufMem hs.transcript.buffer bt ⋆ hsFieldFrame hs hsPtr 48 248 R, ?_⟩
          rw [ite_eq_right herr, hmd, ite_eq_left (by rw [← hml]; exact hov)]
          refine ⟨htrF, fun m' hm' => ?_⟩
          have hbufEq : TranscriptBufMem hs.transcript.buffer bt =
              TranscriptBufMem hs.transcript.buffer { bt with md? := none, err := true } := rfl
          rw [hbufEq] at hm'
          obtain ⟨hs', _, hhs', hm1⟩ := hsWithTranscriptMem_repack_tr
            (bt' := { bt with md? := none, err := true }) (cid'? := none)
            (by simp only [Option.isNone_none, ↓reduceIte]; exact hm')
          exact Or.inl ⟨rfl, hrest hs' m' hhs' (by simpa [hmd] using hm1)⟩
        · rw [ite_eq_right hov] at hrest
          refine ⟨bt, none, hs.transcript.buffer, hsFieldFrame hs hsPtr 48 248 R, ?_⟩
          rw [ite_eq_right herr, hmd, ite_eq_right (by rw [← hml]; exact hov)]
          refine ⟨msg, hml, by unfold TranscriptStateMem; fperm htrF, hfb_fr, fun m1 hm1 => ?_⟩
          have hmd1 : (bt.update msg).2.md? = none := by
            unfold BufferedTranscript.update
            rw [ite_eq_right herr, hmd, ite_eq_right (by omega)]
          obtain ⟨hs1, _, hhs1, hm1'⟩ := hsWithTranscriptMem_repack_tr
            (bt' := (bt.update msg).2) (cid'? := none)
            (by unfold TranscriptStateMem at hm1
                simp only [hmd1, Option.isNone_none, ↓reduceIte]
                change (TranscriptStructMem ro (hsPtr + 48#64) (bt.update msg).2 none
                  hs.transcript.buffer ⋆ (TranscriptBufMem hs.transcript.buffer (bt.update msg).2 ⋆
                  hsFieldFrame hs hsPtr 48 248 R)) m1
                fperm hm1)
          exact Or.inr ⟨rfl, hs1, (bt.update msg).2, none, hhs1, hm1', hrest⟩
      | some h =>
        rw [hmd] at hrest
        rcases hrest with ⟨hmax, hrest⟩
        simp only [hmd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, emp_sep] at htrF
        refine ⟨bt, cid?, hs.transcript.buffer, hsFieldFrame hs hsPtr 48 248 R, ?_⟩
        rw [ite_eq_right herr, hmd]
        refine ⟨msg, hml, hmax, hdisj, htrF, hfb_fr, fun m1 hm1 => ?_⟩
        have hmd1 : (bt.update msg).2.md? = some h := by
          unfold BufferedTranscript.update; rw [ite_eq_right herr, hmd]
        obtain ⟨hs1, _, hhs1, hm1'⟩ := hsWithTranscriptMem_repack_tr
          (bt' := (bt.update msg).2) (cid'? := cid?)
          (by simp only [hmd1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, emp_sep]
              exact hm1)
        exact Or.inr ⟨rfl, hs1, (bt.update msg).2, cid?, hhs1, hm1', hrest⟩
  · rintro ⟨rc, ⟨⟩⟩ m1 (⟨rfl, hQ80⟩ | ⟨rfl, hs1, bt1, cid1?, hhs1, hm1, hrest1⟩)
    · exact wpRoInd_if_zero_ret80 (fun _ => hQ80) (fun h => absurd rfl h)
    · refine wpRoInd_if_zero_ret80 (fun h => absurd h (by decide)) (fun _ => ?_)
      obtain ⟨_, R1, hm_hs1, hrepack1, _⟩ := hsWithTranscriptMem_to_hs hm1
      have hgrpEq : hs1.selected_group = hs.selected_group := by rw [hhs1]; rfl
      have hcipEq : hs1.cipher_id = hs.cipher_id := by rw [hhs1]; rfl
      have hprivEq : hs1.ecdhe_private = hs.ecdhe_private := by rw [hhs1]; rfl
      have hpeerEq : hs1.peer_pubkey = hs.peer_pubkey := by rw [hhs1]; rfl
      have hpeerP256Eq : hs1.peer_ecdhe_p256 = hs.peer_ecdhe_p256 := by rw [hhs1]; rfl
      let grp : BitVec 16 := if hs.selected_group ≠ 0#16 then hs.selected_group else 29#16
      -- Join 1: `grp = (hs->selected_group != 0) ? hs->selected_group : 29` (carried as `i32`)
      refine wpRoInd_group1 (ts := [i32])
        (fun g m' => g = (BitVec.setWidth 32 grp, ()) ∧ m1 = m') ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          all_goals tactic =>
            first
            | (have hne : hs.selected_group ≠ 0#16 := fun h =>
                 ‹¬ BitVec.setWidth 32 hs1.selected_group = 0› (by rw [hgrpEq, h]; rfl)
               exact ⟨by simp only [grp, ite_eq_left hne]; rw [hgrpEq], rfl⟩)
            | (have heq : hs.selected_group = 0#16 := by
                 have : BitVec.setWidth 32 hs1.selected_group = 0 :=
                   Classical.byContradiction ‹¬ ¬ BitVec.setWidth 32 hs1.selected_group = 0›
                 have h16 : hs1.selected_group = 0#16 := (bv16_zext32_eq_iff _ 0#16).mp this
                 rwa [hgrpEq] at h16
               exact ⟨by simp [grp, heq], rfl⟩)
      · rintro _ ⟨g32, ⟨⟩⟩ _ ⟨hg, rfl⟩
        have hgEq : g32 = BitVec.setWidth 32 grp := (Prod.mk.inj hg).1
        subst hgEq
        change wpRoInd ro Γ Ψ Q X (.let_ _ _) m1
        rw [wpRoInd.eq_def]
        dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
        have htrGrp : BitVec.setWidth 16 (BitVec.setWidth 32 grp) = grp := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, bv_zext_toNat (by decide), Nat.mod_eq_of_lt grp.isLt]
        rw [htrGrp]
        -- Join 2: after ECDH (`p256_ecdh_sec1` or `X25519`), call `bssl_tls13_init_key_schedule`
        refine wpRoInd_group1 (ts := []) (fun _ m2 =>
            ∃ sh32 : List UInt8, hsEcdhSharedPure hs = some sh32 ∧
              (Eq ((hs1.set_ecdhe_shared
                (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 sh32)).At hsPtr) ⋆
                R1) m2) ?_ ?_
        · intro Jinit hJinit
          by_cases hp256 : grp = 0x0017#16
          · sym =>
              fsteps_nogrp
              all_goals (try (tactic => exfalso; rw [hp256] at *; bv_omega))
              ftactic =>
                obtain ⟨R3, hm3, hrep3⟩ := hs_focus_3_fields (off1 := 2104) (n1 := 32)
                  (off2 := 2168) (n2 := 32) (off3 := 2529) (n3 := 65)
                  (by decide) (by decide) (by decide)
                  (SSL_HANDSHAKE.slice_ecdhe_private hs1) (SSL_HANDSHAKE.slice_ecdhe_shared hs1)
                  (SSL_HANDSHAKE.slice_peer_ecdhe_p256 hs1) hm_hs1
                have hm3' : (Eq ((c0ArrToByteList hs1.ecdhe_private).At (hsPtr + 2104#64)) ⋆
                    Eq ((c0ArrToByteList hs1.peer_ecdhe_p256).At (hsPtr + 2529#64)) ⋆
                    Eq ((c0ArrToByteList hs1.ecdhe_shared).At (hsPtr + 2168#64)) ⋆ R3) m1 := by
                  fperm hm3
                refine wpRoInd_call_m hP256 ?_
                dsimp only [P256Ecc.p256EcdhSec1Spec_wp, vals, Arg.val]
                simp only [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                  BitVec.add_zero]
                refine ⟨c0ArrToByteList hs1.ecdhe_private,
                  c0ArrToByteList hs1.peer_ecdhe_p256, c0ArrToByteList hs1.ecdhe_shared, R3,
                  by rw [c0ArrToByteList_length]; decide, by rw [c0ArrToByteList_length]; decide,
                  by rw [c0ArrToByteList_length]; decide, hm3',
                  by rw [c0ArrToByteList_length]; rfl, by rw [c0ArrToByteList_length]; rfl,
                  by rw [c0ArrToByteList_length]; rfl,
                  fun rc outBs m2 houtL hrc01 hrc1 hrc0 _ hm2 => ?_⟩
                have hspecEq : hsEcdhSharedPure hs = P256Ecc.p256EcdhSec1Spec
                    (c0ArrToByteList hs1.ecdhe_private) (c0ArrToByteList hs1.peer_ecdhe_p256) := by
                  unfold hsEcdhSharedPure
                  rw [ite_eq_left hp256, hprivEq, hpeerP256Eq]
                  exact p256EcdhSec1Pure_eq_spec _ _
                have hout32 : outBs.length = 32 := by rw [houtL, c0ArrToByteList_length]
                let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 outBs
                have hshArrB : c0ArrToByteList shArr = outBs := c0ArrToByteList_ofBytes outBs hout32
                let hs2 := hs1.set_ecdhe_shared shArr
                have hset2 : hs1.toBytes.take 2168 ++ outBs ++ hs1.toBytes.drop (2168 + 32) =
                    hs2.toBytes := by
                  rw [← hshArrB]; exact SSL_HANDSHAKE.set_ecdhe_shared_toBytes hs1 shArr
                have hm2_hs : (Eq (hs2.At hsPtr) ⋆ R1) m2 :=
                  hrep3 outBs hs2 m2 hout32 hset2 (by fperm hm2)
                rcases hrc01 with rfl | rfl
                · have hnone : hsEcdhSharedPure hs = none := by
                    rw [hspecEq]; exact (hrc0 rfl (c0ArrToByteList_length _)).1
                  rw [hnone] at hrest1
                  sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | (change Q (-47#32, ()) m2
                         have hhs2_eq :
                             hs2 = (hs.set_transcript hs2.transcript).set_ecdhe_shared shArr := by
                           dsimp only [hs2]; rw [hhs1]; rfl
                         exact hrest1 hs2 shArr m2 hhs2_eq (hrepack1 hs2 m2 rfl hm2_hs))
                      | (exfalso; bv_omega)
                · have hsome : hsEcdhSharedPure hs = some outBs := by
                    rw [hspecEq]; exact (hrc1.mp rfl).2
                  sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | exact ⟨outBs, hsome, hm2_hs⟩
                      | (exfalso; bv_omega)
          · sym =>
              fsteps_nogrp
              all_goals (try (tactic =>
                exfalso; exact hp256 ((bv16_zext32_eq_iff grp 0x0017#16).mp ‹_›)))
              ftactic =>
                obtain ⟨R3, hm3, hrep3⟩ := hs_focus_3_fields (off1 := 2104) (n1 := 32)
                  (off2 := 2168) (n2 := 32) (off3 := 2200) (n3 := 32)
                  (by decide) (by decide) (by decide)
                  (SSL_HANDSHAKE.slice_ecdhe_private hs1) (SSL_HANDSHAKE.slice_ecdhe_shared hs1)
                  (SSL_HANDSHAKE.slice_peer_pubkey hs1) hm_hs1
                obtain ⟨ss, hssL, hssVal, hm3a⟩ := c0Arr32_to_array64
                  (by fperm hm3 : (Eq ((c0ArrToByteList hs1.ecdhe_private).At (hsPtr + 2104#64)) ⋆
                    (Eq ((c0ArrToByteList hs1.ecdhe_shared).At (hsPtr + 2168#64)) ⋆
                      Eq ((c0ArrToByteList hs1.peer_pubkey).At (hsPtr + 2200#64)) ⋆ R3)) m1)
                obtain ⟨out0, hout0L, _, hm3b⟩ := c0Arr32_to_array64
                  (by fperm hm3a : (Eq ((c0ArrToByteList hs1.ecdhe_shared).At (hsPtr + 2168#64)) ⋆
                    (array64 (hsPtr + 2104#64) ss ⋆
                      Eq ((c0ArrToByteList hs1.peer_pubkey).At (hsPtr + 2200#64)) ⋆ R3)) m1)
                obtain ⟨us, husL, husVal, hm3c⟩ := c0Arr32_to_array64
                  (by fperm hm3b : (Eq ((c0ArrToByteList hs1.peer_pubkey).At (hsPtr + 2200#64)) ⋆
                    (array64 (hsPtr + 2168#64) out0 ⋆ array64 (hsPtr + 2104#64) ss ⋆ R3)) m1)
                refine wpRoInd_call_m hX25519 ?_
                dsimp only [X25519.x25519EcdhSpec_wp, vals, Arg.val]
                simp only [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                  BitVec.add_zero]
                refine ⟨ss, us, out0, R3, hssL, husL, hout0L, by fperm hm3c,
                  fun rc rs m2 hrsL hrsVal hrsLt hrc01 hrc1 hrc0 hm2 => ?_⟩
                have hm2_sh := array64_4_to_bytes hrsL
                  (by fperm hm2 : (array64 (hsPtr + 2168#64) rs ⋆
                    (array64 (hsPtr + 2104#64) ss ⋆ array64 (hsPtr + 2200#64) us ⋆ R3)) m2)
                have hm2_priv := array64_4_to_bytes hssL
                  (by fperm hm2_sh : (array64 (hsPtr + 2104#64) ss ⋆
                    (Eq ((decodeBytesAux (limbsVal rs) 32).At (hsPtr + 2168#64)) ⋆
                      array64 (hsPtr + 2200#64) us ⋆ R3)) m2)
                have hm2_peer := array64_4_to_bytes husL
                  (by fperm hm2_priv : (array64 (hsPtr + 2200#64) us ⋆
                    (Eq ((decodeBytesAux (limbsVal ss) 32).At (hsPtr + 2104#64)) ⋆
                      Eq ((decodeBytesAux (limbsVal rs) 32).At (hsPtr + 2168#64)) ⋆ R3)) m2)
                have hprivBack : decodeBytesAux (limbsVal ss) 32 =
                    c0ArrToByteList hs1.ecdhe_private := by
                  rw [hssVal]
                  have hl := c0ArrToByteList_length hs1.ecdhe_private
                  have hlt := littleEndian_lt (c0ArrToByteList hs1.ecdhe_private)
                  have h := (decodeBytesAux_eq_iff
                    (littleEndian (c0ArrToByteList hs1.ecdhe_private))
                    (c0ArrToByteList hs1.ecdhe_private)).mpr
                    (by rw [hl, Nat.mod_eq_of_lt (by rwa [hl] at hlt)])
                  rwa [hl] at h
                have hpeerBack : decodeBytesAux (limbsVal us) 32 =
                    c0ArrToByteList hs1.peer_pubkey := by
                  rw [husVal]
                  have hl := c0ArrToByteList_length hs1.peer_pubkey
                  have hlt := littleEndian_lt (c0ArrToByteList hs1.peer_pubkey)
                  have h := (decodeBytesAux_eq_iff (littleEndian (c0ArrToByteList hs1.peer_pubkey))
                    (c0ArrToByteList hs1.peer_pubkey)).mpr
                    (by rw [hl, Nat.mod_eq_of_lt (by rwa [hl] at hlt)])
                  rwa [hl] at h
                rw [hprivBack, hpeerBack] at hm2_peer
                let outBs := decodeBytesAux (limbsVal rs) 32
                have hout32 : outBs.length = 32 := decodeBytesAux_length (limbsVal rs) 32
                let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 outBs
                have hshArrB : c0ArrToByteList shArr = outBs := c0ArrToByteList_ofBytes outBs hout32
                let hs2 := hs1.set_ecdhe_shared shArr
                have hset2 : hs1.toBytes.take 2168 ++ outBs ++ hs1.toBytes.drop (2168 + 32) =
                    hs2.toBytes := by
                  rw [← hshArrB]; exact SSL_HANDSHAKE.set_ecdhe_shared_toBytes hs1 shArr
                have hm2_hs : (Eq (hs2.At hsPtr) ⋆ R1) m2 :=
                  hrep3 outBs hs2 m2 hout32 hset2 (by fperm hm2_peer)
                have hrawEq : X25519.x25519Spec (c0ArrToByteList hs.ecdhe_private)
                    (c0ArrToByteList hs.peer_pubkey) = outBs := by
                  unfold X25519.x25519Spec
                  rw [← hprivEq, ← hpeerEq, ← hssVal, ← husVal, ← hrsVal,
                    ← encodeUCoordinate_of_lt_p25519 hrsLt]
                have hzeroIff : (outBs == List.replicate 32 0) = decide (limbsVal rs = 0) := by
                  dsimp only [outBs]
                  rw [encodeUCoordinate_of_lt_p25519 hrsLt]
                  exact encodeUCoordinate_eq_zero_iff hrsLt
                have hecdhUnfold : hsEcdhSharedPure hs =
                    if (outBs == List.replicate 32 0) = true then none else some outBs := by
                  unfold hsEcdhSharedPure x25519EcdhPure
                  rw [ite_eq_right hp256, c0ArrToByteList_length, c0ArrToByteList_length]
                  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                    hrawEq]
                rcases hrc01 with rfl | rfl
                · have hrz : limbsVal rs = 0 := hrc0.mp rfl
                  have hnone : hsEcdhSharedPure hs = none := by
                    rw [hecdhUnfold, hzeroIff, hrz]; rfl
                  rw [hnone] at hrest1
                  sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | (change Q (-47#32, ()) m2
                         have hhs2_eq :
                             hs2 = (hs.set_transcript hs2.transcript).set_ecdhe_shared shArr := by
                           dsimp only [hs2]; rw [hhs1]; rfl
                         exact hrest1 hs2 shArr m2 hhs2_eq (hrepack1 hs2 m2 rfl hm2_hs))
                      | (exfalso; bv_omega)
                · have hrnz : limbsVal rs ≠ 0 := hrc1.mp rfl
                  have hsome : hsEcdhSharedPure hs = some outBs := by
                    rw [hecdhUnfold, hzeroIff]; simp [hrnz]
                  sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | exact ⟨outBs, hsome, hm2_hs⟩
                      | (exfalso; bv_omega)
        · rintro _ ⟨⟩ m2 ⟨sh32, hecdh, hm2⟩
          let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 sh32
          let hs2 := hs1.set_ecdhe_shared shArr
          rw [hecdh] at hrest1
          have hhs2_eq : hs2 = (hs.set_transcript hs2.transcript).set_ecdhe_shared shArr := by
            dsimp only [hs2]; rw [hhs1]; rfl
          cases hcip : cipherIdToCipher? hs.cipher_id with
          | none =>
            rw [hcip] at hrest1
            refine wpRoInd_call_m hInitKs ?_
            dsimp only [bsslTls13InitKeyScheduleSpec, vals, Arg.val]
            rw [ite_eq_right hv.1]
            refine ⟨hs2, R1, hm2, ?_⟩
            have hcip2 : cipherIdToCipher? hs2.cipher_id = none := by
              change cipherIdToCipher? hs1.cipher_id = none; rwa [hcipEq]
            rw [hcip2]
            exact wpRoInd_if_zero_ret80
              (fun _ => hrest1 hs2 m2 hhs2_eq (hrepack1 hs2 m2 rfl hm2)) (fun h => absurd rfl h)
          | some c =>
            rw [hcip] at hrest1
            refine wpRoInd_call_m hInitKs ?_
            dsimp only [bsslTls13InitKeyScheduleSpec, vals, Arg.val]
            rw [ite_eq_right hv.1]
            refine ⟨hs2, R1, hm2, ?_⟩
            have hcip2 : cipherIdToCipher? hs2.cipher_id = some c := by
              change cipherIdToCipher? hs1.cipher_id = some c; rwa [hcipEq]
            rw [hcip2]; dsimp only; rw [ite_eq_right (fun h => h.1 rfl)]
            intro m3 hm3
            refine wpRoInd_if_zero_ret80 (fun h => absurd h (by decide)) (fun _ => ?_)
            let hs3 := ((hs2.set_hash_len (BitVec.ofNat 8 c.hash.digestLen)).set_key_len
              (BitVec.ofNat 8 c.keyLen)).set_secret
              (c0ArrSetPrefix hs2.secret (Spec.ksInit c none).secret)
            have hhs3_eq : hs3 = { hs with
                transcript := hs3.transcript
                ecdhe_shared := shArr
                hash_len := BitVec.ofNat 8 c.hash.digestLen
                key_len := BitVec.ofNat 8 c.keyLen
                secret := c0ArrSetPrefix hs.secret (Spec.ksInit c none).secret } := by
              dsimp only [hs3, hs2]; rw [hhs1]; rfl
            exact hrest1 hs3 m3 hhs3_eq (hrepack1 hs3 m3 rfl hm3)

#assert_std3 hs_sh_run_ecdh_ks_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
