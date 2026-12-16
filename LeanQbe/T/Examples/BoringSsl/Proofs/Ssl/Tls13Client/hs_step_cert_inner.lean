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
# WP Soundness Proof for `hs_step_cert_inner`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem capture_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m_cur : Mem 64} {P : Mem 64 → Prop}
    (hP : P m_cur) (h : ∀ m1, P m1 → wpRoInd ro Γ Ψ Q X e m1) :
    wpRoInd ro Γ Ψ Q X e m_cur := h m_cur hP

private theorem wpRoInd_call_q {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : S (vals args) m Q' X)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨Q', X, hS _ _ _ _ hpre, hcont, fun _ _ _ _ hx => hx⟩

private theorem parseCertEntriesAux_err_ne_zero :
    ∀ fuel msg scan acc al, parseCertEntriesAux fuel msg scan acc = .error al → al ≠ 0
  | 0, msg, scan, acc, al, h => by
    unfold parseCertEntriesAux at h
    split at h; cases h; cases h; decide
  | fuel + 1, msg, scan, acc, al, h => by
    unfold parseCertEntriesAux at h
    split at h
    · split at h; cases h; cases h; decide
    · split at h
      · cases h; decide
      · dsimp only at h
        split at h
        · cases h; decide
        · split at h
          · cases h; decide
          · split at h
            · split at h
              · cases h; decide
              · split at h
                · cases h; decide
                · cases h; decide
            · exact parseCertEntriesAux_err_ne_zero fuel msg _ _ al h

private theorem parseCertMsgBody_err_ne_zero {msg : List UInt8} {al : UInt8}
    (h : parseCertMsgBody msg = .error al) : al ≠ 0 := by
  unfold parseCertMsgBody at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · dsimp only at h
      split at h
      · cases h; decide
      · exact parseCertEntriesAux_err_ne_zero _ _ _ _ al h

private theorem verifyPeerCertChainAux_err_ne_zero :
    ∀ entries count target curPk al,
      verifyPeerCertChainAux entries count target curPk = .error al → al ≠ 0
  | _, _, 0, _, _, h => by unfold verifyPeerCertChainAux at h; cases h
  | entries, count, target + 1, curPk, al, h => by
    unfold verifyPeerCertChainAux at h; dsimp only at h
    split at h
    · exact verifyPeerCertChainAux_err_ne_zero entries count target _ al h
    · split at h
      · cases h; decide
      · split at h <;> (cases h; decide)

private theorem verifyPeerCertChainFull_err_ne_zero {entries : List (List UInt8)}
    {rootPk : List UInt8} {al : UInt8}
    (h : verifyPeerCertChainFull entries rootPk = .error al) : al ≠ 0 := by
  unfold verifyPeerCertChainFull at h
  split at h
  · cases h; decide
  · exact verifyPeerCertChainAux_err_ne_zero _ _ _ _ al h

/-- `hs_step_cert_inner(hs, in, in_len, mtype)` handles optional `CertificateRequest` (`state = 4,
mtype = 13`), rejects non-`Certificate` (`-10`) and empty server `Certificate` (`-116`), verifies
the peer chain via `.callInd hs->x509_method->verify_peer_cert`, updates transcript, and sets
`state := 6, wait := 3`. -/
public theorem hs_step_cert_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCr : Γ.Has "hs_parse_cert_request" (hsParseCertRequestSpec ro))
    (hU24 : Γ.Has "hs_read_u24" (hsReadU24Spec ro))
    (hX509 : X509VerifyPeerCertOk ro Ψ)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ xs m Q X, hsStepCertInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_step_cert_inner_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, mtype, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, msg, R, hv, hdisj, hml, h4, hm, hfb, hrest⟩
  unfold Func.wpRoInd hs_step_cert_inner_body
  dsimp only
  have hmsgMax : msg.length < 2 ^ 64 := hml ▸ inLen.isLt
  obtain ⟨_, R1, hm_hs, hrepack, hfb1⟩ := hsWithTranscriptMem_to_hs_tr hm
  have hbr : BytesReadable ro m inPtr msg :=
    frameBytesReadable_to_bytesReadable hm (trFrameBytesReadable_to_frame hfb)
  by_cases hcr : hs.state = 4#32 ∧ mtype = 13#8
  · rw [ite_eq_left hcr] at hrest
    sym =>
      fsteps
      all_goals (try (tactic => exfalso; rcases hcr with ⟨h1, h2⟩; subst h1; subst h2; bv_omega))
      ftactic => exact wpRoInd_call_m hCr hrest
  · rw [ite_eq_right hcr] at hrest
    -- Outer group: skip `state == 4 && mtype == 13`
    refine wpRoInd_group1 (ts := []) (fun _ m' => m = m') ?_ ?_
    · intro Jcr _
      sym =>
        fsteps_nogrp
        all_goals tactic =>
          first
          | exact rfl
          | (exfalso; exact hcr ⟨by bv_omega, by bv_omega⟩)
    · rintro _ ⟨⟩ _ rfl
      by_cases hmt11 : mtype ≠ 11#8
      · rw [ite_eq_left hmt11] at hrest
        sym =>
          fsteps_nogrp
          all_goals tactic =>
            first
            | (change Q (-10#32, ()) m; exact hrest)
            | (exfalso; exact hmt11 (by bv_omega))
      · rw [ite_eq_right hmt11] at hrest
        have hmtEq : mtype = 11#8 := Classical.byContradiction hmt11
        subst hmtEq
        sym =>
          fstep; fstep; fstep
          all_goals (try (tactic => exfalso; bv_omega))
          ftactic =>
            -- Inner group: empty-Certificate guard `in_len == 8 && in[4] == 0 && u24(in + 5) == 0`
            refine wpRoInd_group1 (ts := [])
              (fun _ m' => m = m' ∧ ¬ (msg.length = 8 ∧ msg.getD 4 0 = 0 ∧ hsReadU24Nat msg 5 = 0))
              ?_ ?_
            · intro Jx509 _
              by_cases hlen8 : msg.length = 8
              · have hin8 : inLen = 8#64 := BitVec.eq_of_toNat_eq (by rw [← hml, hlen8]; rfl)
                have hld4 : loadVal (roLoadMem ro.mem m) i8 (inPtr + 4#64) =
                    some (msg.getD 4 0).toBitVec := load_byte_bytesReadable (by omega) hmsgMax hbr
                sym =>
                  fsteps_nogrp
                  all_goals (try (tactic => exfalso; rw [hin8] at *; bv_omega))
                  ftactic =>
                    rw [wpRoInd.eq_def]; dsimp only [Arg.val]
                    rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 by decide]
                    refine ⟨_, hld4, ?_⟩
                    by_cases hb4 : msg.getD 4 0 = 0
                    · have hb4Bv : (msg.getD 4 0).toBitVec = 0#8 := by rw [hb4]; rfl
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic => exfalso; rw [hb4Bv] at *; bv_omega))
                        ftactic =>
                          refine wpRoInd_call_m hU24 ?_
                          dsimp only [vals, Arg.val]
                          refine bytesReadable_hsReadU24 (off := 5) (by omega) hmsgMax hbr ?_
                          by_cases hu24 : hsReadU24Nat msg 5 = 0
                          · have hu24Bv : hsReadU24At msg 5 = 0#32 :=
                              BitVec.eq_of_toNat_eq (by rw [hsReadU24At_toNat, hu24]; rfl)
                            rw [ite_eq_left ⟨hlen8, hb4, hu24⟩] at hrest
                            sym =>
                              fsteps_nogrp
                              all_goals tactic =>
                                first
                                | (change Q (-116#32, ()) m; exact hrest)
                                | (exfalso; rw [hu24Bv] at *; bv_omega)
                          · have hu24Bv : hsReadU24At msg 5 ≠ 0#32 := fun h =>
                              hu24 (by rw [← hsReadU24At_toNat, h]; rfl)
                            sym =>
                              fsteps_nogrp
                              all_goals tactic =>
                                first
                                | exact ⟨rfl, fun h => hu24 h.2.2⟩
                                | (exfalso; exact hu24Bv (by bv_omega))
                    · have hb4Ne : (msg.getD 4 0).toBitVec ≠ 0#8 := fun h =>
                        hb4 (UInt8.eq_of_toBitVec_eq h)
                      sym =>
                        fsteps_nogrp
                        all_goals tactic =>
                          first
                          | exact ⟨rfl, fun h => hb4 h.2.1⟩
                          | (exfalso; exact hb4Ne (by bv_omega))
              · have hinNe8 : inLen ≠ 8#64 := fun h => hlen8 (by rw [hml, h]; rfl)
                sym =>
                  fsteps_nogrp
                  all_goals tactic =>
                    first
                    | exact ⟨rfl, fun h => hlen8 h.1⟩
                    | (exfalso; exact hinNe8 (by bv_omega))
            · rintro _ ⟨⟩ _ ⟨rfl, hnotEmpty⟩
              rw [ite_eq_right hnotEmpty] at hrest
              rcases hrest with ⟨⟨xm, R_ro, hxmNe, hxmRo⟩, hin4Ne, hrest⟩
              let hsPre := hs.set_last_alert 50#32
              obtain ⟨m_rem, hm_eq, hRm⟩ := sep_eq_rem_intro hm_hs
              clear hm_hs
              -- Step `hs->last_alert = 50; xm := hs->x509_method` using `hm_eq` (single hyp on `m`)
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine capture_mem (P := Eq (hsPre.At hsPtr) ⋆ Eq m_rem) (by fperm)
                    fun m1 hm1_hs => ?_
                  have hdisj1 : m1.inter ro.mem = ∅ := hs_replace_disj_ro hdisj hm_eq hm1_hs
                  have hldXm : loadVal (roLoadMem ro.mem m1) i64 (hsPre.x509_method + 32#64) =
                      some xm.verify_peer_cert := load_x509Method_verify_peer_cert hdisj1 hxmRo
                  have hfnOk := hX509 hs.x509_method xm R_ro hxmNe hxmRo
                  have hm1R1 : (Eq (hsPre.At hsPtr) ⋆ R1) m1 := sep_eq_rem_elim hm1_hs hRm
                  have hbodyL : (msg.drop 4).length = (inLen - 4).toNat := by
                    change (msg.drop 4).length = (inLen - 4#64).toNat
                    rw [List.length_drop, hml, BitVec.toNat_sub_of_le
                      (BitVec.le_def.mpr (by
                        rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega)),
                      show (4#64 : BitVec 64).toNat = 4 from rfl]
                  have hsext4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
                  have htkDrop : List.take (msg.length - 4) (List.drop 4 msg) = List.drop 4 msg :=
                    List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)
                  have hfbBodyTr :
                      TrFrameBytesReadable ro m1 R1 (inPtr + 4#64) (msg.drop 4) := by
                    have hsl := trFrameBytesReadable_slice (m' := m1) (off := 4)
                      (n := msg.length - 4) (by omega) hmsgMax (hfb1 inPtr msg hfb)
                    rwa [htkDrop] at hsl
                  have hfbBody : X509FrameBytesReadable ro m1 R1 (inPtr + 4#64) (msg.drop 4) :=
                    frameBytesReadable_to_x509 (trFrameBytesReadable_to_frame hfbBodyTr)
                  -- Unified postcondition `Q_x509` for `verify_peer_cert`
                  let Q_x509 : Post [i32] := fun r m2 =>
                    (r.1 = 0#32 ∧ ∃ (al : UInt8) (hsErr : SSL_HANDSHAKE),
                      al ≠ 0 ∧ hsErr.last_alert = BitVec.ofNat 32 al.toNat ∧
                      hsErr.transcript = hs.transcript ∧ (Eq (hsErr.At hsPtr) ⋆ R1) m2 ∧
                      (∀ m', (HsWithTranscriptMem ro hsPtr hsErr bt cid? ⋆ R) m' →
                        Q (-BitVec.ofNat 32 al.toNat, ()) m')) ∨
                    (r.1 = 1#32 ∧ ∃ (leafPk : List UInt8),
                      let hsOk := ((hsPre.set_peer_pubkey
                        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 leafPk)).set_last_alert
                        0#32).set_cert_verified 1#8
                      (Eq (hsOk.At hsPtr) ⋆ Eq m_rem) m2 ∧
                      if bt.err = true then
                        ∀ m', (HsWithTranscriptMem ro hsPtr hsOk bt cid? ⋆ R) m' → Q (-80#32, ()) m'
                      else match bt.md? with
                        | some h =>
                          bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
                          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                            hs' = { hsOk with
  transcript := hs'.transcript, state := 6#32, wait := 3#32 } →
                            (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) m' →
                            Q (1#32, ()) m'
                        | none =>
                          if bt.bufferCap - bt.buffer.length < msg.length then
                            ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                              hs' = hsOk.set_transcript hs'.transcript →
                              (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } none ⋆ R)
                                m' →
                              Q (-80#32, ()) m'
                          else
                            ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                              hs' = { hsOk with
  transcript := hs'.transcript, state := 6#32, wait := 3#32 } →
                              (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 none ⋆ R) m' →
                              Q (1#32, ()) m')
                  refine wpRoInd_callInd_m (Q' := Q_x509) (hfnOk _ _ _ _ ?_) ?_
                  · dsimp only [bsslX509VerifyPeerCertSpec, vals, Arg.val]
                    rw [hsext4]
                    by_cases hshort : (msg.drop 4).length < 10
                    · rw [ite_eq_left hshort] at hrest
                      rw [ite_eq_left (Or.inr (Or.inl (by omega)))]
                      exact Or.inl ⟨rfl, 50, hsPre, by decide, rfl, rfl, hm1R1, hrest⟩
                    · rw [ite_eq_right hshort] at hrest
                      have hnotNull :
                          ¬ (hsPtr = 0#64 ∨ (inLen - 4).toNat < 10 ∨ inPtr + 4#64 = 0#64) := by
                        rintro (h | h | h); exact hv.1 h; omega; exact hin4Ne h
                      rw [ite_eq_right hnotNull]
                      cases hp : parseCertMsgBody (msg.drop 4) with
                      | error al =>
                        rw [hp] at hrest
                        refine ⟨hsPre, msg.drop 4, R1, hbodyL, hm1R1, hfbBody, ?_⟩
                        rw [hp]
                        intro m2 hm2
                        exact Or.inl ⟨rfl, al,
                          (hsPre.set_cert_verified 0#8).set_last_alert (BitVec.ofNat 32 al.toNat),
                          parseCertMsgBody_err_ne_zero hp, rfl, rfl, hm2, hrest⟩
                      | ok entries =>
                        rw [hp] at hrest; dsimp only at hrest
                        by_cases hroot : hs.has_trusted_root = 0#8
                        · rw [ite_eq_left hroot] at hrest
                          refine ⟨hsPre, msg.drop 4, R1, hbodyL, hm1R1, hfbBody, ?_⟩
                          rw [hp]; dsimp only
                          rw [ite_eq_left (by exact hroot : hsPre.has_trusted_root = 0#8)]
                          intro m2 hm2
                          exact Or.inl ⟨rfl, 48,
                            ((hsPre.set_cert_verified 0#8).set_peer_pubkey
                              (c0ArrZero 32)).set_last_alert 48#32,
                            by decide, rfl, rfl, hm2, hrest⟩
                        · rw [ite_eq_right hroot] at hrest
                          rcases hrest with ⟨hnull, hptrBound, hrest⟩
                          have hnull1 : sslX509NullReserved ro m1 :=
                            hs_replace_sslX509NullReserved hnull hm_eq hm1_hs
                          cases hvch : verifyPeerCertChainFull entries
                              (c0ArrToByteList hs.trusted_root_pubkey) with
                          | error al =>
                            rw [hvch] at hrest; dsimp only at hrest
                            refine ⟨hsPre, msg.drop 4, R1, hbodyL, hm1R1, hfbBody, ?_⟩
                            rw [hp]; dsimp only
                            rw [ite_eq_right (by exact hroot : hsPre.has_trusted_root ≠ 0#8)]
                            refine ⟨hnull1, hptrBound, hfbBodyTr, ?_⟩
                            rw [show verifyPeerCertChainFull entries
                              (c0ArrToByteList hsPre.trusted_root_pubkey) = .error al from hvch]
                            intro m2 hm2
                            exact Or.inl ⟨rfl, al,
                              ((hsPre.set_cert_verified 0#8).set_peer_pubkey
                                (c0ArrZero 32)).set_last_alert
                                (BitVec.ofNat 32 al.toNat),
                              verifyPeerCertChainFull_err_ne_zero hvch, rfl, rfl, hm2, hrest⟩
                          | ok leafPk =>
                            rw [hvch] at hrest; dsimp only at hrest
                            have hfbBodyRemTr : TrFrameBytesReadable ro m1 (Eq m_rem)
                                (inPtr + 4#64) (msg.drop 4) :=
                              trFrameBytesReadable_submap hRm hfbBodyTr
                            have hfbBodyRem : X509FrameBytesReadable ro m1 (Eq m_rem)
                                (inPtr + 4#64) (msg.drop 4) :=
                              frameBytesReadable_to_x509
                                (trFrameBytesReadable_to_frame hfbBodyRemTr)
                            refine ⟨hsPre, msg.drop 4, Eq m_rem, hbodyL, hm1_hs, hfbBodyRem, ?_⟩
                            rw [hp]; dsimp only
                            rw [ite_eq_right (by exact hroot : hsPre.has_trusted_root ≠ 0#8)]
                            refine ⟨hnull1, hptrBound, hfbBodyRemTr, ?_⟩
                            rw [show verifyPeerCertChainFull entries
                              (c0ArrToByteList hsPre.trusted_root_pubkey) = .ok leafPk from hvch]
                            intro m2 hm2
                            exact Or.inr ⟨rfl, leafPk, hm2, hrest⟩
                  · rintro ⟨rc, ⟨⟩⟩ m2
                      (⟨rfl, al, hsErr, halNe, hlaEq, htrEq, hm2, hQerr⟩ |
                       ⟨rfl, leafPk, hm2, hrestOk⟩)
                    · have hbvNe : BitVec.ofNat 32 al.toNat ≠ 0#32 := by
                        intro h0; have := congrArg BitVec.toNat h0
                        have hlt : al.toNat < 256 := al.toBitVec.isLt
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
                        simp at this
                        exact halNe (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
                          (by simpa using this)))
                      sym =>
                        fsteps
                        all_goals tactic =>
                          first
                          | (rw [hlaEq]; exact hQerr m2 (hrepack hsErr m2 htrEq hm2))
                          | (exfalso; rw [hlaEq] at *; first | exact hbvNe ‹_› | bv_omega)
                    · let hsOk := ((hsPre.set_peer_pubkey
                        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 leafPk)).set_last_alert
                        0#32).set_cert_verified 1#8
                      have hdisj2 : m2.inter ro.mem = ∅ := hs_replace_disj_ro hdisj1 hm1_hs hm2
                      have hm2_wt : (HsWithTranscriptMem ro hsPtr hsOk bt cid? ⋆ R) m2 :=
                        hrepack hsOk m2 rfl (sep_eq_rem_elim hm2 hRm)
                      have htrF := hsWithTranscriptMem_focus_tr hm2_wt
                      have hfb_fr : TrFrameBytesReadable ro m2 (hsFieldFrame hsOk hsPtr 48 248 R)
                          inPtr msg := by
                        unfold hsFieldFrame
                        exact trFrameBytesReadable_extend_sep hfb
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic => exfalso; bv_omega))
                        ftactic =>
                          let Q_tr : Post [i32] := fun r m3 =>
                            (r.1 = 0#32 ∧ Q (-80#32, ()) m3) ∨
                            (r.1 = 1#32 ∧ ∃ (hs3 : SSL_HANDSHAKE) (bt1 : BufferedTranscript)
                                (cid1? : Option Tls13Cipher),
                              hs3 = hsOk.set_transcript hs3.transcript ∧
                              (HsWithTranscriptMem ro hsPtr hs3 bt1 cid1? ⋆ R) m3 ∧
                              ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                                hs' = { hsOk with
  transcript := hs'.transcript, state := 6#32, wait := 3#32 } →
                                (HsWithTranscriptMem ro hsPtr hs' bt1 cid1? ⋆ R) m' →
                                Q (1#32, ()) m')
                          refine wpRoInd_call_q (Q' := Q_tr) hTrUpd ?_ ?_
                          · dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                            rw [show (48 : BitVec 64) = 48#64 from rfl]
                            by_cases herr : bt.err = true
                            · rw [ite_eq_left herr] at hrestOk
                              refine ⟨bt, cid?, hsOk.transcript.buffer,
                                (if bt.md?.isNone then TranscriptBufMem hsOk.transcript.buffer bt
                                  else emp) ⋆
                                  hsFieldFrame hsOk hsPtr 48 248 R, ?_⟩
                              rw [ite_eq_left herr]
                              exact ⟨htrF, Or.inl ⟨rfl, hrestOk m2 hm2_wt⟩⟩
                            · rw [ite_eq_right herr] at hrestOk
                              cases hmd : bt.md? with
                              | some h =>
                                rw [hmd] at hrestOk
                                rcases hrestOk with ⟨hmax, hQok⟩
                                simp only [hmd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
                                  emp_sep] at htrF
                                refine ⟨bt, cid?, hsOk.transcript.buffer,
                                  hsFieldFrame hsOk hsPtr 48 248 R, ?_⟩
                                rw [ite_eq_right herr, hmd]
                                refine ⟨msg, hml, hmax, hdisj2, htrF, hfb_fr, fun m3 hm3 => ?_⟩
                                have hmd1 : (bt.update msg).2.md? = some h := by
                                  unfold BufferedTranscript.update; rw [ite_eq_right herr, hmd]
                                obtain ⟨hs3, _, hhs3, hm3_wt⟩ := hsWithTranscriptMem_repack_tr
                                  (bt' := (bt.update msg).2) (cid'? := cid?)
                                  (by simp only [hmd1, Option.isNone_some, Bool.false_eq_true,
                                        ↓reduceIte, emp_sep]
                                      exact hm3)
                                exact Or.inr ⟨rfl, hs3, (bt.update msg).2, cid?, hhs3, hm3_wt, hQok⟩
                              | none =>
                                rw [hmd] at hrestOk
                                have hcid : cid? = none := by
                                  obtain ⟨htr, _⟩ := hsWithTranscriptMem_to_hs hm2_wt
                                  unfold TranscriptStructMem at htr; rw [hmd] at htr
                                  exact htr.2.2.1
                                subst hcid
                                simp only [hmd, Option.isNone_none, ↓reduceIte] at htrF
                                by_cases hov : bt.bufferCap - bt.buffer.length < msg.length
                                · rw [ite_eq_left hov] at hrestOk
                                  refine ⟨bt, none, hsOk.transcript.buffer,
                                    TranscriptBufMem hsOk.transcript.buffer bt ⋆
                                      hsFieldFrame hsOk hsPtr 48 248 R, ?_⟩
                                  rw [ite_eq_right herr, hmd,
                                    ite_eq_left (by rw [← hml]; exact hov)]
                                  refine ⟨htrF, fun m3 hm3 => ?_⟩
                                  have hbufEq : TranscriptBufMem hsOk.transcript.buffer bt =
                                      TranscriptBufMem hsOk.transcript.buffer
                                        { bt with md? := none, err := true } := rfl
                                  rw [hbufEq] at hm3
                                  obtain ⟨hs3, _, hhs3, hm3_wt⟩ := hsWithTranscriptMem_repack_tr
                                    (bt' := { bt with md? := none, err := true }) (cid'? := none)
                                    (by simp only [Option.isNone_none, ↓reduceIte]; exact hm3)
                                  exact Or.inl ⟨rfl,
                                    hrestOk hs3 m3 hhs3 (by simpa [hmd] using hm3_wt)⟩
                                · rw [ite_eq_right hov] at hrestOk
                                  refine ⟨bt, none, hsOk.transcript.buffer,
                                    hsFieldFrame hsOk hsPtr 48 248 R, ?_⟩
                                  rw [ite_eq_right herr, hmd,
                                    ite_eq_right (by rw [← hml]; exact hov)]
                                  refine ⟨msg, hml, by unfold TranscriptStateMem; fperm htrF,
                                    hfb_fr, fun m3 hm3 => ?_⟩
                                  have hmd1 : (bt.update msg).2.md? = none := by
                                    unfold BufferedTranscript.update
                                    rw [ite_eq_right herr, hmd, ite_eq_right (by omega)]
                                  obtain ⟨hs3, _, hhs3, hm3_wt⟩ := hsWithTranscriptMem_repack_tr
                                    (bt' := (bt.update msg).2) (cid'? := none)
                                    (by unfold TranscriptStateMem at hm3
                                        simp only [hmd1, Option.isNone_none, ↓reduceIte]
                                        change (TranscriptStructMem ro (hsPtr + 48#64)
                                          (bt.update msg).2 none
                                          hsOk.transcript.buffer ⋆
                                          (TranscriptBufMem hsOk.transcript.buffer
                                            (bt.update msg).2 ⋆
                                          hsFieldFrame hsOk hsPtr 48 248 R)) m3
                                        fperm hm3)
                                  exact Or.inr ⟨rfl, hs3, (bt.update msg).2, none, hhs3, hm3_wt,
                                    hrestOk⟩
                          · rintro ⟨trOk, ⟨⟩⟩ m3
                              (⟨rfl, hQ80⟩ | ⟨rfl, hs3, bt1, cid1?, hhs3, hm3_wt, hQok⟩)
                            · sym =>
                                fsteps_nogrp
                                all_goals tactic =>
                                  first
                                  | (change Q (-80#32, ()) m3; exact hQ80)
                                  | (exfalso; bv_omega)
                            · obtain ⟨_, R3, hm3_hs, hrep3, _⟩ := hsWithTranscriptMem_to_hs hm3_wt
                              sym =>
                                fsteps_nogrp
                                all_goals (try (tactic => exfalso; bv_omega))
                                ftactic =>
                                  let hs4 := (hs3.set_state 6#32).set_wait 3#32
                                  have hhs4 : hs4 = { hsOk with
                                      transcript := hs4.transcript
                                      state := 6#32, wait := 3#32 } := by
                                    dsimp only [hs4]; rw [hhs3]; rfl
                                  exact hQok hs4 _ hhs4 (hrep3 hs4 _ rfl (by fperm))

#assert_std3 hs_step_cert_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
