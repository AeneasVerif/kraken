/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_transcript_update_for_hrr`
(`Proofs.Ssl.SslTranscript.bssl_transcript_update_for_hrr`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript
open scoped LeanQbe.T.FC

/-- Deterministic WP proof for `bssl_transcript_update_for_hrr(tr)` against
`bsslTranscriptUpdateForHrrSpec ro`: returns `0#32` on null/error/uninitialized transcripts, and
deterministically replaces the rolling digest with `Hash([0xFE, 0x00, 0x00, hlen] ++ digest)`,
wipes stack `old_hash[48]`, conditionally zeroes `tr->buffer`, clears `buffer_len := 0`, and
returns `1#32`. -/
public theorem bssl_transcript_update_for_hrr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetHash : Γ.Has "bssl_transcript_get_hash" (bsslTranscriptGetHashSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMd : EvpMdDispatch ro Ψ) :
    ∀ xs m Q X, bsslTranscriptUpdateForHrrSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_transcript_update_for_hrr_body xs m Q X := by
  rintro ⟨trPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_transcript_update_for_hrr_body, bsslTranscriptUpdateForHrrSpec]
    at hpre ⊢
  by_cases htr0 : trPtr = 0#64
  · subst htr0; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right htr0] at hpre
    rcases hpre with ⟨bt, cid?, bufPtr, R0, hmTr0, hrest⟩
    by_cases hbad : (bt.err || bt.md?.isNone) = true
    · rw [ite_eq_left hbad] at hrest
      rcases sep_iff.mp hmTr0 with ⟨mtr, mr, hu, hd, hst, hmr⟩
      dsimp only [TranscriptStructMem] at hst
      rcases hst with ⟨_, _, hmdSt⟩
      cases hmdEq : bt.md? with
      | none =>
        rw [hmdEq] at hmdSt
        by_cases herr : bt.err = true
        · rw [herr] at hmdSt; rcases hmdSt with ⟨_, actType, err, herrNe, hmT⟩
          have hmFull : (TranscriptHdrMem trPtr 0#64 actType err
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208 ⋆ R0) m := by
            have h1 : ((TranscriptHdrMem trPtr 0#64 actType err
                (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                region (trPtr + 40#64) 208) ⋆ R0) m := sep_iff.mpr ⟨mtr, mr, hu, hd, hmT, hmr⟩
            fperm h1
          dsimp only [TranscriptHdrMem] at hmFull; sym => fsteps_nogrp
        · have herrF : bt.err = false := Bool.eq_false_iff.mpr herr
          rw [herrF] at hmdSt
          have hmFull : (TranscriptHdrMem trPtr 0#64 0#32 0#32
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208 ⋆ R0) m := by
            have h1 : ((TranscriptHdrMem trPtr 0#64 0#32 0#32
                (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                region (trPtr + 40#64) 208) ⋆ R0) m := sep_iff.mpr ⟨mtr, mr, hu, hd, hmdSt.2, hmr⟩
            fperm h1
          dsimp only [TranscriptHdrMem] at hmFull; sym => fsteps_nogrp
      | some h =>
        have herrT : bt.err = true := by
          rw [hmdEq] at hbad; simpa using hbad
        rw [hmdEq, herrT] at hmdSt
        rcases hmdSt with ⟨c, mdPtr, _, _, _, _, err, herrNe, hmT⟩
        have hmFull : (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) err
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            region (trPtr + 40#64) 208 ⋆ R0) m := by
          have h1 : ((TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) err
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208) ⋆ R0) m := sep_iff.mpr ⟨mtr, mr, hu, hd, hmT, hmr⟩
          fperm h1
        dsimp only [TranscriptHdrMem] at hmFull; sym => fsteps_nogrp
    · rw [ite_eq_right hbad] at hrest
      have herrF : bt.err = false := by
        cases hb : bt.err
        · rfl
        · exfalso; apply hbad; simp [hb]
      have hmdSome : ∃ h, bt.md? = some h := by
        cases hm : bt.md?
        · exfalso; apply hbad; simp [hm]
        · exact ⟨_, rfl⟩
      rcases hmdSome with ⟨h, hmdEq⟩
      rcases hrest with ⟨R, hdisj, hmLive0, hQ⟩
      clear hmTr0
      let hasBuf : Prop := bufPtr ≠ 0#64 ∧ 0 < bt.buffer.length
      let bufReg : Mem 64 → Prop := if hasBuf then region bufPtr bt.buffer.length else emp
      let bufZero : Mem 64 → Prop :=
        if hasBuf then Eq ((List.replicate bt.buffer.length 0).At bufPtr) else emp
      have hmLiveA : (TranscriptStructMem ro trPtr bt cid? bufPtr ⋆ (bufReg ⋆ R)) m := by
        dsimp only [bufReg, hasBuf]; fperm hmLive0
      rcases sep_iff.mp hmLiveA with ⟨mtr, mr, hu, hd, hst, hmr⟩
      have hstCopy := hst
      dsimp only [TranscriptStructMem] at hst
      rw [hmdEq, herrF] at hst
      rcases hst with ⟨hcapLt, hblLe, c, mdPtr, hcidEq, hch, hAddr, hmdNe, hmax, hmT⟩
      obtain ⟨tr, htrMd, htrAct, htrErr, htrBl, htrBc, htrBuf, hmTrEq⟩ :=
        transcript_materialize (hashCtxMem_to_bytes h bt.hashedMsgs (trPtr + 40#64)) hmT
      have hstTr : TranscriptStructMem ro trPtr bt cid? tr.buffer (tr.At trPtr) := by
        rw [htrBuf, ← hmTrEq]; exact hstCopy
      obtain ⟨mdV, R_ro, _, _, hroV, hInitInd, hUpdInd, _⟩ := evpMdDispatch_lookup hMd h hAddr
      have hmTrFull : (Eq (tr.At trPtr) ⋆ bufReg ⋆ R) m := by
        have h1 : (Eq (tr.At trPtr) ⋆ (bufReg ⋆ R)) m :=
          sep_iff.mpr ⟨mtr, mr, hu, hd, hmTrEq.symm, hmr⟩
        fperm h1
      have hmHdrFull : (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
          (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
          HashCtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ bufReg ⋆ R) m := by
        have h1 : ((TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            HashCtxMem h bt.hashedMsgs (trPtr + 40#64)) ⋆ (bufReg ⋆ R)) m :=
          sep_iff.mpr ⟨mtr, mr, hu, hd, hmT, hmr⟩
        fperm h1
      have hHdrRo := trHdr_inter_ro_of_sep hdisj (by fperm hmHdrFull)
      have hHashRo : ∀ m1, region (trPtr + 40#64) 208 m1 → m1.inter ro.mem = ∅ :=
        region_inter_ro_of_sep hdisj
          (sep_mono (fun mx hx => hashCtxMem_to_region h bt.hashedMsgs (trPtr + 40#64) mx hx)
            (by fperm hmHdrFull : (HashCtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ _) m))
      have hTrRo : ∀ m1, Eq (tr.At trPtr) m1 → m1.inter ro.mem = ∅ := by
        intro m1 hm1; subst hm1
        exact region_inter_ro_of_sep hdisj
          (eq_At_to_region_sep (bs := tr.toBytes) (SSL_TRANSCRIPT.toBytes_length tr)
            (by fperm hmTrFull))
          (tr.At trPtr) ⟨tr.toBytes, SSL_TRANSCRIPT.toBytes_length tr, rfl⟩
      have hBt' : bt.updateForHrr.2 =
          { bt with
            hashedMsgs :=
              [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen] ++ h.hash bt.hashedMsgs
            buffer := [] } := by
        simp [BufferedTranscript.updateForHrr, herrF, hmdEq]
      clear hmLive0 hmLiveA hstCopy hmTrFull
      dsimp only [TranscriptHdrMem] at hmHdrFull
      sym => fsteps_nogrp; tactic =>
        rename_i pk_oh _ _ hm_ohz _ hlPtr _ _ _ _ _ _ done_hl hdone_hl _ hm_hlz hdisj_hlz
        refine bind_stack_ptr hm_ohz fun ohPtr hohEq => ?_; subst hohEq
        refine bind_mem hm_hlz fun m_hlz hm_hlzEq => ?_
        rw [← hm_hlzEq] at hdisj_hlz hm_hlz ⊢
        have hmTrFull : (Eq (tr.At trPtr) ⋆ bufReg ⋆ R) m := by
          have h1 : (Eq (tr.At trPtr) ⋆ (bufReg ⋆ R)) m :=
            sep_iff.mpr ⟨mtr, mr, hu, hd, hmTrEq.symm, hmr⟩
          fperm h1
        have hm_all := sep_eq_m_elim (sep_eq_m_elim hmTrFull hm_ohz) hm_hlz
        have hpk_ohL : pk_oh.length = 48 := by omega
        have hOhRo : ∀ m1, region ohPtr 48 m1 → m1.inter ro.mem = ∅ :=
          region_inter_ro_of_sep hdisj_hlz (eq_At_to_region_sep hpk_ohL (by fperm hm_all))
        have hHl0 : Eq ((Int.toBytes 8 (0#64).toInt).At hlPtr) = cell64 hlPtr 0#64 := rfl
        rw [hHl0] at hm_all
        have hHlRo : ∀ v' m1, cell64 hlPtr v' m1 → m1.inter ro.mem = ∅ :=
          cell64_inter_ro_of_sep hdisj_hlz (by fperm hm_all)
        have hsp48 : region ohPtr 48 =
            (region ohPtr h.digestLen ⋆
              region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) := by
          have hsum : h.digestLen + (48 - h.digestLen) = 48 := by cases h <;> decide
          simpa [hsum] using region_split (a := ohPtr) (n1 := h.digestLen)
            (n2 := 48 - h.digestLen) (by omega)
        let R_gh : Mem 64 → Prop :=
          fun mr =>
            (region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ bufReg ⋆ R) mr ∧
            mr.inter ro.mem = ∅
        have hm_gh : (Eq (tr.At trPtr) ⋆ region ohPtr h.digestLen ⋆ region hlPtr 8 ⋆ R_gh)
            m_hlz := by
          have h1 := eq_At_to_region_sep hpk_ohL (by fperm hm_all : (Eq (pk_oh.At ohPtr) ⋆ _) m_hlz)
          rw [hsp48] at h1
          have h2 := cell64_to_region_sep (by fperm h1 : (cell64 hlPtr 0#64 ⋆ _) m_hlz)
          have h3 := sep_carry_ro_disj hdisj_hlz
            (by fperm h2 :
              ((Eq (tr.At trPtr) ⋆ region ohPtr h.digestLen ⋆ region hlPtr 8) ⋆
                (region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                  bufReg ⋆ R)) m_hlz)
          fperm h3
        have hGetHashSome : bt.getHash = some (h.hash bt.hashedMsgs) := by
          simp [BufferedTranscript.getHash, herrF, hmdEq]
        refine wpRoInd_call_m hGetHash ⟨tr, bt, cid?, _, hstTr, (by fperm hm_all), ?_⟩
        rw [hGetHashSome]
        refine ⟨h, R_gh, hmdEq, hdisj_hlz, hm_gh, fun m1 hm1 => ?_⟩
        have hdisj1 : m1.inter ro.mem = ∅ := by
          have hOhDig : ∀ mx, Eq ((h.hash bt.hashedMsgs).At ohPtr) mx → mx.inter ro.mem = ∅ := by
            intro mx hmx
            have hrD : region ohPtr h.digestLen mx :=
              ⟨h.hash bt.hashedMsgs, h.hash_length bt.hashedMsgs, hmx.symm⟩
            have h1 := sep_iff.mp (hsp48 ▸ (eq_At_to_region_sep hpk_ohL
              (by fperm hm_all : (Eq (pk_oh.At ohPtr) ⋆ _) m_hlz)))
            -- directly via `region_inter_ro_of_sep` on `region ohPtr h.digestLen` from `hm_gh`
            exact region_inter_ro_of_sep hdisj_hlz (by fperm hm_gh) mx hrD
          exact (sep_restore_ro_disj
            (sep_inter_ro_union (sep_inter_ro_union hTrRo hOhDig)
              (hHlRo (BitVec.ofNat 64 h.digestLen)))
            (by fperm hm1 :
              ((Eq (tr.At trPtr) ⋆ Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                cell64 hlPtr (BitVec.ofNat 64 h.digestLen)) ⋆ R_gh) m1)).1
        have hm1' : (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            HashCtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆
            Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
            region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
            cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufReg ⋆ R) m1 := by
          have hno : (Eq (tr.At trPtr) ⋆ Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
              cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆
              region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ bufReg ⋆ R) m1 := by
            have hs := sep_mono (fun _ hx => hx.1) (by fperm hm1 : (R_gh ⋆ _) m1)
            fperm hs
          have hRep : (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              HashCtxMem h bt.hashedMsgs (trPtr + 40#64)) (tr.At trPtr) := by
            dsimp only [SSL_TRANSCRIPT.At]; rw [← hmTrEq]; exact hmT
          have hs := sep_mono (fun _ hx => hx ▸ hRep)
            (by fperm hno : (Eq (tr.At trPtr) ⋆
              (Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆ cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆
                region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ bufReg ⋆ R)) m1)
          fperm hs
        dsimp only [TranscriptHdrMem] at hm1'
        sym => fsteps_nogrp; tactic =>
          rename_i hpk1 _ _ _ _ _ hpk2 _ _ _ _ pk3 hpk3 _ hm2a hdisj2a
          refine bind_stack_ptr hm2a fun hdrPtr hhdrEqPtr => ?_; subst hhdrEqPtr
          have hpk3Val : pk3 = [254, 0, 0, 0] := by rw [hpk3, hpk2, hpk1]; decide
          rw [hpk3Val] at hm2a
          have hm2a_all := sep_eq_m_elim hm1' hm2a; clear hm2a
          sym => fsteps_nogrp; tactic =>
            rename_i pk_hdr hpk_hdr _ hm2 hdisj2
            refine bind_mem hm2 fun m2 hm2Eq => ?_
            rw [← hm2Eq] at hdisj2 hm2 ⊢
            let hdr4 : List UInt8 :=
              [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen]
            have hhdrEq : pk_hdr = hdr4 := by rw [hpk_hdr]; cases h <;> decide
            rw [hhdrEq] at hm2
            have hHdr4Ro : ∀ m1, region hdrPtr 4 m1 → m1.inter ro.mem = ∅ :=
              region_inter_ro_of_sep hdisj2
                (eq_At_to_region_sep (bs := hdr4) rfl (by fperm hm2))
            let R_i : Mem 64 → Prop := fun mr =>
              (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
                (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                Eq (hdr4.At hdrPtr) ⋆ Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufReg ⋆ R) mr ∧
              mr.inter ro.mem = ∅
            have hm2_i : (region (trPtr + 40#64) 208 ⋆ R_i) m2 :=
              sep_carry_ro_disj hdisj2
                (sep_mono (fun mx hx => hashCtxMem_to_region h bt.hashedMsgs (trPtr + 40#64) mx hx)
                  (by dsimp only [TranscriptHdrMem]; fperm hm2))
            refine wpRoInd_callInd_m (Q' := fun _ m3 =>
              (HashCtxMem h [] (trPtr + 40#64) ⋆ R_i) m3)
              (hInitInd (trPtr + 40#64) R_i m2 _ hm2_i fun _ hm3 => hm3)
              fun () m3 hm3 => ?_
            obtain ⟨hdisj3, hm3'⟩ := sep_restore_ro_disj
              (fun mx hx => hHashRo mx (hashCtxMem_to_region h [] (trPtr + 40#64) mx hx)) hm3
            dsimp only [TranscriptHdrMem] at hm3'
            sym => fsteps_nogrp; tactic =>
              let R_u1 : Mem 64 → Prop := fun mr =>
                (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
                  (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                  Eq (hdr4.At hdrPtr) ⋆ Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                  region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                  cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufReg ⋆ R) mr ∧
                mr.inter ro.mem = ∅
              have hm3_u1 : (HashCtxMem h [] (trPtr + 40#64) ⋆ R_u1) m3 :=
                sep_carry_ro_disj hdisj3 (by dsimp only [TranscriptHdrMem]; fperm hm3')
              have hRdHdr : TrFrameBytesReadable ro m3 R_u1 hdrPtr hdr4 :=
                fun mr hmr =>
                  ⟨TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
                    (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                    Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                    region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                    cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufReg ⋆ R,
                   by have h1 := hmr.1; fperm h1⟩
              refine wpRoInd_callInd_m (Q' := fun _ m4 =>
                (HashCtxMem h ([] ++ hdr4) (trPtr + 40#64) ⋆ R_u1) m4)
                (hUpdInd (trPtr + 40#64) hdrPtr 4#64 [] hdr4 R_u1 m3 _ rfl
                  (by cases h <;> decide) hm3_u1 hRdHdr fun _ hm4 => hm4)
                fun () m4 hm4 => ?_
              obtain ⟨hdisj4, hm4'⟩ := sep_restore_ro_disj
                (fun mx hx => hHashRo mx
                  (hashCtxMem_to_region h ([] ++ hdr4) (trPtr + 40#64) mx hx)) hm4
              dsimp only [TranscriptHdrMem] at hm4'
              sym => fsteps_nogrp; tactic =>
                have hdlMod : (BitVec.ofNat 64 h.digestLen).toNat = h.digestLen := by
                  cases h <;> decide
                let R_u2 : Mem 64 → Prop :=
                  TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
                    (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                    Eq (hdr4.At hdrPtr) ⋆ Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆
                    region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                    cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufReg ⋆ R
                have hm4_u2 : (HashCtxMem h ([] ++ hdr4) (trPtr + 40#64) ⋆ R_u2) m4 := by
                  dsimp only [R_u2, TranscriptHdrMem]; fperm hm4'
                have hRdOh : TrFrameBytesReadable ro m4 R_u2 ohPtr (h.hash bt.hashedMsgs) :=
                  fun mr hmr =>
                    ⟨TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
                      (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                      Eq (hdr4.At hdrPtr) ⋆
                      region (ohPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                      cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufReg ⋆ R,
                     by dsimp only [R_u2] at hmr; fperm hmr⟩
                have hLen2 : ([] ++ hdr4).length + (h.hash bt.hashedMsgs).length <
                    maxHashMsgBytes h := by
                  rw [List.nil_append, h.hash_length]
                  cases h <;> decide
                refine wpRoInd_callInd_m (Q' := fun _ m5 =>
                  (HashCtxMem h ([] ++ hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆ R_u2) m5)
                  (hUpdInd (trPtr + 40#64) ohPtr (BitVec.ofNat 64 h.digestLen) ([] ++ hdr4)
                    (h.hash bt.hashedMsgs) R_u2 m4 _ (by rw [h.hash_length, hdlMod])
                    hLen2 hm4_u2 hRdOh fun _ hm5 => hm5)
                  fun () m5 hm5 => ?_
                dsimp only [R_u2] at hm5; rw [List.nil_append] at hm5
                have hm5_oh : (region ohPtr 48 ⋆
                    (HashCtxMem h (hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆
                      TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
                        (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                      Eq (hdr4.At hdrPtr) ⋆
                      cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ bufReg ⋆ R)) m5 := by
                  have h1 := eq_At_to_region_sep (h.hash_length bt.hashedMsgs)
                    (by fperm hm5 : (Eq ((h.hash bt.hashedMsgs).At ohPtr) ⋆ _) m5)
                  rw [hsp48]; fperm h1
                sym => fsteps_nogrp; tactic =>
                  refine wpRoInd_call_m hZero ⟨_,
                    (by dsimp only [Arg.val]; rw [show (48 : BitVec 64).toNat = 48 from rfl]
                        exact hm5_oh),
                    fun m6 hm6 => ?_⟩
                  dsimp only [Arg.val] at hm6
                  rw [show (48 : BitVec 64).toNat = 48 from rfl] at hm6
                  have hm6r := eq_At_to_region_sep (bs := List.replicate 48 0) (n := 48)
                    (List.length_replicate ..) hm6
                  clear hm6
                  dsimp only [TranscriptHdrMem] at hm6r
                  have hFinal : ∀ m_fin,
                      (HashCtxMem h (hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆
                        TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
                          0#64 (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                        region hdrPtr 4 ⋆ region hlPtr 8 ⋆ region ohPtr 48 ⋆ bufZero ⋆ R) m_fin →
                      ∃ m_a, (Eq m_a ⋆ region hdrPtr 4) m_fin ∧
                        ∃ m_b, (Eq m_b ⋆ region hlPtr 8) m_a ∧
                          ∃ m_c, (Eq m_c ⋆ region ohPtr 48) m_b ∧ Q (1#32, ()) m_c := by
                    intro m_fin hm_fin
                    obtain ⟨m_a, hma_s, hma_p⟩ := sep_region_reclaim_l
                      (by fperm hm_fin : (region hdrPtr 4 ⋆ _) m_fin)
                    obtain ⟨m_b, hmb_s, hmb_p⟩ := sep_region_reclaim_l
                      (by fperm hma_p : (region hlPtr 8 ⋆ _) m_a)
                    obtain ⟨m_c, hmc_s, hmc_p⟩ := sep_region_reclaim_l
                      (by fperm hmb_p : (region ohPtr 48 ⋆ _) m_b)
                    refine ⟨m_a, hma_s, m_b, hmb_s, m_c, hmc_s, hQ m_c ?_⟩
                    rw [hBt']
                    have h1 : ((TranscriptHdrMem trPtr mdPtr
                        (BitVec.ofNat 32 (cipherToId c).toNat) 0#32 0#64
                        (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                        HashCtxMem h (hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64)) ⋆
                        (bufZero ⋆ R)) m_c := by fperm hmc_p
                    rcases sep_iff.mp h1 with ⟨mctr, mcr, huc, hdc, hmctr, hmcr⟩
                    have hstC : TranscriptStructMem ro trPtr
                        { bt with hashedMsgs := hdr4 ++ h.hash bt.hashedMsgs, buffer := [] }
                        cid? bufPtr mctr := by
                      simp only [TranscriptStructMem, hmdEq, herrF, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨hcapLt, Nat.zero_le _, c, mdPtr, hcidEq, hch, hAddr, hmdNe,
                        by simpa using hLen2, hmctr⟩
                    have h2 : (TranscriptStructMem ro trPtr
                        { bt with hashedMsgs := hdr4 ++ h.hash bt.hashedMsgs, buffer := [] }
                        cid? bufPtr ⋆ (bufZero ⋆ R)) m_c :=
                      sep_iff.mpr ⟨mctr, mcr, huc, hdc, hstC, hmcr⟩
                    dsimp only [bufZero, hasBuf] at h2; fperm h2
                  by_cases hbuf : bufPtr ≠ 0#64 ∧ 0 < bt.buffer.length
                  · have hbufPos : BitVec.ofNat 64 bt.buffer.length ≠ 0#64 := by
                      intro hz
                      have ht := congrArg BitVec.toNat hz
                      rw [BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64)] at ht
                      have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
                      omega
                    have hblToNat : (BitVec.ofNat 64 bt.buffer.length).toNat =
                        bt.buffer.length := by
                      rw [BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64)]
                    have hBufRegEq : bufReg = region bufPtr bt.buffer.length :=
                      ite_eq_left hbuf
                    have hBufZeroEq : bufZero =
                        Eq ((List.replicate bt.buffer.length 0).At bufPtr) :=
                      ite_eq_left hbuf
                    rw [hBufRegEq] at hm6r
                    sym => fsteps_nogrp; tactic =>
                      refine wpRoInd_call_m hZero ⟨_,
                        (by dsimp only [Arg.val]; rw [hblToNat]; fperm hm6r), fun m7 hm7 => ?_⟩
                      dsimp only [Arg.val] at hm7; rw [hblToNat] at hm7
                      sym => fsteps_nogrp; tactic =>
                        rename_i m8 hm8
                        have hm8f : (HashCtxMem h (hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆
                            TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat)
                              0#32 0#64 (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                            region hdrPtr 4 ⋆ region hlPtr 8 ⋆
                            region ohPtr 48 ⋆ bufZero ⋆ R) m8 := by
                          have h1 := eq_At_to_region_sep (bs := hdr4) rfl
                            (by fperm hm8 : (Eq (hdr4.At hdrPtr) ⋆ _) m8)
                          have h2 := cell64_to_region_sep
                            (by fperm h1 : (cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ _) m8)
                          rw [hBufZeroEq]; dsimp only [TranscriptHdrMem]; fperm h2
                        obtain ⟨m_a, hma_s, m_b, hmb_s, m_c, hmc_s, hQc⟩ := hFinal m8 hm8f
                        refine ⟨m_a, hma_s, ?_⟩
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨m_b, hmb_s, ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨m_c, hmc_s, hQc⟩
                  · have hBufRegEq : bufReg = emp := ite_eq_right hbuf
                    have hBufZeroEq : bufZero = emp := ite_eq_right hbuf
                    rw [hBufRegEq] at hm6r
                    by_cases hbp0 : bufPtr = 0#64
                    · rw [hbp0] at hm6r
                      sym => fsteps_nogrp; tactic =>
                        rename_i m8 hm8
                        have hm8f : (HashCtxMem h (hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆
                            TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat)
                              0#32 0#64 (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                            region hdrPtr 4 ⋆ region hlPtr 8 ⋆
                            region ohPtr 48 ⋆ bufZero ⋆ R) m8 := by
                          have h1 := eq_At_to_region_sep (bs := hdr4) rfl
                            (by fperm hm8 : (Eq (hdr4.At hdrPtr) ⋆ _) m8)
                          have h2 := cell64_to_region_sep
                            (by fperm h1 : (cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ _) m8)
                          rw [hBufZeroEq, hbp0]; dsimp only [TranscriptHdrMem]; fperm h2
                        obtain ⟨m_a, hma_s, m_b, hmb_s, m_c, hmc_s, hQc⟩ := hFinal m8 hm8f
                        refine ⟨m_a, hma_s, ?_⟩
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨m_b, hmb_s, ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨m_c, hmc_s, hQc⟩
                    · have hbl0 : bt.buffer.length = 0 :=
                        Classical.byContradiction fun hne => hbuf ⟨hbp0, Nat.pos_of_ne_zero hne⟩
                      have hblBv : BitVec.ofNat 64 bt.buffer.length = 0#64 := by rw [hbl0]
                      rw [hblBv] at hm6r
                      sym => fsteps_nogrp; tactic =>
                        rename_i m8 hm8
                        have hm8f : (HashCtxMem h (hdr4 ++ h.hash bt.hashedMsgs) (trPtr + 40#64) ⋆
                            TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat)
                              0#32 0#64 (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                            region hdrPtr 4 ⋆ region hlPtr 8 ⋆
                            region ohPtr 48 ⋆ bufZero ⋆ R) m8 := by
                          have h1 := eq_At_to_region_sep (bs := hdr4) rfl
                            (by fperm hm8 : (Eq (hdr4.At hdrPtr) ⋆ _) m8)
                          have h2 := cell64_to_region_sep
                            (by fperm h1 : (cell64 hlPtr (BitVec.ofNat 64 h.digestLen) ⋆ _) m8)
                          rw [hBufZeroEq]; dsimp only [TranscriptHdrMem]; fperm h2
                        obtain ⟨m_a, hma_s, m_b, hmb_s, m_c, hmc_s, hQc⟩ := hFinal m8 hm8f
                        refine ⟨m_a, hma_s, ?_⟩
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨m_b, hmb_s, ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨m_c, hmc_s, hQc⟩

/-- Concrete non-vacuous witness: `bssl_transcript_update_for_hrr_wp` rejects null `tr` with `0#32`.
-/
public theorem bssl_transcript_update_for_hrr_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetHash : Γ.Has "bssl_transcript_get_hash" (bsslTranscriptGetHashSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMd : EvpMdDispatch ro Ψ) :
    Func.wpRoInd ro Γ Ψ bssl_transcript_update_for_hrr_body (0#64, ()) ∅
      (fun (rc, ()) m' => rc = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) :=
  bssl_transcript_update_for_hrr_wp ro Γ Ψ hGetHash hZero hMd (0#64, ()) ∅ _ _
    (by dsimp only [bsslTranscriptUpdateForHrrSpec]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩)

#assert_std3 bssl_transcript_update_for_hrr_wp
#assert_std3 bssl_transcript_update_for_hrr_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
