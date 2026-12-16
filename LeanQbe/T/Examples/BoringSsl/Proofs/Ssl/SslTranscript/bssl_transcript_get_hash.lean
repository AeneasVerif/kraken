/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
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
# WP Soundness Proof for `bssl_transcript_get_hash`
(`Proofs.Ssl.SslTranscript.bssl_transcript_get_hash`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript
open scoped LeanQbe.T.FC

private theorem sep_eq_cancel_left {m1 m2 m1' m2' : Mem 64}
    (h1 : (Eq m1 ⋆ Eq m2) m1') (h2 : (Eq m1 ⋆ Eq m2') m1') : m2 = m2' := by
  rcases sep_iff.mp h1 with ⟨_, _, hu1, hd1, rfl, rfl⟩
  rcases sep_iff.mp h2 with ⟨_, _, hu2, hd2, rfl, rfl⟩
  apply ExtHashMap.ext_getElem?; intro k
  have h1k := congrArg (fun mp => mp[k]?) hu1
  have h2k := congrArg (fun mp => mp[k]?) hu2
  have heq : (m1.union m2)[k]? = (m1.union m2')[k]? := h1k.trans h2k.symm
  by_cases hkm1 : k ∈ m1
  · have hnm2 : k ∉ m2 := fun h => mem_inter_empty_iff.mp hd1 k hkm1 h
    have hnm2' : k ∉ m2' := fun h => mem_inter_empty_iff.mp hd2 k hkm1 h
    rw [ExtHashMap.getElem?_eq_none hnm2, ExtHashMap.getElem?_eq_none hnm2']
  · simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hkm1, Option.or_none] at heq
    exact heq

private theorem transcript_extract_live_fields {ro : RoState} {trPtr : BitVec 64}
    {tr : SSL_TRANSCRIPT} {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {h : Tls13Hash}
    (herrF : bt.err = false) (hmdEq : bt.md? = some h)
    (hst : TranscriptStructMem ro trPtr bt cid? tr.buffer (tr.At trPtr)) :
    ∃ (mdPtr : BitVec 64),
      tr.error = 0#32 ∧ tr.md = mdPtr ∧ mdPtr ≠ 0#64 ∧
      ro.addr (evpMdSym h) = some mdPtr ∧ bt.hashedMsgs.length < maxHashMsgBytes h ∧
      HashCtxMem h bt.hashedMsgs (trPtr + 40#64) ((tr.toBytes.drop 40).At (trPtr + 40#64)) := by
  dsimp only [TranscriptStructMem] at hst
  rw [hmdEq, herrF] at hst
  rcases hst with ⟨_, _, c, mdPtr, _, _, hAddr, hmdNe, hmax, hmT⟩
  obtain ⟨mHdr, mHash, hu, hd, hHdr, hHash⟩ := sep_iff.mp hmT
  obtain ⟨bs, hbsL, rfl⟩ := hashCtxMem_to_bytes h bt.hashedMsgs (trPtr + 40#64) mHash hHash
  have htrAt : (TranscriptHdrMem trPtr tr.md tr.active_hash_type tr.error tr.buffer_len
      tr.buffer_cap tr.buffer ⋆ Eq ((tr.toBytes.drop 40).At (trPtr + 40#64))) (tr.At trPtr) := by
    rw [← transcript_At_eq_hdr]
  have htrMd : tr.md = mdPtr := by
    have h1 : (cell64 trPtr tr.md ⋆ fun _ => True) (tr.At trPtr) := by
      dsimp only [TranscriptHdrMem] at htrAt
      exact sep_mono (fun _ _ => trivial) (by fperm htrAt : (_ ⋆ cell64 trPtr tr.md) (tr.At trPtr))
        |> fun h => by fperm h
    have h2 : (cell64 trPtr mdPtr ⋆ fun _ => True) (tr.At trPtr) := by
      dsimp only [TranscriptHdrMem] at hHdr
      have hmT' : ((cell64 trPtr mdPtr ⋆ cell (t := i32) (trPtr + 8#64)
          (BitVec.ofNat 32 (cipherToId c).toNat) ⋆ cell (t := i32) (trPtr + 12#64) 0#32 ⋆
          cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
          cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
          cell64 (trPtr + 32#64) tr.buffer) ⋆ Eq (bs.At (trPtr + 40#64))) (tr.At trPtr) :=
        sep_iff.mpr ⟨mHdr, bs.At (trPtr + 40#64), hu, hd, hHdr, rfl⟩
      exact sep_mono (fun _ _ => trivial) (by fperm hmT' : (_ ⋆ cell64 trPtr mdPtr) (tr.At trPtr))
        |> fun h => by fperm h
    have hl1 := loadVal_toBytes_bits (n := 64) (by decide) h1
    have hl2 := loadVal_toBytes_bits (n := 64) (by decide) h2
    rw [BitVec.ofInt_toInt] at hl1 hl2
    exact Option.some.inj (hl1.symm.trans hl2)
  have htrErr : tr.error = 0#32 := by
    have h1 : (cell (t := i32) (trPtr + 12#64) tr.error ⋆ fun _ => True) (tr.At trPtr) := by
      dsimp only [TranscriptHdrMem] at htrAt
      exact sep_mono (fun _ _ => trivial)
        (by fperm htrAt : (_ ⋆ cell (t := i32) (trPtr + 12#64) tr.error) (tr.At trPtr))
        |> fun h => by fperm h
    have h2 : (cell (t := i32) (trPtr + 12#64) 0#32 ⋆ fun _ => True) (tr.At trPtr) := by
      dsimp only [TranscriptHdrMem] at hHdr
      have hmT' : ((cell64 trPtr mdPtr ⋆ cell (t := i32) (trPtr + 8#64)
          (BitVec.ofNat 32 (cipherToId c).toNat) ⋆ cell (t := i32) (trPtr + 12#64) 0#32 ⋆
          cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
          cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
          cell64 (trPtr + 32#64) tr.buffer) ⋆ Eq (bs.At (trPtr + 40#64))) (tr.At trPtr) :=
        sep_iff.mpr ⟨mHdr, bs.At (trPtr + 40#64), hu, hd, hHdr, rfl⟩
      exact sep_mono (fun _ _ => trivial)
        (by fperm hmT' : (_ ⋆ cell (t := i32) (trPtr + 12#64) 0#32) (tr.At trPtr))
        |> fun h => by fperm h
    rw [FC.cell_i32_eq_bytes] at h1 h2
    have hl1 := loadVal_toBytes_bits (n := 32) (by decide) h1
    have hl2 := loadVal_toBytes_bits (n := 32) (by decide) h2
    rw [BitVec.ofInt_toInt] at hl1 hl2
    exact Option.some.inj (hl1.symm.trans hl2)
  have hDropEq : (tr.toBytes.drop 40).At (trPtr + 40#64) = bs.At (trPtr + 40#64) := by
    have hHdrEq : mHdr = (tr.toBytes.take 40).At trPtr := by
      apply ExtHashMap.ext_getElem?; intro k
      have hdomHdr : ∀ x, x ∈ mHdr ↔ ∃ i < 40, x = trPtr + BitVec.ofNat 64 i := by
        intro x
        have hregHdr : region trPtr 40 mHdr := by
          dsimp only [TranscriptHdrMem] at hHdr
          have hE : ((cell64 trPtr mdPtr ⋆ cell (t := i32) (trPtr + 8#64)
              (BitVec.ofNat 32 (cipherToId c).toNat) ⋆ cell (t := i32) (trPtr + 12#64) 0#32 ⋆
              cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
              cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
              cell64 (trPtr + 32#64) tr.buffer) ⋆ emp) mHdr := by simpa [sep_emp] using hHdr
          have r0 := cell64_to_region_sep (by fperm hE : (cell64 trPtr mdPtr ⋆ _) mHdr)
          have r1 := cell32_to_region_sep
            (by fperm r0 : (cell (t := i32) (trPtr + 8#64) _ ⋆ _) mHdr)
          have r2 := cell32_to_region_sep
            (by fperm r1 : (cell (t := i32) (trPtr + 12#64) _ ⋆ _) mHdr)
          have r3 := cell64_to_region_sep
            (by fperm r2 : (cell64 (trPtr + 16#64) _ ⋆ _) mHdr)
          have r4 := cell64_to_region_sep
            (by fperm r3 : (cell64 (trPtr + 24#64) _ ⋆ _) mHdr)
          have r5 := cell64_to_region_sep
            (by fperm r4 : (cell64 (trPtr + 32#64) _ ⋆ _) mHdr)
          have rAll : (region trPtr 40 ⋆ emp) mHdr := by
            rw [show (40 : Nat) = 8 + (4 + (4 + (8 + (8 + 8)))) from rfl,
              region_split (by decide), region_split (by decide), region_split (by decide),
              region_split (by decide), region_split (by decide)]
            simp only [BitVec.add_assoc]
            rw [show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl,
              show (8#64 : BitVec 64) + (4#64 + 4#64) = 16#64 from rfl,
              show (8#64 : BitVec 64) + (4#64 + (4#64 + 8#64)) = 24#64 from rfl,
              show (8#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + 8#64))) = 32#64 from rfl]
            fperm r5
          simpa [sep_emp] using rAll
        rcases hregHdr with ⟨hbs, hlen, rfl⟩
        rw [mem_At_iff, hlen]
      have htkL : (tr.toBytes.take 40).length = 40 := by
        rw [List.length_take_of_le (by rw [SSL_TRANSCRIPT.toBytes_length]; decide)]
      have hspTr : (Eq ((tr.toBytes.take 40).At trPtr) ⋆
          Eq ((tr.toBytes.drop 40).At (trPtr + 40#64))) (tr.At trPtr) := by
        have ha := Mem.At_append_sep (tr.toBytes.take 40) (tr.toBytes.drop 40) trPtr
          (by rw [List.length_take, List.length_drop, SSL_TRANSCRIPT.toBytes_length]; decide)
        rw [htkL, List.take_append_drop] at ha
        exact (congrFun ha (tr.At trPtr)).mp rfl
      rcases sep_iff.mp hspTr with ⟨_, _, huTr, hdTr, rfl, rfl⟩
      by_cases hk : k ∈ mHdr
      · have hkT : k ∈ (tr.toBytes.take 40).At trPtr := by
          rw [mem_At_iff, htkL]; exact (hdomHdr k).mp hk
        have hnb1 : k ∉ bs.At (trPtr + 40#64) := fun h => mem_inter_empty_iff.mp hd k hk h
        have hnb2 : k ∉ (tr.toBytes.drop 40).At (trPtr + 40#64) :=
          fun h => mem_inter_empty_iff.mp hdTr k hkT h
        have h1 := congrArg (fun mp => mp[k]?) hu
        have h2 := congrArg (fun mp => mp[k]?) huTr
        have heq := h1.trans h2.symm
        simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none hnb1, ExtHashMap.getElem?_eq_none hnb2,
          Option.none_or] at heq
        exact heq
      · have hnkT : k ∉ (tr.toBytes.take 40).At trPtr := by
          intro h; apply hk; rw [hdomHdr]; rwa [mem_At_iff, htkL] at h
        rw [ExtHashMap.getElem?_eq_none hk, ExtHashMap.getElem?_eq_none hnkT]
    have htkL : (tr.toBytes.take 40).length = 40 := by
      rw [List.length_take_of_le (by rw [SSL_TRANSCRIPT.toBytes_length]; decide)]
    have hspTr : (Eq ((tr.toBytes.take 40).At trPtr) ⋆
        Eq ((tr.toBytes.drop 40).At (trPtr + 40#64))) (tr.At trPtr) := by
      have ha := Mem.At_append_sep (tr.toBytes.take 40) (tr.toBytes.drop 40) trPtr
        (by rw [List.length_take, List.length_drop, SSL_TRANSCRIPT.toBytes_length]; decide)
      rw [htkL, List.take_append_drop] at ha
      exact (congrFun ha (tr.At trPtr)).mp rfl
    have hspM : (Eq ((tr.toBytes.take 40).At trPtr) ⋆ Eq (bs.At (trPtr + 40#64)))
        (tr.At trPtr) := by
      rw [← hHdrEq]; exact sep_iff.mpr ⟨mHdr, bs.At (trPtr + 40#64), hu, hd, rfl, rfl⟩
    exact sep_eq_cancel_left hspTr hspM
  exact ⟨mdPtr, htrErr, htrMd, hmdNe, hAddr, hmax, hDropEq ▸ hHash⟩

private theorem transcript_extract_bad_fields {ro : RoState} {trPtr : BitVec 64}
    {tr : SSL_TRANSCRIPT} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    (hbad : bt.getHash = none)
    (hst : TranscriptStructMem ro trPtr bt cid? tr.buffer (tr.At trPtr)) :
    tr.error ≠ 0#32 ∨ tr.md = 0#64 := by
  dsimp only [BufferedTranscript.getHash] at hbad
  dsimp only [TranscriptStructMem] at hst
  rcases hst with ⟨_, _, hmdSt⟩
  have htrAt : (TranscriptHdrMem trPtr tr.md tr.active_hash_type tr.error tr.buffer_len
      tr.buffer_cap tr.buffer ⋆ Eq ((tr.toBytes.drop 40).At (trPtr + 40#64))) (tr.At trPtr) := by
    rw [← transcript_At_eq_hdr]
  by_cases herr : bt.err = true
  · left
    have hErrLoad : ∃ err : BitVec 32, err ≠ 0#32 ∧
        (cell (t := i32) (trPtr + 12#64) err ⋆ fun _ => True) (tr.At trPtr) := by
      cases hmdEq : bt.md? with
      | none =>
        rw [hmdEq, herr] at hmdSt
        rcases hmdSt with ⟨_, actType, err, herrNe, hmT⟩
        dsimp only [TranscriptHdrMem] at hmT
        exact ⟨err, herrNe, sep_mono (fun _ _ => trivial)
          (by fperm hmT : (_ ⋆ cell (t := i32) (trPtr + 12#64) err) (tr.At trPtr))
          |> fun h => by fperm h⟩
      | some h =>
        rw [hmdEq, herr] at hmdSt
        rcases hmdSt with ⟨c, mdPtr, _, _, _, _, err, herrNe, hmT⟩
        dsimp only [TranscriptHdrMem] at hmT
        exact ⟨err, herrNe, sep_mono (fun _ _ => trivial)
          (by fperm hmT : (_ ⋆ cell (t := i32) (trPtr + 12#64) err) (tr.At trPtr))
          |> fun h => by fperm h⟩
    rcases hErrLoad with ⟨err, herrNe, h2⟩
    have h1 : (cell (t := i32) (trPtr + 12#64) tr.error ⋆ fun _ => True) (tr.At trPtr) := by
      dsimp only [TranscriptHdrMem] at htrAt
      exact sep_mono (fun _ _ => trivial)
        (by fperm htrAt : (_ ⋆ cell (t := i32) (trPtr + 12#64) tr.error) (tr.At trPtr))
        |> fun h => by fperm h
    rw [FC.cell_i32_eq_bytes] at h1 h2
    have hl1 := loadVal_toBytes_bits (n := 32) (by decide) h1
    have hl2 := loadVal_toBytes_bits (n := 32) (by decide) h2
    rw [BitVec.ofInt_toInt] at hl1 hl2
    rw [Option.some.inj (hl1.symm.trans hl2)]; exact herrNe
  · have herrF : bt.err = false := Bool.eq_false_iff.mpr herr
    rw [herrF] at hbad; simp only [Bool.false_eq_true, ↓reduceIte] at hbad
    cases hmdEq : bt.md? with
    | some _ => rw [hmdEq] at hbad; exact nomatch hbad
    | none =>
      right
      simp only [hmdEq, herrF, Bool.false_eq_true, ↓reduceIte] at hmdSt
      have hmT := hmdSt.2
      dsimp only [TranscriptHdrMem] at hmT htrAt
      have h1 : (cell64 trPtr tr.md ⋆ fun _ => True) (tr.At trPtr) :=
        sep_mono (fun _ _ => trivial)
          (by fperm htrAt : (_ ⋆ cell64 trPtr tr.md) (tr.At trPtr))
          |> fun h => by fperm h
      have h2 : (cell64 trPtr 0#64 ⋆ fun _ => True) (tr.At trPtr) :=
        sep_mono (fun _ _ => trivial)
          (by fperm hmT : (_ ⋆ cell64 trPtr 0#64) (tr.At trPtr))
          |> fun h => by fperm h
      have hl1 := loadVal_toBytes_bits (n := 64) (by decide) h1
      have hl2 := loadVal_toBytes_bits (n := 64) (by decide) h2
      rw [BitVec.ofInt_toInt] at hl1 hl2
      exact Option.some.inj (hl1.symm.trans hl2)

/-- Deterministic WP proof for `bssl_transcript_get_hash(tr, out, out_len)` against
`bsslTranscriptGetHashSpec ro`: returns `0#32` on error/uninitialized transcripts without
touching `out`/`out_len`, and deterministically returns `1#32` with exact `h.hash bt.hashedMsgs`,
`*out_len = h.digestLen`, zeroized stack `tmp[208]`, and `tr` preserved byte-for-byte. -/
public theorem bssl_transcript_get_hash_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMd : EvpMdDispatch ro Ψ) :
    ∀ xs m Q X, bsslTranscriptGetHashSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_transcript_get_hash_body xs m Q X := by
  rintro ⟨trPtr, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨tr, bt, cid?, R0, hst, hmTr, hrest⟩
  dsimp only [Func.wpRoInd, bssl_transcript_get_hash_body]
  cases hgh : bt.getHash with
  | none =>
    rw [hgh] at hrest; dsimp only at hrest
    have hbad := transcript_extract_bad_fields hgh hst
    clear hst
    rw [transcript_At_eq_hdr] at hmTr; dsimp only [TranscriptHdrMem] at hmTr
    rcases hbad with herr | hmd0
    · sym => fsteps_nogrp
    · by_cases herr : tr.error = 0#32 <;> (sym => fsteps_nogrp)
  | some digest =>
    rw [hgh] at hrest
    rcases hrest with ⟨h, R, hmdEq, hdisj, hm, hQ⟩
    have herrF : bt.err = false := by
      cases hb : bt.err
      · rfl
      · simp [BufferedTranscript.getHash, hb] at hgh
    have hDigEq : digest = h.hash bt.hashedMsgs := by
      simp [BufferedTranscript.getHash, herrF, hmdEq] at hgh; exact hgh.symm
    obtain ⟨mdPtr, htrErr, htrMd, hmdNe, hAddr, hmax, hHashCtx⟩ :=
      transcript_extract_live_fields herrF hmdEq hst
    obtain ⟨mdV, R_ro, _, hmdSize, hroV, _, _, hFinInd⟩ :=
      evpMdDispatch_lookup hMd h hAddr
    have hDropL : (tr.toBytes.drop 40).length = 208 := by
      simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length]
    have hTrRo : ∀ m1, Eq (tr.At trPtr) m1 → m1.inter ro.mem = ∅ := by
      intro m1 hm1; subst hm1
      exact region_inter_ro_of_sep hdisj
        (eq_At_to_region_sep (bs := tr.toBytes) (SSL_TRANSCRIPT.toBytes_length tr) (by fperm hm))
        (tr.At trPtr) ⟨tr.toBytes, SSL_TRANSCRIPT.toBytes_length tr, rfl⟩
    have hOutRo : ∀ m1, region outPtr h.digestLen m1 → m1.inter ro.mem = ∅ :=
      region_inter_ro_of_sep hdisj (by fperm hm)
    have hOutLenRo : ∀ m1, region outLenPtr 8 m1 → m1.inter ro.mem = ∅ :=
      region_inter_ro_of_sep hdisj (by fperm hm)
    clear hmTr hst
    have hmCells := hm
    rw [transcript_At_eq_hdr, htrErr, htrMd] at hmCells
    dsimp only [TranscriptHdrMem] at hmCells
    clear hm
    sym => fsteps_nogrp; tactic =>
      rename_i m1 pk _ _ hm1 hdisj1
      refine bind_stack_ptr hm1 fun tmpPtr htmpEq => ?_; subst htmpEq
      have htmpL : pk.length = 208 := by omega
      have hm : (Eq (tr.At trPtr) ⋆ region outPtr h.digestLen ⋆ region outLenPtr 8 ⋆ R) m := by
        rw [transcript_At_eq_hdr, htrErr, htrMd]; dsimp only [TranscriptHdrMem]; fperm hmCells
      have hm1' := sep_eq_m_elim hm hm1; clear hm1 hmCells
      have hTmpRo : ∀ mx, region tmpPtr 208 mx → mx.inter ro.mem = ∅ :=
        region_inter_ro_of_sep hdisj1 (eq_At_to_region_sep htmpL (by fperm hm1'))
      let R_cp : Mem 64 → Prop := fun mr =>
        (Eq (tr.At trPtr) ⋆ region outPtr h.digestLen ⋆ region outLenPtr 8 ⋆ R) mr ∧
        mr.inter ro.mem = ∅
      have hm1_cp : (region tmpPtr 208 ⋆ R_cp) m1 :=
        sep_carry_ro_disj hdisj1 (eq_At_to_region_sep htmpL (by fperm hm1'))
      have hRdHash : (∀ mr, R_cp mr →
            ∃ R', (Eq ((tr.toBytes.drop 40).At (trPtr + 40#64)) ⋆ R') mr) ∨
          (m1.inter ro.mem = ∅ ∧
            ∃ R_ro', (Eq ((tr.toBytes.drop 40).At (trPtr + 40#64)) ⋆ R_ro') ro.mem) := by
        left; intro mr hmr
        have hmr1 := hmr.1
        rw [transcript_At_eq_hdr] at hmr1
        exact ⟨TranscriptHdrMem trPtr tr.md tr.active_hash_type tr.error tr.buffer_len
            tr.buffer_cap tr.buffer ⋆ region outPtr h.digestLen ⋆ region outLenPtr 8 ⋆ R,
          by fperm hmr1⟩
      refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨tr.toBytes.drop 40, R_cp,
        (by dsimp only [Arg.val]; rw [hDropL]; rfl),
        (by dsimp only [Arg.val]
            (try rw [show tmpPtr + BitVec.signExtend 64 0#32 = tmpPtr from by simp])
            rw [show (208 : BitVec 64).toNat = 208 from rfl]
            exact hm1_cp),
        (by dsimp only [Arg.val]
            (try rw [show trPtr + 40#64 + BitVec.signExtend 64 0#32 = trPtr + 40#64 from by simp])
            exact hRdHash),
        fun m2 hm2 => ?_⟩))
      dsimp only [Arg.val] at hm2
      (try rw [show tmpPtr + BitVec.signExtend 64 0#32 = tmpPtr from by simp] at hm2)
      obtain ⟨hdisj2, hm2'⟩ := sep_restore_ro_disj
        (fun mx (hx : Eq ((tr.toBytes.drop 40).At tmpPtr) mx) =>
          hTmpRo mx ⟨tr.toBytes.drop 40, hDropL, hx.symm⟩) hm2
      have hTmpCtx : HashCtxMem h bt.hashedMsgs tmpPtr ((tr.toBytes.drop 40).At tmpPtr) :=
        hashCtxMem_relocate h bt.hashedMsgs (trPtr + 40#64) tmpPtr (tr.toBytes.drop 40) hDropL
          hHashCtx
      have hm2Load : (TranscriptHdrMem trPtr mdPtr tr.active_hash_type 0#32 tr.buffer_len
          tr.buffer_cap tr.buffer ⋆ Eq ((tr.toBytes.drop 40).At (trPtr + 40#64)) ⋆
          Eq ((tr.toBytes.drop 40).At tmpPtr) ⋆ region outPtr h.digestLen ⋆
          region outLenPtr 8 ⋆ R) m2 := by
        rw [transcript_At_eq_hdr, htrErr, htrMd] at hm2'; fperm hm2'
      clear hm2 hm2'
      dsimp only [TranscriptHdrMem] at hm2Load
      sym => fsteps_nogrp; tactic =>
        have hm2' : (Eq ((tr.toBytes.drop 40).At tmpPtr) ⋆
            (Eq (tr.At trPtr) ⋆ region outPtr h.digestLen ⋆ region outLenPtr 8 ⋆ R)) m2 := by
          rw [transcript_At_eq_hdr, htrErr, htrMd]; dsimp only [TranscriptHdrMem]; fperm hm2Load
        let R_f : Mem 64 → Prop := fun mr =>
          (Eq (tr.At trPtr) ⋆ region outLenPtr 8 ⋆ R) mr ∧ mr.inter ro.mem = ∅
        have hm2Ctx : (region outPtr h.digestLen ⋆ HashCtxMem h bt.hashedMsgs tmpPtr ⋆ R_f) m2 := by
          have hm2c : (HashCtxMem h bt.hashedMsgs tmpPtr ⋆
              (Eq (tr.At trPtr) ⋆ region outPtr h.digestLen ⋆ region outLenPtr 8 ⋆ R)) m2 :=
            sep_mono (fun _ hx => hx ▸ hTmpCtx) hm2'
          have hc := sep_carry_ro_disj hdisj2
            (by fperm hm2c :
              ((region outPtr h.digestLen ⋆ HashCtxMem h bt.hashedMsgs tmpPtr) ⋆
                (Eq (tr.At trPtr) ⋆ region outLenPtr 8 ⋆ R)) m2)
          fperm hc
        refine wpRoInd_callInd_m (Q' := fun _ m3 =>
          (Eq ((h.hash bt.hashedMsgs).At outPtr) ⋆ region tmpPtr 208 ⋆ R_f) m3)
          (by dsimp only [vals, Arg.val]
              (try rw [show tmpPtr + BitVec.signExtend 64 0#32 = tmpPtr from by simp])
              exact hFinInd outPtr tmpPtr bt.hashedMsgs R_f m2 _ hmax hm2Ctx fun _ hm3 => hm3)
          fun () m3 hm3 => ?_
        let R_z : Mem 64 → Prop := Eq ((h.hash bt.hashedMsgs).At outPtr) ⋆ R_f
        refine wpRoInd_call_m hZero ⟨R_z,
          (by dsimp only [Arg.val, R_z]
              (try rw [show tmpPtr + BitVec.signExtend 64 0#32 = tmpPtr from by simp])
              rw [show (208 : BitVec 64).toNat = 208 from rfl]
              fperm hm3),
          fun m4 hm4 => ?_⟩
        dsimp only [Arg.val, R_z] at hm4
        (try rw [show tmpPtr + BitVec.signExtend 64 0#32 = tmpPtr from by simp] at hm4)
        rw [show (208 : BitVec 64).toNat = 208 from rfl] at hm4
        have hdisj4 : m4.inter ro.mem = ∅ :=
          (sep_restore_ro_disj
            (sep_inter_ro_union
              (fun mx (hx : Eq ((List.replicate 208 0).At tmpPtr) mx) =>
                hTmpRo mx ⟨List.replicate 208 0, List.length_replicate, hx.symm⟩)
              (fun mx (hx : Eq ((h.hash bt.hashedMsgs).At outPtr) mx) =>
                hOutRo mx ⟨h.hash bt.hashedMsgs, h.hash_length bt.hashedMsgs, hx.symm⟩))
            (by fperm hm4 :
              ((Eq ((List.replicate 208 0).At tmpPtr) ⋆ Eq ((h.hash bt.hashedMsgs).At outPtr)) ⋆
                R_f) m4)).1
        have hm4' : (Eq ((List.replicate 208 0).At tmpPtr) ⋆ Eq ((h.hash bt.hashedMsgs).At outPtr) ⋆
            Eq (tr.At trPtr) ⋆ region outLenPtr 8 ⋆ R) m4 := by
          have hno := sep_mono (fun _ h => h.1)
            (by fperm hm4 : (R_f ⋆ _) m4)
          fperm hno
        obtain ⟨olBs, holL, hm4ol⟩ := region_to_eq_At (by fperm hm4' : (region outLenPtr 8 ⋆ _) m4)
        let oldOutLen : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes olBs)
        have holCell : Eq (olBs.At outLenPtr) = cell64 outLenPtr oldOutLen := by
          change Eq (olBs.At outLenPtr) = Eq ((Int.toBytes 8 oldOutLen.toInt).At outLenPtr)
          rw [FC.toBytes_ofInt_ofBytes 64 8 rfl holL]
        rw [holCell] at hm4ol
        rw [transcript_At_eq_hdr, htrErr, htrMd] at hm4ol
        dsimp only [TranscriptHdrMem] at hm4ol
        clear hm4 hm4'
        sym => fsteps_nogrp; tactic =>
          rename_i m5 hm5 _
          have hr5 := eq_At_to_region_sep (bs := List.replicate 208 0) (n := 208)
            (List.length_replicate ..) (by fperm hm5)
          obtain ⟨m6, hm6s, hm6p⟩ := sep_region_reclaim_l hr5
          refine ⟨m6, hm6s, ?_⟩
          sym => fsteps_nogrp; tactic =>
            have hszCast : BitVec.setWidth 64 mdV.md_size = BitVec.ofNat 64 h.digestLen := by
              rw [hmdSize]; cases h <;> decide
            rw [hszCast] at hm6p
            rw [hDigEq, transcript_At_eq_hdr, htrErr, htrMd]
            dsimp only [TranscriptHdrMem]; fperm hm6p

#assert_std3 bssl_transcript_get_hash_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
