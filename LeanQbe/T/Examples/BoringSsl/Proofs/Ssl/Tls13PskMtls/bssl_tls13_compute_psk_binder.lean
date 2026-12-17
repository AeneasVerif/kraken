/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_compute_psk_binder`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

private theorem sep_eq_cancel_l_cpb {m1 m2 m1' m2' : Mem 64}
    (h1 : (Eq m1 ⋆ Eq m2) m1') (h2 : (Eq m1 ⋆ Eq m2') m1') : m2 = m2' := by
  rcases sep_iff.mp h1 with ⟨_, _, hu1, hd1, rfl, rfl⟩
  rcases sep_iff.mp h2 with ⟨_, _, hu2, hd2, rfl, rfl⟩
  apply ExtHashMap.ext_getElem?; intro k
  have heq : (m1.union m2)[k]? = (m1.union m2')[k]? :=
    (congrArg (fun mp => mp[k]?) hu1).trans (congrArg (fun mp => mp[k]?) hu2).symm
  by_cases hkm1 : k ∈ m1
  · rw [ExtHashMap.getElem?_eq_none (fun h => Tls13Enc.mem_inter_empty_iff.mp hd1 k hkm1 h),
      ExtHashMap.getElem?_eq_none (fun h => Tls13Enc.mem_inter_empty_iff.mp hd2 k hkm1 h)]
  · simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hkm1, Option.or_none] at heq
    exact heq

private theorem tr_extract_md_none {ro : RoState} {p : BitVec 64} {tr : SSL_TRANSCRIPT}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    (hnone : bt.md? = none)
    (hst : TranscriptStructMem ro p bt cid? tr.buffer (tr.At p)) : tr.md = 0#64 := by
  dsimp only [TranscriptStructMem] at hst; rw [hnone] at hst
  have htrAt : (TranscriptHdrMem p tr.md tr.active_hash_type tr.error tr.buffer_len
      tr.buffer_cap tr.buffer ⋆ Eq ((tr.toBytes.drop 40).At (p + 40#64))) (tr.At p) := by
    rw [← transcript_At_eq_hdr]
  have h1 : (cell64 p tr.md ⋆ fun _ => True) (tr.At p) := by
    dsimp only [TranscriptHdrMem] at htrAt
    exact sep_mono (fun _ _ => trivial) (by fperm htrAt : (_ ⋆ cell64 p tr.md) (tr.At p))
      |> fun h => by fperm h
  have h2 : (cell64 p 0#64 ⋆ fun _ => True) (tr.At p) := by
    rcases hst with ⟨_, _, _, hm⟩
    by_cases herr : bt.err = true
    · rw [ite_eq_left herr] at hm
      rcases hm with ⟨_, _, _, hmT⟩; dsimp only [TranscriptHdrMem] at hmT
      exact sep_mono (fun _ _ => trivial) (by fperm hmT : (_ ⋆ cell64 p 0#64) (tr.At p))
        |> fun h => by fperm h
    · rw [ite_eq_right herr] at hm; dsimp only [TranscriptHdrMem] at hm
      exact sep_mono (fun _ _ => trivial) (by fperm hm : (_ ⋆ cell64 p 0#64) (tr.At p))
        |> fun h => by fperm h
  have hl1 := loadVal_toBytes_bits (n := 64) (by decide) h1
  have hl2 := loadVal_toBytes_bits (n := 64) (by decide) h2
  rw [BitVec.ofInt_toInt] at hl1 hl2
  exact Option.some.inj (hl1.symm.trans hl2)

private theorem tr_extract_live_cpb {ro : RoState} {p : BitVec 64} {tr : SSL_TRANSCRIPT}
    {bt : BufferedTranscript} {c : Tls13Cipher}
    (herr : bt.err = false) (hmd : bt.md? = some c.hash)
    (hst : TranscriptStructMem ro p bt (some c) tr.buffer (tr.At p)) :
    ∃ mdPtr : BitVec 64,
      tr.md = mdPtr ∧ mdPtr ≠ 0#64 ∧ tr.error = 0#32 ∧
      tr.active_hash_type = BitVec.ofNat 32 (cipherToId c).toNat ∧
      ro.addr (evpMdSym c.hash) = some mdPtr ∧
      bt.hashedMsgs.length < maxHashMsgBytes c.hash ∧
      HashCtxMem c.hash bt.hashedMsgs (p + 40#64) ((tr.toBytes.drop 40).At (p + 40#64)) := by
  dsimp only [TranscriptStructMem] at hst; rw [hmd, herr] at hst
  rcases hst with ⟨_, _, c', mdPtr, hcid', _, haddr, hmdNz, hmax, hmT⟩
  have hcEq : c = c' := Option.some.inj hcid'
  subst hcEq
  obtain ⟨mHdr, mHash, hu, hd, hHdr, hHash⟩ := sep_iff.mp hmT
  obtain ⟨bs, hbsL, rfl⟩ := hashCtxMem_to_bytes c.hash bt.hashedMsgs (p + 40#64) mHash hHash
  have htrAt : (TranscriptHdrMem p tr.md tr.active_hash_type tr.error tr.buffer_len
      tr.buffer_cap tr.buffer ⋆ Eq ((tr.toBytes.drop 40).At (p + 40#64))) (tr.At p) := by
    rw [← transcript_At_eq_hdr]
  have hmT' : (TranscriptHdrMem p mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
      (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) tr.buffer ⋆
      Eq (bs.At (p + 40#64))) (tr.At p) :=
    sep_iff.mpr ⟨mHdr, bs.At (p + 40#64), hu, hd, hHdr, rfl⟩
  have hmdEq : tr.md = mdPtr := by
    dsimp only [TranscriptHdrMem] at htrAt hmT'
    have hl1 := loadVal_toBytes_bits (n := 64) (by decide)
      (by fperm htrAt : (cell64 p tr.md ⋆ _) (tr.At p))
    have hl2 := loadVal_toBytes_bits (n := 64) (by decide)
      (by fperm hmT' : (cell64 p mdPtr ⋆ _) (tr.At p))
    rw [BitVec.ofInt_toInt] at hl1 hl2; exact Option.some.inj (hl1.symm.trans hl2)
  have hactEq : tr.active_hash_type = BitVec.ofNat 32 (cipherToId c).toNat := by
    dsimp only [TranscriptHdrMem] at htrAt hmT'
    have h1 : (cell (t := i32) (p + 8#64) tr.active_hash_type ⋆
        (cell64 p tr.md ⋆ cell (t := i32) (p + 12#64) tr.error ⋆ cell64 (p + 16#64) tr.buffer_len ⋆
         cell64 (p + 24#64) tr.buffer_cap ⋆ cell64 (p + 32#64) tr.buffer ⋆
         Eq ((tr.toBytes.drop 40).At (p + 40#64)))) (tr.At p) := by fperm htrAt
    have h2 : (cell (t := i32) (p + 8#64) (BitVec.ofNat 32 (cipherToId c).toNat) ⋆
        (cell64 p mdPtr ⋆ cell (t := i32) (p + 12#64) 0#32 ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
         cell64 (p + 32#64) tr.buffer ⋆ Eq (bs.At (p + 40#64)))) (tr.At p) := by fperm hmT'
    rw [FC.cell_i32_eq_bytes] at h1 h2
    have hl1 := loadVal_toBytes_bits (n := 32) (by decide) h1
    have hl2 := loadVal_toBytes_bits (n := 32) (by decide) h2
    rw [BitVec.ofInt_toInt] at hl1 hl2; exact Option.some.inj (hl1.symm.trans hl2)
  have herrEq : tr.error = 0#32 := by
    dsimp only [TranscriptHdrMem] at htrAt hmT'
    have h1 : (cell (t := i32) (p + 12#64) tr.error ⋆
        (cell64 p tr.md ⋆ cell (t := i32) (p + 8#64) tr.active_hash_type ⋆
         cell64 (p + 16#64) tr.buffer_len ⋆ cell64 (p + 24#64) tr.buffer_cap ⋆
         cell64 (p + 32#64) tr.buffer ⋆ Eq ((tr.toBytes.drop 40).At (p + 40#64)))) (tr.At p) :=
      by fperm htrAt
    have h2 : (cell (t := i32) (p + 12#64) 0#32 ⋆
        (cell64 p mdPtr ⋆ cell (t := i32) (p + 8#64) (BitVec.ofNat 32 (cipherToId c).toNat) ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
         cell64 (p + 32#64) tr.buffer ⋆ Eq (bs.At (p + 40#64)))) (tr.At p) := by fperm hmT'
    rw [FC.cell_i32_eq_bytes] at h1 h2
    have hl1 := loadVal_toBytes_bits (n := 32) (by decide) h1
    have hl2 := loadVal_toBytes_bits (n := 32) (by decide) h2
    rw [BitVec.ofInt_toInt] at hl1 hl2; exact Option.some.inj (hl1.symm.trans hl2)
  have hDropEq : (tr.toBytes.drop 40).At (p + 40#64) = bs.At (p + 40#64) := by
    have htkL : (tr.toBytes.take 40).length = 40 := by
      rw [List.length_take_of_le (by rw [SSL_TRANSCRIPT.toBytes_length]; decide)]
    have hspTr : (Eq ((tr.toBytes.take 40).At p) ⋆ Eq ((tr.toBytes.drop 40).At (p + 40#64)))
        (tr.At p) := by
      have ha := Mem.At_append_sep (tr.toBytes.take 40) (tr.toBytes.drop 40) p
        (by rw [List.length_take, List.length_drop, SSL_TRANSCRIPT.toBytes_length]; decide)
      rw [htkL, List.take_append_drop] at ha
      exact (congrFun ha (tr.At p)).mp rfl
    have hHdrEq : mHdr = (tr.toBytes.take 40).At p := by
      apply ExtHashMap.ext_getElem?; intro k
      have hregHdr : region p 40 mHdr := by
        dsimp only [TranscriptHdrMem] at hHdr
        have hE : ((cell64 p mdPtr ⋆ cell (t := i32) (p + 8#64)
            (BitVec.ofNat 32 (cipherToId c).toNat) ⋆ cell (t := i32) (p + 12#64) 0#32 ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
            cell64 (p + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
            cell64 (p + 32#64) tr.buffer) ⋆ emp) mHdr := by simpa [sep_emp] using hHdr
        have r0 := SslTranscript.cell64_to_region_sep (by fperm hE : (cell64 p mdPtr ⋆ _) mHdr)
        have r1 := cell32_to_region_sep (by fperm r0 : (cell (t := i32) (p + 8#64) _ ⋆ _) mHdr)
        have r2 := cell32_to_region_sep (by fperm r1 : (cell (t := i32) (p + 12#64) _ ⋆ _) mHdr)
        have r3 := SslTranscript.cell64_to_region_sep
          (by fperm r2 : (cell64 (p + 16#64) _ ⋆ _) mHdr)
        have r4 := SslTranscript.cell64_to_region_sep
          (by fperm r3 : (cell64 (p + 24#64) _ ⋆ _) mHdr)
        have r5 := SslTranscript.cell64_to_region_sep
          (by fperm r4 : (cell64 (p + 32#64) _ ⋆ _) mHdr)
        have rAll : (region p 40 ⋆ emp) mHdr := by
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
      have hdomHdr : ∀ x, x ∈ mHdr ↔ ∃ i < 40, x = p + BitVec.ofNat 64 i := by
        intro x; rcases hregHdr with ⟨hbs, hl, rfl⟩; rw [mem_At_iff, hl]
      rcases sep_iff.mp hspTr with ⟨_, _, huTr, hdTr, rfl, rfl⟩
      by_cases hk : k ∈ mHdr
      · have hkT : k ∈ (tr.toBytes.take 40).At p := by
          rw [mem_At_iff, htkL]; exact (hdomHdr k).mp hk
        have hnb1 : k ∉ bs.At (p + 40#64) := fun h => Tls13Enc.mem_inter_empty_iff.mp hd k hk h
        have hnb2 : k ∉ (tr.toBytes.drop 40).At (p + 40#64) :=
          fun h => Tls13Enc.mem_inter_empty_iff.mp hdTr k hkT h
        have heq := (congrArg (fun mp => mp[k]?) hu).trans (congrArg (fun mp => mp[k]?) huTr).symm
        simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none hnb1, ExtHashMap.getElem?_eq_none hnb2,
          Option.none_or] at heq
        exact heq
      · have hnkT : k ∉ (tr.toBytes.take 40).At p := fun h =>
          hk ((hdomHdr k).mpr (by rwa [mem_At_iff, htkL] at h))
        rw [ExtHashMap.getElem?_eq_none hk, ExtHashMap.getElem?_eq_none hnkT]
    have hspM : (Eq ((tr.toBytes.take 40).At p) ⋆ Eq (bs.At (p + 40#64))) (tr.At p) := by
      rw [← hHdrEq]; exact sep_iff.mpr ⟨mHdr, bs.At (p + 40#64), hu, hd, rfl, rfl⟩
    exact sep_eq_cancel_l_cpb hspTr hspM
  exact ⟨mdPtr, hmdEq, hmdNz, herrEq, hactEq, haddr, hmax, hDropEq ▸ hHash⟩

private theorem tr_struct_to_val {ro : RoState} {p : BitVec 64} {bt : BufferedTranscript}
    {c : Tls13Cipher} {m : Mem 64}
    (hmd : bt.md? = some c.hash) (herr : bt.err = false)
    (hm : TranscriptStructMem ro p bt (some c) 0#64 m) :
    ∃ tr : SSL_TRANSCRIPT, tr.buffer = 0#64 ∧ m = tr.At p ∧
      TranscriptStructMem ro p bt (some c) tr.buffer (tr.At p) := by
  dsimp only [TranscriptStructMem] at hm; rw [hmd, herr] at hm
  rcases hm with ⟨hcap, hbl, c', mdPtr, hcid', _, haddr, hmdNz, hmax, hmSep⟩
  have hcEq : c = c' := Option.some.inj hcid'; subst hcEq
  rcases sep_iff.mp hmSep with ⟨mHdr, mHash, hu, hd, hHdr, hHash⟩
  obtain ⟨bs, hbsL, rfl⟩ := hashCtxMem_to_bytes c.hash bt.hashedMsgs (p + 40#64) mHash hHash
  let tr : SSL_TRANSCRIPT :=
    { md := mdPtr, active_hash_type := BitVec.ofNat 32 (cipherToId c).toNat, error := 0#32,
      buffer_len := BitVec.ofNat 64 bt.buffer.length, buffer_cap := BitVec.ofNat 64 bt.bufferCap,
      buffer := 0#64, hash := { _bytes := BitVec.ofInt 1664 (Int.ofBytes bs) } }
  have htrDrop : tr.toBytes.drop 40 = bs := by
    have hlen := SSL_TRANSCRIPT.toBytes_length tr
    have htk : (tr.toBytes.drop 40).take 208 = tr.toBytes.drop 40 :=
      List.take_of_length_le (by rw [List.length_drop, hlen]; omega)
    rw [← htk, SSL_TRANSCRIPT.slice_hash tr]
    exact toBytes_ofInt_ofBytes_eq 208 bs hbsL
  have hEqAt : m = tr.At p := by
    have h1 : (Eq (tr.At p)) m := by
      rw [transcript_At_eq_hdr tr p, htrDrop]
      exact sep_iff.mpr ⟨mHdr, bs.At (p + 40#64), hu, hd, hHdr, rfl⟩
    exact h1.symm
  refine ⟨tr, rfl, hEqAt, ?_⟩
  dsimp only [TranscriptStructMem]; rw [hmd, herr]
  refine ⟨hcap, hbl, c, mdPtr, rfl, rfl, haddr, hmdNz, hmax, ?_⟩
  rw [← hEqAt]; exact hmSep

private theorem tr_initVal_structMem {ro : RoState} {p : BitVec 64} :
    TranscriptStructMem ro p (BufferedTranscript.init 0) none 0#64
      ((transcriptInitVal 0#64 0#64).At p) := by
  dsimp only [TranscriptStructMem, BufferedTranscript.init]
  refine ⟨by decide, by decide, rfl, ?_⟩
  have h1 : (TranscriptHdrMem p 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      Eq (((transcriptInitVal 0#64 0#64).toBytes.drop 40).At (p + 40#64)))
      ((transcriptInitVal 0#64 0#64).At p) := by
    have h := congrFun (transcript_At_eq_hdr (transcriptInitVal 0#64 0#64) p)
      ((transcriptInitVal 0#64 0#64).At p)
    exact h.mp rfl
  exact sep_mono_r (fun _ heq =>
    ⟨(transcriptInitVal 0#64 0#64).toBytes.drop 40,
      by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length], heq.symm⟩) h1

private theorem tr_struct_to_region_248 {p : BitVec 64} {tr : SSL_TRANSCRIPT}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (TranscriptHdrMem p tr.md tr.active_hash_type tr.error tr.buffer_len
      tr.buffer_cap tr.buffer ⋆ Eq ((List.replicate 208 (0 : UInt8)).At (p + 40#64)) ⋆ F) m) :
    (region p 248 ⋆ F) m := by
  dsimp only [TranscriptHdrMem] at hm
  have r0 := SslTranscript.cell64_to_region_sep (by fperm hm : (cell64 p tr.md ⋆ _) m)
  have r1 := cell32_to_region_sep (by fperm r0 : (cell (t := i32) (p + 8#64) _ ⋆ _) m)
  have r2 := cell32_to_region_sep (by fperm r1 : (cell (t := i32) (p + 12#64) _ ⋆ _) m)
  have r3 := SslTranscript.cell64_to_region_sep (by fperm r2 : (cell64 (p + 16#64) _ ⋆ _) m)
  have r4 := SslTranscript.cell64_to_region_sep (by fperm r3 : (cell64 (p + 24#64) _ ⋆ _) m)
  have r5 := SslTranscript.cell64_to_region_sep (by fperm r4 : (cell64 (p + 32#64) _ ⋆ _) m)
  have r6 := bytes_At_to_region (n := 208) List.length_replicate
    (by fperm r5 : (Eq ((List.replicate 208 (0 : UInt8)).At (p + 40#64)) ⋆ _) m)
  have hsp : region p 248 =
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆
       region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
       region (p + 40#64) 208) := by
    rw [show (248 : Nat) = 8 + (4 + (4 + (8 + (8 + (8 + 208))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide)]
    simp only [BitVec.add_assoc]
    rw [show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl,
      show (8#64 : BitVec 64) + (4#64 + 4#64) = 16#64 from rfl,
      show (8#64 : BitVec 64) + (4#64 + (4#64 + 8#64)) = 24#64 from rfl,
      show (8#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + 8#64))) = 32#64 from rfl,
      show (8#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + (8#64 + 8#64)))) = 40#64 from rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hsp]; fperm r6

private theorem load_md_size_ro_cpb {ro : RoState} {h : Tls13Hash} {mdPtr : BitVec 64}
    {m : Mem 64} (hMdRo : EvpMdRo ro) (haddr : ro.addr (evpMdSym h) = some mdPtr)
    (hdisj : m.inter ro.mem = ∅) :
    loadVal (roLoadMem ro.mem m) i32 (mdPtr + 4#64) = some (BitVec.ofNat 32 h.digestLen) := by
  have hv : EvpMdVtableRo ro h := by
    cases h
    · exact hMdRo.1
    · exact hMdRo.2
  rcases hv with ⟨mdPtr', mdV, R_ro, haddr', _, hsz, hro⟩
  have hpeq : mdPtr' = mdPtr := Option.some.inj (haddr'.symm.trans haddr)
  subst hpeq
  have hld := loadVal_bits_ro_off ro mdPtr' mdV.toBytes 56 4 32 mdV.md_size R_ro m
    hdisj (EVP_MD.toBytes_length mdV) (by decide) (by decide)
    (by simpa [Ty.bytes, Ty.size, c0ScalarToBytes] using EVP_MD.slice_md_size mdV) hro
  rw [show BitVec.ofInt 64 (4 : Nat) = 4#64 from rfl, hsz] at hld
  exact hld

private theorem wpRoInd_stackalloc_zero48_cpb {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {k : BitVec 64 → Cont rs → Expr Val Cont rs} {done : Tup Val rs → Expr Val Cont rs}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hdisj : m0.inter ro.mem = ∅)
    (hk : ∀ (p : BitVec 64) (m1 : Mem 64) (d : Cont rs),
      p ≠ 0#64 → m1.inter ro.mem = ∅ →
      (∀ mp, region p 48 mp → mp.inter ro.mem = ∅) →
      (region p 48 ⋆ Eq m0) m1 →
      (∀ r mo, (∃ mf, (Eq mf ⋆ region p 48) mo ∧ wpRoInd ro Γ Ψ Q X (done r) mf) → d r mo) →
      wpRoInd ro Γ Ψ (fun r mo => ∃ mf, (Eq mf ⋆ region p 48) mo ∧ Q r mf)
        (fun f cs xs => X f cs xs ⋆ region p 48) (k p d) m1) :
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
        have h1 : (Eq m0 ⋆ region p 48) m1 := sep_mono_r (fun _ h => ⟨pk6, by omega, h.symm⟩) hm1
        fperm h1
      exact hk p m1 d hpNz hdisj1 (region_inter_ro_of_mem_disj hdisj1 hreg) hreg hd

set_option maxHeartbeats 500000 in
private theorem cpb_after_tmp_init_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hTrGet : Γ.Has "bssl_transcript_get_hash" (bsslTranscriptGetHashSpec ro))
    (hFromHash : Γ.Has "bssl_tls13_compute_psk_binder_from_hash"
      (bsslTls13ComputePskBinderFromHashSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {pTmp sessPtr chPtr chTruncLen outPtr outLenPtr : BitVec 64}
    {sess : BSSL_SSL_SESSION} {c : Tls13Cipher} {priorMsgs chBs : List UInt8}
    {R : Mem 64 → Prop} {m0 mIn : Mem 64} {Q : Post [i32]} {X : XPost} {dTmp : Cont [i32]}
    (houtNz : outPtr ≠ 0#64) (holNz : outLenPtr ≠ 0#64)
    (hcid : cipherIdToCipher? sess.cipher_id = some c)
    (hdisj0 : m0.inter ro.mem = ∅) (hdisjIn : mIn.inter ro.mem = ∅)
    (hchL : chBs.length = chTruncLen.toNat)
    (hmaxHash : priorMsgs.length + chBs.length < maxHashMsgBytes c.hash)
    (hm0 : (Eq (sess.At sessPtr) ⋆ region outPtr c.hash.digestLen ⋆
      cell64 outLenPtr 0#64 ⋆ R) m0)
    (hm0Ch : ∃ R_ch, (Eq (chBs.At chPtr) ⋆ R_ch) m0)
    (hroTmp : ∀ mp, region pTmp 248 mp → mp.inter ro.mem = ∅)
    (hmIn : (TranscriptStructMem ro pTmp
      { md? := some c.hash, err := false, hashedMsgs := priorMsgs, buffer := [], bufferCap := 0 }
      (some c) 0#64 ⋆ Eq m0) mIn)
    (hdTmp : ∀ r mo, (∃ mf, (Eq mf ⋆ region pTmp 248) mo ∧ Q r mf) → dTmp r mo)
    (hQ : ∀ m',
      (Eq (sess.At sessPtr) ⋆
        Eq ((computePskBinder (pmKdf c.hash) priorMsgs
          ((c0ArrToByteList sess.secret).take c.hash.digestLen) chBs).At outPtr) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 c.hash.digestLen) ⋆ R) m' →
      Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ
      (fun r mo => ∃ mf, (Eq mf ⋆ region pTmp 248) mo ∧ Q r mf)
      (fun f cs xs => X f cs xs ⋆ region pTmp 248)
      (.stackalloc 48 1 (ts := [i32]) (fun pTh dTh =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pTh)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pTh, Arg.imm 8#64, ()) } fun a1 =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var a1.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pTh, Arg.imm 16#64, ()) } fun a2 =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var a2.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pTh, Arg.imm 24#64, ()) } fun a3 =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var a3.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pTh, Arg.imm 32#64, ()) } fun a4 =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var a4.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pTh, Arg.imm 40#64, ()) } fun a5 =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var a5.fst)
        (.stackalloc 8 8 (ts := [i32]) (fun pThLen dThLen =>
          .store (t := i64) (Arg.imm 0#64) (Arg.var pThLen)
          (.call "bssl_transcript_update" (as := [i64, i64, i64]) (bs := [i32])
            (Arg.var pTmp, Arg.var chPtr, Arg.var chTruncLen, ()) fun ok1 =>
          .group (sig := [[i32]]) (fun _ => Blocks.cons (fun ok2 =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pTmp, Arg.imm 40#64, ()) } fun h0 =>
            .let_ { sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm 0#32, ()) } fun h1 =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.fst, Arg.var h1.fst, ()) } fun h2 =>
            .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
              (Arg.var h2.fst, Arg.imm 208#64, ()) fun _ =>
            .group (sig := [[i32]]) (fun _ => Blocks.cons (fun ok3 =>
              .let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 0#32, ()) } fun z0 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pTh, Arg.var z0.fst, ()) } fun z1 =>
              .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                (Arg.var z1.fst, Arg.imm 48#64, ()) fun _ =>
              .jump dThLen (Arg.var ok3.fst, ())) Blocks.nil)
            fun J3 =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var ok2.fst, Arg.imm 1#32, ()) } fun eq1 =>
              .jnz (Arg.var eq1.fst)
                (.load i64 (Arg.var pThLen) fun ldThL =>
                 .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var ldThL,
                                  Arg.var (BitVec.ofNat 64 c.hash.digestLen), ()) } fun eqH =>
                 .jnz (Arg.var eqH.fst)
                   (.load i16 (Arg.var sessPtr) fun cidLd =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var sessPtr, Arg.imm 16#64, ()) } fun sc0 =>
                    .let_ { sig := [i32], code := OpCode.sext 32 64,
                            args := (Arg.imm 0#32, ()) } fun sc1 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var sc0.fst, Arg.var sc1.fst, ()) } fun sc =>
                    .let_ { sig := [i32], code := OpCode.sext 32 64,
                            args := (Arg.imm 0#32, ()) } fun th0 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var pTh, Arg.var th0.fst, ()) } fun thp =>
                    .call "bssl_tls13_compute_psk_binder_from_hash"
                      (as := [i16, i64, i64, i64, i64, i64]) (bs := [i32])
                      (Arg.var cidLd, Arg.var sc.fst, Arg.var (BitVec.ofNat 64 c.hash.digestLen),
                       Arg.var thp.fst, Arg.var outPtr, Arg.var outLenPtr, ()) fun okFH =>
                    .jump J3.fst (Arg.var okFH.fst, ()))
                   (.jump J3.fst (Arg.imm 0#32, ())))
                (.jump J3.fst (Arg.imm 0#32, ()))) Blocks.nil)
          fun J2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var ok1.fst, Arg.imm 1#32, ()) } fun eq1 =>
            .jnz (Arg.var eq1.fst)
              (.let_ { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 0#32, ()) } fun t0 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pTh, Arg.var t0.fst, ()) } fun t1 =>
               .call "bssl_transcript_get_hash" (as := [i64, i64, i64]) (bs := [i32])
                 (Arg.var pTmp, Arg.var t1.fst, Arg.var pThLen, ()) fun okG =>
               .jump J2.fst (Arg.var okG.fst, ()))
              (.jump J2.fst (Arg.var ok1.fst, ()))))
          (fun r => .jump dTh (Arg.var r.fst, ())))))))))
        (fun r => .jump dTmp (Arg.var r.fst, ()))) mIn := by
  let h := c.hash
  let bt1 : BufferedTranscript :=
    { md? := some h, err := false, hashedMsgs := priorMsgs, buffer := [], bufferCap := 0 }
  refine wpRoInd_stackalloc_zero48_cpb hNullRo hdisjIn
    fun pTh m1 dTh hpThNz hdisj1 hroTh hm1 hdTh => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct (size := 8) (align := 8)
    ⟨by decide, by decide, by decide⟩
    fun pThLen bsL _ hbsL hroL m2 hm2 dThLen hdThLen => ?_
  have hdisj2 : m2.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hdisj1 hm2 hroL
  have hroThLen : ∀ ma, region pThLen 8 ma → ma.inter ro.mem = ∅ := by
    rintro ma ⟨b, hb, rfl⟩; exact bytes_inter_ro_same_len hroL (by omega)
  dsimp only [bytes] at hm2
  obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl
    (sep_mono (fun _ h => ⟨bsL, by rw [hbsL]; rfl, h.symm⟩)
      (by fperm hm2 : (Eq (bsL.At pThLen) ⋆ _) m2))
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m3 _ hm3 hdisj3
      change (cell64 pThLen 0#64 ⋆ Eq m1) m3 at hm3
      have hm3_all : (TranscriptStructMem ro pTmp bt1 (some c) 0#64 ⋆
          (Eq m0 ⋆ region pTh 48 ⋆ cell64 pThLen 0#64)) m3 := by
        have h1 := sep_mono_r (fun _ heq => heq ▸ hm1) hm3
        have h2 := sep_mono_r (fun _ heq => heq ▸ hmIn) (by fperm h1 : (_ ⋆ Eq mIn) m3)
        fperm h2
      have hfb3 : TrFrameBytesReadable ro m3 (Eq m0 ⋆ region pTh 48 ⋆ cell64 pThLen 0#64)
          chPtr chBs := by
        intro mr hmr
        rcases sep_iff.mp (by fperm hmr : (Eq m0 ⋆ (region pTh 48 ⋆ cell64 pThLen 0#64)) mr)
          with ⟨_, mr2, hu, hd, rfl, _⟩
        rcases hm0Ch with ⟨R_ch, hch⟩
        have h1 : ((Eq (chBs.At chPtr) ⋆ R_ch) ⋆ Eq mr2) mr :=
          sep_iff.mpr ⟨m0, mr2, hu, hd, hch, rfl⟩
        exact ⟨R_ch ⋆ Eq mr2, by fperm h1⟩
      -- 1. bssl_transcript_update(&tmp, ch_msg, ch_trunc_len)
      refine FC.Head.head_wpRoInd_call rfl (hTrUpd _ _ _ _ ?_)
      dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
      refine ⟨bt1, some c, 0#64, Eq m0 ⋆ region pTh 48 ⋆ cell64 pThLen 0#64, ?_⟩
      simp only [bt1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨chBs, hchL, hmaxHash, hdisj3, hm3_all, hfb3, fun m4 hm4 => ?_⟩
      let bt2 := (bt1.update chBs).2
      have hbt2 : bt2 = { bt1 with hashedMsgs := priorMsgs ++ chBs } := by
        dsimp only [bt2, BufferedTranscript.update, bt1]
        simp only [Bool.false_eq_true, ↓reduceIte]
      have hmd2 : bt2.md? = some h := by rw [hbt2]
      have herr2 : bt2.err = false := by rw [hbt2]
      have hget2 : bt2.getHash = some (h.hash (priorMsgs ++ chBs)) := by
        dsimp only [BufferedTranscript.getHash]; rw [herr2, hmd2, hbt2]; rfl
      rcases sep_iff.mp hm4 with ⟨mTmp4, mFr4, hu4, hd4, hTmp4, hFr4⟩
      obtain ⟨tr4, hbuf4, rfl, htrStruct4⟩ := tr_struct_to_val hmd2 herr2 hTmp4
      have hm4_tr : (Eq (tr4.At pTmp) ⋆ Eq m0 ⋆ region pTh 48 ⋆ cell64 pThLen 0#64) m4 := by
        have h1 : (Eq (tr4.At pTmp) ⋆ (Eq m0 ⋆ region pTh 48 ⋆ cell64 pThLen 0#64)) m4 :=
          sep_iff.mpr ⟨tr4.At pTmp, mFr4, hu4, hd4, rfl, hFr4⟩
        fperm h1
      have hdisj4 : m4.inter ro.mem = ∅ := by
        have hreg4 : (region pTmp 248 ⋆ region pTh 48 ⋆ region pThLen 8 ⋆ Eq m0) m4 := by
          have h1 := bytes_At_to_region (SSL_TRANSCRIPT.toBytes_length tr4)
            (by fperm hm4_tr : (Eq (tr4.toBytes.At pTmp) ⋆ _) m4)
          have h2 := cell64_eq_region_8 (by fperm h1 : (cell64 pThLen 0#64 ⋆ _) m4)
          fperm h2
        rcases sep_iff.mp (by fperm hreg4 : (region pTmp 248 ⋆ (region pTh 48 ⋆
            (region pThLen 8 ⋆ Eq m0))) m4) with ⟨ma, mb, rfl, _, hA, hB⟩
        rcases sep_iff.mp hB with ⟨mb1, mb2, rfl, _, hB1, hB2⟩
        rcases sep_iff.mp hB2 with ⟨mc1, _, rfl, _, hC1, rfl⟩
        refine Tls13Enc.mem_inter_empty_iff.mpr fun k hk => ?_
        rcases mem_union_iff.mp hk with hk1 | hk2
        · exact Tls13Enc.mem_inter_empty_iff.mp (hroTmp ma hA) k hk1
        · rcases mem_union_iff.mp hk2 with hk2a | hk2b
          · exact Tls13Enc.mem_inter_empty_iff.mp (hroTh mb1 hB1) k hk2a
          · rcases mem_union_iff.mp hk2b with hk3a | hk3b
            · exact Tls13Enc.mem_inter_empty_iff.mp (hroThLen mc1 hC1) k hk3a
            · exact Tls13Enc.mem_inter_empty_iff.mp hdisj0 k hk3b
      have hsp48 : region pTh 48 = (region pTh h.digestLen ⋆
          region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) := by
        cases h <;> exact RegionBytes.region_split_eq (by decide) (by decide)
      -- 2. bssl_transcript_get_hash(&tmp, &thash[0], &thlen)
      sym =>
        fsteps_nogrp; ftactic =>
          refine FC.Head.head_wpRoInd_call rfl (hTrGet _ _ _ _ ?_)
          dsimp only [bsslTranscriptGetHashSpec, vals, Arg.val]
          rw [bv64_signExtend_zero, BitVec.add_zero]
          refine ⟨tr4, bt2, some c, Eq m0 ⋆ region pTh 48 ⋆ cell64 pThLen 0#64,
            htrStruct4, by fperm hm4_tr, ?_⟩
          rw [hget2]; dsimp only
          have hm4_get : (Eq (tr4.At pTmp) ⋆ region pTh h.digestLen ⋆ region pThLen 8 ⋆
              (region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ Eq m0)) m4 := by
            have h1 := cell64_eq_region_8 (by fperm hm4_tr : (cell64 pThLen 0#64 ⋆ _) m4)
            rw [hsp48] at h1; fperm h1
          refine ⟨h, region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ Eq m0,
            hmd2, hdisj4, hm4_get, fun m5 hm5 => ?_⟩
          let thBs := h.hash (priorMsgs ++ chBs)
          have hthL : thBs.length = h.digestLen := h.hash_length _
          -- 3. bssl_memzero_u8(&tmp.hash.raw[0], 208)
          have hm5_hdr : (TranscriptHdrMem pTmp tr4.md tr4.active_hash_type tr4.error
              tr4.buffer_len tr4.buffer_cap tr4.buffer ⋆ region (pTmp + 40#64) 208 ⋆
              Eq (thBs.At pTh) ⋆
              region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
              cell64 pThLen (BitVec.ofNat 64 h.digestLen) ⋆ Eq m0) m5 := by
            rw [transcript_At_eq_hdr tr4 pTmp] at hm5
            have h1 := bytes_At_to_region (n := 208)
              (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
              (by fperm hm5 : (Eq ((tr4.toBytes.drop 40).At (pTmp + 40#64)) ⋆ _) m5)
            fperm h1
          sym =>
            fsteps_nogrp; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
              dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
              rw [bv64_signExtend_zero, BitVec.add_zero]
              refine ⟨_, by fperm hm5_hdr, fun m6 hm6 => ?_⟩
              rw [show (208#64 : BitVec 64).toNat = 208 from rfl] at hm6
              have hm6_rTmp : (region pTmp 248 ⋆ Eq (thBs.At pTh) ⋆
                  region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                  cell64 pThLen (BitVec.ofNat 64 h.digestLen) ⋆ Eq m0) m6 := by
                have := tr_struct_to_region_248 (tr := tr4) (by fperm hm6); fperm this
              have hldThL : loadVal (roLoadMem ro.mem m6) i64 pThLen =
                  some (BitVec.ofNat 64 h.digestLen) := by
                have h1 : (cell64 pThLen (BitVec.ofNat 64 h.digestLen) ⋆
                    (region pTmp 248 ⋆ Eq (thBs.At pTh) ⋆
                      region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                      Eq m0)) m6 := by fperm hm6_rTmp
                unfold cell64 at h1
                have h2 := loadVal_toBytes_bits (n := 64) (a := pThLen)
                  (x := (BitVec.ofNat 64 h.digestLen).toInt) (by decide) h1
                rw [BitVec.ofInt_toInt] at h2; exact loadVal_roLoadMem_of_mem h2
              have hm6_sess : (Eq (sess.At sessPtr) ⋆ region outPtr h.digestLen ⋆
                  cell64 outLenPtr 0#64 ⋆
                  (R ⋆ region pTmp 248 ⋆ Eq (thBs.At pTh) ⋆
                    region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                    cell64 pThLen (BitVec.ofNat 64 h.digestLen))) m6 := by
                have := sep_mono (fun _ heq => heq ▸ hm0) (by fperm hm6_rTmp : (Eq m0 ⋆ _) m6)
                fperm this
              have hldCid : loadVal (roLoadMem ro.mem m6) i16 sessPtr = some sess.cipher_id := by
                have h1 := loadVal_bits_mem_off ro sessPtr sess.toBytes 336 0 16 sess.cipher_id _
                  m6 (BSSL_SSL_SESSION.toBytes_length sess) (by decide) (by decide)
                  (BSSL_SSL_SESSION.slice_cipher_id sess) (by fperm hm6_sess)
                simpa using h1
              have hdisj6 : m6.inter ro.mem = ∅ := by
                have hreg6 : (region pTmp 248 ⋆ region pTh 48 ⋆ region pThLen 8 ⋆ Eq m0) m6 := by
                  have h1 := bytes_At_to_region hthL (by fperm hm6_rTmp : (Eq (thBs.At pTh) ⋆ _) m6)
                  have h2 := cell64_eq_region_8
                    (by fperm h1 : (cell64 pThLen (BitVec.ofNat 64 h.digestLen) ⋆ _) m6)
                  rw [hsp48]; fperm h2
                rcases sep_iff.mp (by fperm hreg6 : (region pTmp 248 ⋆ (region pTh 48 ⋆
                    (region pThLen 8 ⋆ Eq m0))) m6) with ⟨ma, mb, rfl, _, hA, hB⟩
                rcases sep_iff.mp hB with ⟨mb1, mb2, rfl, _, hB1, hB2⟩
                rcases sep_iff.mp hB2 with ⟨mc1, _, rfl, _, hC1, rfl⟩
                refine Tls13Enc.mem_inter_empty_iff.mpr fun k hk => ?_
                rcases mem_union_iff.mp hk with hk1 | hk2
                · exact Tls13Enc.mem_inter_empty_iff.mp (hroTmp ma hA) k hk1
                · rcases mem_union_iff.mp hk2 with hk2a | hk2b
                  · exact Tls13Enc.mem_inter_empty_iff.mp (hroTh mb1 hB1) k hk2a
                  · rcases mem_union_iff.mp hk2b with hk3a | hk3b
                    · exact Tls13Enc.mem_inter_empty_iff.mp (hroThLen mc1 hC1) k hk3a
                    · exact Tls13Enc.mem_inter_empty_iff.mp hdisj0 k hk3b
              -- 4. bssl_tls13_compute_psk_binder_from_hash
              sym =>
                fsteps_nogrp; ftactic =>
                  refine FC.Head.head_wpRoInd_load rfl hldThL ?_
                  sym => fsteps_nogrp; ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hFromHash _ _ _ _ ?_)
                    dsimp only [bsslTls13ComputePskBinderFromHashSpec, withZeroOutLen,
                      vals, Arg.val]
                    rw [bv64_signExtend_zero, BitVec.add_zero, BitVec.add_zero, ite_eq_right holNz]
                    have hm6_olReg : (region outLenPtr 8 ⋆
                        (Eq (sess.At sessPtr) ⋆ region outPtr h.digestLen ⋆ R ⋆
                          region pTmp 248 ⋆ Eq (thBs.At pTh) ⋆
                          region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                          cell64 pThLen (BitVec.ofNat 64 h.digestLen))) m6 := by
                      have := cell64_eq_region_8
                        (by fperm hm6_sess : (cell64 outLenPtr 0#64 ⋆ _) m6)
                      fperm this
                    obtain ⟨mFr6, hm6_olEq, hFr6⟩ := sep_eq_rem_intro hm6_olReg
                    refine ⟨Eq mFr6, hm6_olEq, fun m7 hm7_eq => ?_⟩
                    have hm7 := sep_eq_rem_elim hm7_eq hFr6
                    rw [hcid]; dsimp only
                    have hsecNz : sessPtr + 16#64 ≠ 0#64 := by
                      have hs := bytes_slice_focus (p := sessPtr) (bs := sess.toBytes) (len := 336)
                        (off := 16) (n := 48) (BSSL_SSL_SESSION.toBytes_length sess) (by decide)
                        (by decide) (by fperm hm6_sess : (Eq (sess.toBytes.At sessPtr) ⋆ _) m6)
                      have hr48 := bytes_At_to_region (n := 48)
                        (List.length_take_of_le (by rw [List.length_drop,
                          BSSL_SSL_SESSION.toBytes_length]; decide)) hs
                      exact region_ne_null_of_nullRo (n := 48) hNullRo (by decide) hdisj6
                        (sep_mono_r (fun _ _ => trivial) hr48)
                    have hdlNz : BitVec.ofNat 64 h.digestLen ≠ 0#64 := by cases h <;> decide
                    have hdlTo : (BitVec.ofNat 64 h.digestLen).toNat = h.digestLen := by
                      cases h <;> decide
                    have hdlLtMax : h.digestLen < maxHashMsgBytes h := by cases h <;> decide
                    have hdlLe48 : h.digestLen ≤ 48 := by cases h <;> decide
                    rw [ite_eq_right (by intro ho; rcases ho with h1 | h1 | h1 | h1 | h1
                                         · exact hsecNz h1
                                         · exact hdlNz h1
                                         · exact hpThNz h1
                                         · exact houtNz h1
                                         · exact holNz h1)]
                    have hdisj7 : m7.inter ro.mem = ∅ := by
                      have hroOl := region_inter_ro_of_mem_disj hdisj6 hm6_olEq
                      rcases sep_iff.mp hm6_olEq with ⟨_, _, hu6, _, _, rfl⟩
                      have hroFr6 : mFr6.inter ro.mem = ∅ :=
                        Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
                          Tls13Enc.mem_inter_empty_iff.mp hdisj6 k
                            (hu6 ▸ mem_union_iff.mpr (Or.inr hk))
                      exact inter_ro_empty_of_sep hroFr6
                        (by have := cell64_eq_region_8 hm7_eq; fperm this) hroOl
                    let psk := (c0ArrToByteList sess.secret).take h.digestLen
                    have hpskL : psk.length = h.digestLen :=
                      List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hdlLe48)
                    have hbrPsk7 : BytesReadable ro m7 (sessPtr + 16#64) psk := by
                      have hf := bytes_slice_focus (p := sessPtr) (bs := sess.toBytes) (len := 336)
                        (off := 16) (n := h.digestLen) (BSSL_SSL_SESSION.toBytes_length sess)
                        (by omega) (by decide)
                        (by fperm hm7 : (Eq (sess.toBytes.At sessPtr) ⋆ _) m7)
                      have htake : (sess.toBytes.drop 16).take h.digestLen = psk := by
                        have hsl := BSSL_SSL_SESSION.slice_secret sess
                        have h1 := congrArg (List.take h.digestLen) hsl
                        rw [List.take_take, Nat.min_eq_left hdlLe48] at h1
                        exact h1
                      rw [htake] at hf
                      exact Or.inl ⟨_, hf⟩
                    have hbrTh7 : BytesReadable ro m7 pTh thBs :=
                      Or.inl ⟨_, by fperm hm7⟩
                    refine ⟨psk, thBs, Eq (sess.At sessPtr) ⋆ R ⋆ region pTmp 248 ⋆
                        Eq (thBs.At pTh) ⋆
                        region (pTh + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                        cell64 pThLen (BitVec.ofNat 64 h.digestLen),
                      hdisj7, by rw [hpskL, hdlTo], by rw [hpskL]; exact hdlLtMax, hthL,
                      by fperm hm7, hbrPsk7, hbrTh7, fun m8 hm8 => ?_⟩
                    -- 5. bssl_memzero_u8(&thash[0], 48) + pop 3 stack frames
                    have hm8_rTh : (region pTh 48 ⋆ region pThLen 8 ⋆ region pTmp 248 ⋆
                        (Eq (sess.At sessPtr) ⋆
                          Eq ((computePskBinder (pmKdf h) priorMsgs psk chBs).At outPtr) ⋆
                          cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R)) m8 := by
                      have h1 := bytes_At_to_region hthL (by fperm hm8 : (Eq (thBs.At pTh) ⋆ _) m8)
                      have h2 := cell64_eq_region_8
                        (by fperm h1 : (cell64 pThLen (BitVec.ofNat 64 h.digestLen) ⋆ _) m8)
                      rw [hsp48]; fperm h2
                    sym =>
                      fsteps_nogrp; ftactic =>
                        refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                        rw [bv64_signExtend_zero, BitVec.add_zero]
                        refine ⟨_, by fperm hm8_rTh, fun m9 hm9 => ?_⟩
                        have hr9 := bytes_At_to_region (n := 48) List.length_replicate hm9
                        obtain ⟨mfL, hmfL, hRL⟩ := pop_stack_1
                          (by fperm hr9 : (region pThLen 8 ⋆ (region pTh 48 ⋆
                            (region pTmp 248 ⋆ _))) m9)
                        obtain ⟨mfTh, hmfTh, hRTh⟩ := pop_stack_1 hRL
                        obtain ⟨mfTmp, hmfTmp, hRTmp⟩ := pop_stack_1 hRTh
                        sym => fsteps; tactic =>
                          exact ⟨mfL, hmfL, by
                            dsimp only [wpRoInd, vals, Arg.val]
                            exact hdTh (1#32, ()) mfL ⟨mfTh, hmfTh, by
                              dsimp only [wpRoInd, vals, Arg.val]
                              exact hdTmp (1#32, ()) mfTh ⟨mfTmp, hmfTmp,
                                hQ mfTmp (by fperm hRTmp)⟩⟩⟩

private theorem cpb_copy_prior_hash_src {priorTrPtr : BitVec 64} {trP : SSL_TRANSCRIPT}
    {R_trP : Mem 64 → Prop} {m0_st mH mr : Mem 64}
    (hmTrP : (Eq (trP.At priorTrPtr) ⋆ R_trP) m0_st)
    (hmr : (Eq mH ⋆ Eq m0_st) mr) :
    ∃ R', (Eq ((trP.toBytes.drop 40).At (priorTrPtr + 40#64)) ⋆ R') mr := by
  rcases sep_iff.mp hmr with ⟨_, _, hu, hd, rfl, rfl⟩
  have hsp := bytes_slice_focus (p := priorTrPtr) (bs := trP.toBytes) (len := 248)
    (off := 40) (n := 208) (SSL_TRANSCRIPT.toBytes_length trP) (by decide) (by decide) hmTrP
  rw [List.take_of_length_le (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])] at hsp
  have hcomb : (Eq mH ⋆ (Eq ((trP.toBytes.drop 40).At (priorTrPtr + 40#64)) ⋆ _)) mr :=
    sep_iff.mpr ⟨mH, m0_st, hu, hd, rfl, hsp⟩
  exact ⟨_, by fperm hcomb⟩

private theorem cpb_copy_prior_hash_post {ro : RoState} {pTmp priorTrPtr mdPtr : BitVec 64}
    {c : Tls13Cipher} {trP : SSL_TRANSCRIPT} {btP : BufferedTranscript} {m0_st mC3 : Mem 64}
    (haddr : ro.addr (evpMdSym c.hash) = some mdPtr) (hmdNz : mdPtr ≠ 0#64)
    (hmax : btP.hashedMsgs.length < maxHashMsgBytes c.hash)
    (hHashCtx : HashCtxMem c.hash btP.hashedMsgs (priorTrPtr + 40#64)
      ((trP.toBytes.drop 40).At (priorTrPtr + 40#64)))
    (hdisj0 : m0_st.inter ro.mem = ∅)
    (hroTmp : ∀ ma, region pTmp 248 ma → ma.inter ro.mem = ∅)
    (hmC3 : (Eq ((trP.toBytes.drop 40).At (pTmp + 40#64)) ⋆
      (TranscriptHdrMem pTmp mdPtr (BitVec.ofNat 32 (cipherToId c).toNat)
        0#32 0#64 0#64 0#64 ⋆ Eq m0_st)) mC3) :
    let btGoal : BufferedTranscript :=
      { md? := some c.hash, err := false, hashedMsgs := btP.hashedMsgs,
        buffer := [], bufferCap := 0 }
    mC3.inter ro.mem = ∅ ∧ (TranscriptStructMem ro pTmp btGoal (some c) 0#64 ⋆ Eq m0_st) mC3 := by
  intro btGoal
  have hReloc : HashCtxMem c.hash btP.hashedMsgs (pTmp + 40#64)
      ((trP.toBytes.drop 40).At (pTmp + 40#64)) :=
    hashCtxMem_relocate c.hash btP.hashedMsgs (priorTrPtr + 40#64) (pTmp + 40#64)
      (trP.toBytes.drop 40) (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length]) hHashCtx
  have htrC3 : (TranscriptStructMem ro pTmp btGoal (some c) 0#64 ⋆ Eq m0_st) mC3 := by
    have h1 : ((TranscriptHdrMem pTmp mdPtr (BitVec.ofNat 32 (cipherToId c).toNat)
        0#32 0#64 0#64 0#64 ⋆ Eq ((trP.toBytes.drop 40).At (pTmp + 40#64))) ⋆ Eq m0_st) mC3 := by
      fperm hmC3
    refine sep_mono (fun mx hmx => ?_) h1
    dsimp only [TranscriptStructMem, btGoal]
    refine ⟨by decide, by decide, c, mdPtr, rfl, rfl, haddr, hmdNz, hmax, ?_⟩
    exact sep_mono_r (fun _ heq => heq ▸ hReloc) hmx
  refine ⟨?_, htrC3⟩
  rcases sep_iff.mp htrC3 with ⟨mA, _, hu, hd, hA, rfl⟩
  obtain ⟨trA, _, rfl, _⟩ := tr_struct_to_val (bt := btGoal) (c := c) rfl rfl hA
  have hregC3 : (region pTmp 248 ⋆ Eq m0_st) mC3 :=
    sep_iff.mpr ⟨trA.At pTmp, m0_st, hu, hd,
      ⟨trA.toBytes, SSL_TRANSCRIPT.toBytes_length trA, rfl⟩, rfl⟩
  exact inter_ro_empty_of_sep hdisj0 (by fperm hregC3) hroTmp

-- preflight: allow-maxhb: multi-stackalloc transcript hash and PSK binder derivation WP proof
set_option maxHeartbeats 800000 in
/-- WP soundness proof for `bssl_tls13_compute_psk_binder`. -/
public theorem bssl_tls13_compute_psk_binder_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hMdRo : EvpMdRo ro)
    (hValid : Γ.Has "pm_valid_cipher" pmValidCipherSpec)
    (hTrInit : Γ.Has "bssl_transcript_init" bsslTranscriptInitSpec)
    (hTrInitHash : Γ.Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hTrGet : Γ.Has "bssl_transcript_get_hash" (bsslTranscriptGetHashSpec ro))
    (hFromHash : Γ.Has "bssl_tls13_compute_psk_binder_from_hash"
      (bsslTls13ComputePskBinderFromHashSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13ComputePskBinderSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_compute_psk_binder_body a m Q X := by
  rintro ⟨priorTrPtr, sessPtr, chPtr, chTruncLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13ComputePskBinderSpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_compute_psk_binder_body
  have hult4 : ∀ (b : Bool),
      (chTruncLen.toNat < 4 ↔ b = true) → BitVec.ult chTruncLen 4#64 = b := by
    intro b hb; rw [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl]
    cases b <;> simp_all
  by_cases hol : outLenPtr = 0#64
  · rw [ite_eq_left hol] at hPre; subst hol
    rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))] at hPre
    by_cases h1 : sessPtr = 0#64 <;> (try subst h1) <;>
    by_cases h2 : chPtr = 0#64 <;> (try subst h2) <;>
    by_cases h3 : chTruncLen.toNat < 4 <;>
    by_cases h4 : outPtr = 0#64 <;> (try subst h4) <;>
      (try have := hult4 true ⟨fun _ => rfl, fun _ => h3⟩) <;>
      (try have := hult4 false ⟨fun h => absurd h h3, fun h => by cases h⟩) <;>
      sym => fsteps
  · rw [ite_eq_right hol] at hPre
    rcases hPre with ⟨R_l, hm_l, hK⟩
    obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl hm_l; clear hm_l
    sym =>
      fstep; fstep; fstep; fstep; fstep; ftactic =>
        rename_i m0_st hm0_st; apply hJ; have hPost := hK m0_st hm0_st
        by_cases hbad : sessPtr = 0#64 ∨ chPtr = 0#64 ∨ chTruncLen.toNat < 4 ∨
            outPtr = 0#64 ∨ outLenPtr = 0#64
        · rw [ite_eq_left hbad] at hPost
          rcases hbad with rfl | rfl | hlt4 | rfl | hbad
          · sym => fsteps
          · by_cases h1 : sessPtr = 0#64 <;> (try subst h1) <;> sym => fsteps
          · have := hult4 true (by simp [hlt4])
            by_cases h1 : sessPtr = 0#64 <;> (try subst h1) <;>
            by_cases h2 : chPtr = 0#64 <;> (try subst h2) <;> sym => fsteps
          · by_cases h1 : sessPtr = 0#64 <;> (try subst h1) <;>
            by_cases h2 : chPtr = 0#64 <;> (try subst h2) <;>
            by_cases h3 : chTruncLen.toNat < 4 <;>
              (try have := hult4 true ⟨fun _ => rfl, fun _ => h3⟩) <;>
              (try have := hult4 false ⟨fun h => absurd h h3, fun h => by cases h⟩) <;>
              sym => fsteps
          · exact absurd hbad hol
        · rw [ite_eq_right hbad] at hPost
          rcases not_or.mp hbad with ⟨hsessNz, hr1⟩
          rcases not_or.mp hr1 with ⟨hchNz, hr2⟩
          rcases not_or.mp hr2 with ⟨hge4, hr3⟩
          rcases not_or.mp hr3 with ⟨houtNz, _⟩
          rcases hPost with ⟨sess, R0, hm0_s, hMatch⟩
          have hldCid : loadVal (roLoadMem ro.mem m0_st) i16 sessPtr = some sess.cipher_id := by
            have h := loadVal_bits_mem_off ro sessPtr sess.toBytes 336 0 16 sess.cipher_id R0 m0_st
              (BSSL_SSL_SESSION.toBytes_length sess) (by decide) (by decide)
              (BSSL_SSL_SESSION.slice_cipher_id sess) hm0_s
            simpa using h
          have hldSecL : loadVal (roLoadMem ro.mem m0_st) i8 (sessPtr + 4#64) =
              some sess.secret_len := by
            have h := loadVal_bits_mem_off ro sessPtr sess.toBytes 336 4 8 sess.secret_len R0 m0_st
              (BSSL_SSL_SESSION.toBytes_length sess) (by decide) (by decide)
              (BSSL_SSL_SESSION.slice_secret_len sess) hm0_s
            simpa using h
          sym =>
            fsteps_nogrp
            all_goals (try (tactic =>
              first
              | exact absurd ‹_› hsessNz
              | exact absurd ‹_› hchNz
              | exact absurd ‹_› houtNz
              | exact absurd ‹_› hol
              | (exfalso; omega)))
            ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
              dsimp only [pmValidCipherSpec, vals, Arg.val]
              cases hcid : cipherIdToCipher? sess.cipher_id with
              | none =>
                rw [hcid] at hMatch; dsimp only at hMatch
                rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
              | some c =>
                rw [hcid] at hMatch; dsimp only at hMatch
                have hcases := cipherIdToCipher?_some_cases hcid
                have hval : sess.cipher_id = 0x1301#16 ∨ sess.cipher_id = 0x1302#16 ∨
                    sess.cipher_id = 0x1303#16 := by
                  rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
                rw [ite_eq_left hval]
                sym =>
                  fstep; fstep; ftactic =>
                    refine FC.Head.wpRoInd_join_group
                      (fun (xs : Tup Val [i64]) m_in =>
                        xs.fst = BitVec.ofNat 64 c.hash.digestLen ∧ m_in = m0_st) ?_ ?_
                    · rintro _ ⟨hlenArg, ⟨⟩⟩ m_in ⟨rfl, rfl⟩
                      have hdlTo : (BitVec.ofNat 64 c.hash.digestLen).toNat = c.hash.digestLen := by
                        cases c.hash <;> decide
                      by_cases hsecNe : sess.secret_len.toNat ≠ c.hash.digestLen
                      · rw [ite_eq_left hsecNe] at hMatch
                        have hsecBvNe : BitVec.setWidth 64 sess.secret_len ≠
                            BitVec.ofNat 64 c.hash.digestLen := fun h =>
                          hsecNe (by
                            have h1 := congrArg BitVec.toNat h
                            rwa [bv_zext_toNat (by decide : 8 ≤ 64), hdlTo] at h1)
                        sym => fstep; ftactic =>
                          refine FC.Head.head_wpRoInd_load rfl hldSecL ?_
                          sym => fsteps_nogrp; all_goals tactic =>
                            first | exact hMatch | exact absurd ‹_› hsecBvNe
                      · rw [ite_eq_right hsecNe] at hMatch
                        have hsecEq : BitVec.setWidth 64 sess.secret_len =
                            BitVec.ofNat 64 c.hash.digestLen :=
                          BitVec.eq_of_toNat_eq (by
                            rw [bv_zext_toNat (by decide : 8 ≤ 64), hdlTo]
                            exact Classical.not_not.mp hsecNe)
                        rcases hMatch with ⟨priorMsgs, chBs, R, hdisj0, hchL, hmaxHash, hm0,
                          hm0Ch, hPrior, hQ⟩
                        -- Step past `secret_len != hlen` + stackalloc `SSL_TRANSCRIPT tmp`
                        sym => fstep; ftactic =>
                          refine FC.Head.head_wpRoInd_load rfl hldSecL ?_
                          sym =>
                            fstep; fstep; fstep
                            all_goals (try (tactic => exact absurd hsecEq ‹_›))
                            ftactic =>
                              refine FC.Head.head_wpRoInd_stackalloc_direct (size := 248)
                                (align := 8) ⟨by decide, by decide, by decide⟩
                                fun pTmp bsTmp _ hbsTmp hTmpRo mTmp hmTmp dTmp hdTmp => ?_
                              have hpTmpNz : pTmp ≠ 0#64 :=
                                stackalloc_ne_null_of_nullRo hNullRo (by omega) hTmpRo
                              have hdisjTmp : mTmp.inter ro.mem = ∅ :=
                                inter_ro_empty_of_sep_bytes hdisj0 hmTmp hTmpRo
                              have hroTmp : ∀ mp, region pTmp 248 mp → mp.inter ro.mem = ∅ := by
                                rintro mp ⟨b, hb, rfl⟩
                                exact bytes_inter_ro_same_len hTmpRo (by omega)
                              -- Step zero-init of `SSL_TRANSCRIPT tmp` (31 × 8B stores)
                              sym =>
                                fsteps_nogrp; ftactic =>
                                  rename_i _ _ _ h0 _ _ _ _ _ h1 _ _ _ _ _ h2 _ _ _ _ _ h3 _ _
                                    _ _ _ h4 _ _ _ _ _ h5 _ _ _ _ _ h6 _ _ _ _ _ h7 _ _
                                    _ _ _ h8 _ _ _ _ _ h9 _ _ _ _ _ h10 _ _ _ _ _ h11 _ _
                                    _ _ _ h12 _ _ _ _ _ h13 _ _ _ _ _ h14 _ _ _ _ _ h15 _ _
                                    _ _ _ h16 _ _ _ _ _ h17 _ _ _ _ _ h18 _ _ _ _ _ h19 _ _
                                    _ _ _ h20 _ _ _ _ _ h21 _ _ _ _ _ h22 _ _ _ _ _ h23 _ _
                                    _ _ _ h24 _ _ _ _ _ h25 _ _ _ _ _ h26 _ _ _ _ _ h27 _ _
                                    _ _ _ h28 _ _ _ _ _ h29 _ _
                                    mInit pkInit _ h30 hmInit hdisjInit
                                  have hregTmp : (region pTmp 248 ⋆ Eq m0_st) mInit := by
                                    dsimp only [bytes] at hmInit
                                    have := bytes_At_to_region (by omega : pkInit.length = 248)
                                      (by fperm hmInit : (Eq (pkInit.At pTmp) ⋆ _) mInit)
                                    fperm this
                                  -- 1. bssl_transcript_init(&tmp, nullptr, 0)
                                  refine FC.Head.head_wpRoInd_call rfl (hTrInit _ _ _ _ ?_)
                                  dsimp only [bsslTranscriptInitSpec, vals, Arg.val]
                                  refine ⟨Eq m0_st, hregTmp, fun mTi hmTi => ?_⟩
                                  have hdisjTi : mTi.inter ro.mem = ∅ :=
                                    inter_ro_empty_of_sep hdisj0
                                      (by have := bytes_At_to_region
                                            (SSL_TRANSCRIPT.toBytes_length _) hmTi
                                          fperm this) hroTmp
                                  let btGoal : BufferedTranscript :=
                                    { md? := some c.hash, err := false, hashedMsgs := priorMsgs,
                                      buffer := [], bufferCap := 0 }
                                  -- Join after `if (prior_tr != null && prior_tr->md != null)`
                                  refine FC.Head.wpRoInd_join_group
                                    (fun (_ : Tup Val []) m_in =>
                                      m_in.inter ro.mem = ∅ ∧
                                      (TranscriptStructMem ro pTmp btGoal (some c) 0#64 ⋆
                                        Eq m0_st) m_in) ?_ ?_
                                  · rintro _ ⟨⟩ m_in ⟨hdisjIn, hmIn⟩
                                    exact cpb_after_tmp_init_wp hNullRo hTrUpd hTrGet hFromHash
                                      hMemzero houtNz hol hcid hdisj0 hdisjIn hchL hmaxHash
                                      hm0 hm0Ch hroTmp hmIn hdTmp hQ
                                  · intro Jt hJt
                                    have hRunInitHash : priorMsgs = [] →
                                        wpRoInd ro Γ Ψ
                                          (fun (r : Tup Val [i32]) mo =>
                                            ∃ mf, (Eq mf ⋆ region pTmp 248) mo ∧ Q r mf)
                                          (fun f cs xs => X f cs xs ⋆ region pTmp 248)
                                          (.load i16 (Arg.var sessPtr) fun cidL =>
                                           .call "bssl_transcript_init_hash" (as := [i64, i16])
                                             (bs := [i32]) (Arg.var pTmp, Arg.var cidL, ())
                                             fun ihOk =>
                                           .let_ { sig := [i32, i32],
                                                   code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                                   args := (Arg.var ihOk.fst, Arg.imm 0#32, ()) }
                                             fun ihB =>
                                           .jnz (Arg.var ihB.fst)
                                             (.jump Jt ())
                                             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var pTmp, Arg.imm 40#64, ()) }
                                               fun h0 =>
                                              .let_ { sig := [i32], code := OpCode.sext 32 64,
                                                      args := (Arg.imm 0#32, ()) } fun h1 =>
                                              .let_ { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var h0.fst, Arg.var h1.fst, ()) }
                                                fun h2 =>
                                              .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                                                (Arg.var h2.fst, Arg.imm 208#64, ()) fun _ =>
                                              .jump (ts := [i32]) dTmp
                                                (Arg.imm 0#32, ()))) mTi := by
                                      intro hnil
                                      have hldCidTi : loadVal (roLoadMem ro.mem mTi) i16 sessPtr =
                                          some sess.cipher_id := by
                                        have h1 : (Eq (sess.At sessPtr) ⋆
                                            (R0 ⋆ Eq ((transcriptInitVal 0#64 0#64).At pTmp)))
                                            mTi := by
                                          have := sep_mono_r (fun _ heq => heq ▸ hm0_s) hmTi
                                          fperm this
                                        have h2 := loadVal_bits_mem_off ro sessPtr sess.toBytes
                                          336 0 16 sess.cipher_id _ mTi
                                          (BSSL_SSL_SESSION.toBytes_length sess) (by decide)
                                          (by decide) (BSSL_SSL_SESSION.slice_cipher_id sess) h1
                                        simpa using h2
                                      refine FC.Head.head_wpRoInd_load rfl hldCidTi ?_
                                      refine FC.Head.head_wpRoInd_call rfl (hTrInitHash _ _ _ _ ?_)
                                      dsimp only [bsslTranscriptInitHashSpec, vals, Arg.val]
                                      rw [ite_eq_right hpTmpNz]
                                      have htrInitM : (TranscriptStructMem ro pTmp
                                          (BufferedTranscript.init 0) none 0#64 ⋆ Eq m0_st) mTi :=
                                        sep_mono (fun _ heq => heq ▸ tr_initVal_structMem) hmTi
                                      refine ⟨BufferedTranscript.init 0, none, 0#64, Eq m0_st,
                                        htrInitM, ?_⟩
                                      simp only [BufferedTranscript.init, Bool.false_eq_true,
                                        ↓reduceIte]
                                      have hcf : cipherFromId? (UInt16.ofBitVec sess.cipher_id) =
                                          some c := hcid
                                      rw [hcf]; dsimp only
                                      have hmdV : EvpMdVtableRo ro c.hash := by
                                        cases c.hash; exact hMdRo.1; exact hMdRo.2
                                      rcases hmdV with ⟨mdPtr, _, _, haddr, _, _, _⟩
                                      refine ⟨mdPtr, haddr, ?_⟩
                                      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                                      refine ⟨Eq m0_st, by cases c.hash <;> decide, hdisjTi,
                                        by rw [eq_nil_At_eq_emp]; fperm htrInitM,
                                        fun mIh hmIh => ?_⟩
                                      rw [List.length_nil, List.replicate_zero,
                                        eq_nil_At_eq_emp] at hmIh
                                      have hmIh' : (TranscriptStructMem ro pTmp
                                          ((BufferedTranscript.init 0).initHash
                                            (UInt16.ofBitVec sess.cipher_id)).2 (some c) 0#64 ⋆
                                          Eq m0_st) mIh := by fperm hmIh
                                      have hbtEq : ((BufferedTranscript.init 0).initHash
                                          (UInt16.ofBitVec sess.cipher_id)).2 = btGoal := by
                                        dsimp only [BufferedTranscript.initHash,
                                          BufferedTranscript.init, btGoal]
                                        rw [hcf, hnil]; rfl
                                      rw [hbtEq] at hmIh'
                                      have hdisjIh : mIh.inter ro.mem = ∅ := by
                                        have hregIh : (region pTmp 248 ⋆ Eq m0_st) mIh := by
                                          rcases sep_iff.mp hmIh' with ⟨mA, _, hu, hd, hA, rfl⟩
                                          obtain ⟨trA, _, rfl, _⟩ := tr_struct_to_val
                                            (bt := btGoal) (c := c) rfl rfl hA
                                          exact sep_iff.mpr ⟨trA.At pTmp, m0_st, hu, hd,
                                            ⟨trA.toBytes, SSL_TRANSCRIPT.toBytes_length trA, rfl⟩,
                                            rfl⟩
                                        exact inter_ro_empty_of_sep hdisj0 (by fperm hregIh) hroTmp
                                      sym => fsteps; tactic => exact ⟨hdisjIh, hmIh'⟩
                                    rcases hPrior with ⟨hpr0, hnil⟩ |
                                        ⟨hprNz, trP, btP, cidP?, R_trP, hmTrP, hstP, hcaseP⟩
                                    · subst hpr0
                                      sym => fsteps_nogrp; ftactic => exact hRunInitHash hnil
                                    · have hldTrMd : loadVal (roLoadMem ro.mem mTi) i64 priorTrPtr =
                                          some trP.md := by
                                        have h1 : (Eq (trP.At priorTrPtr) ⋆
                                            (R_trP ⋆ Eq ((transcriptInitVal 0#64 0#64).At pTmp)))
                                            mTi := by
                                          have := sep_mono_r (fun _ heq => heq ▸ hmTrP) hmTi
                                          fperm this
                                        have h2 := loadVal_bits_mem_off ro priorTrPtr trP.toBytes
                                          248 0 64 trP.md _ mTi
                                          (SSL_TRANSCRIPT.toBytes_length trP) (by decide)
                                          (by decide) (SSL_TRANSCRIPT.slice_md trP) h1
                                        simpa using h2
                                      rcases hcaseP with ⟨hmdNone, hnil⟩ |
                                          ⟨hmdSome, herrF, hcidEq, hmsgsEq⟩
                                      · have hmd0 : trP.md = 0#64 := tr_extract_md_none hmdNone hstP
                                        sym =>
                                          fsteps_nogrp
                                          all_goals (try (tactic => exact absurd ‹_› hprNz))
                                          ftactic =>
                                            refine FC.Head.head_wpRoInd_load rfl hldTrMd ?_
                                            rw [hmd0]
                                            sym => fsteps_nogrp; ftactic => exact hRunInitHash hnil
                                      · subst hcidEq; subst hmsgsEq
                                        obtain ⟨mdPtr, htrMd, hmdNz, htrErr, htrAct, haddr, _,
                                          hHashCtx⟩ := tr_extract_live_cpb herrF hmdSome hstP
                                        have hmTi_trP : (Eq (trP.At priorTrPtr) ⋆
                                            (R_trP ⋆ Eq ((transcriptInitVal 0#64 0#64).At pTmp)))
                                            mTi := by
                                          have := sep_mono_r (fun _ heq => heq ▸ hmTrP) hmTi
                                          fperm this
                                        have hldTrErr : loadVal (roLoadMem ro.mem mTi) i32
                                            (priorTrPtr + 12#64) = some 0#32 := by
                                          have h2 := loadVal_bits_mem_off ro priorTrPtr trP.toBytes
                                            248 12 32 trP.error _ mTi
                                            (SSL_TRANSCRIPT.toBytes_length trP) (by decide)
                                            (by decide) (SSL_TRANSCRIPT.slice_error trP) hmTi_trP
                                          simpa [htrErr] using h2
                                        have hldMdSz := load_md_size_ro_cpb hMdRo haddr hdisjTi
                                        have hszEq : BitVec.setWidth 64
                                            (BitVec.ofNat 32 c.hash.digestLen) =
                                            BitVec.ofNat 64 c.hash.digestLen := by
                                          cases c.hash <;> decide
                                        -- Unfold `transcriptInitVal` into header cells + region 208
                                        have hmTi_cells : (cell64 pTmp 0#64 ⋆
                                            cell (t := i32) (pTmp + 8#64) 0#32 ⋆
                                            cell (t := i32) (pTmp + 12#64) 0#32 ⋆
                                            cell64 (pTmp + 16#64) 0#64 ⋆
                                            cell64 (pTmp + 24#64) 0#64 ⋆
                                            cell64 (pTmp + 32#64) 0#64 ⋆
                                            region (pTmp + 40#64) 208 ⋆ Eq m0_st) mTi := by
                                          rw [transcript_At_eq_hdr] at hmTi
                                          dsimp only [transcriptInitVal, TranscriptHdrMem] at hmTi
                                          have := bytes_At_to_region (n := 208)
                                            (by simp [List.length_drop,
                                              SSL_TRANSCRIPT.toBytes_length])
                                            (by fperm hmTi :
                                              (Eq (((transcriptInitVal 0#64 0#64).toBytes.drop
                                                40).At (pTmp + 40#64)) ⋆ _) mTi)
                                          fperm this
                                        clear hmTi hmTi_trP hmInit hregTmp hmTmp hdisjInit hdisjTmp
                                          hm0_s hm0_st hmCell
                                        sym =>
                                          fsteps_nogrp
                                          all_goals (try (tactic => exact absurd ‹_› hprNz))
                                          ftactic =>
                                            refine FC.Head.head_wpRoInd_load rfl hldTrMd ?_
                                            rw [htrMd]
                                            sym =>
                                              fsteps_nogrp
                                              all_goals (try (tactic => exact absurd ‹_› hmdNz))
                                              ftactic =>
                                                refine FC.Head.head_wpRoInd_load rfl hldTrErr ?_
                                                sym => fsteps_nogrp; ftactic =>
                                                  refine FC.Head.head_wpRoInd_load rfl hldTrMd ?_
                                                  rw [htrMd]
                                                  refine FC.Head.head_wpRoInd_load rfl hldMdSz ?_
                                                  sym =>
                                                    fsteps_nogrp
                                                    all_goals (try (tactic =>
                                                      exact absurd hszEq ‹_›))
                                                    ftactic =>
                                                      refine FC.Head.head_wpRoInd_load rfl
                                                        hldTrMd ?_
                                                      rw [htrMd]
                                                      sym => fsteps_nogrp; ftactic =>
                                                        rename_i mC1 hmC1 hdisjC1
                                                        have hldAct1 :
                                                            loadVal (roLoadMem ro.mem mC1)
                                                            i32 (priorTrPtr + 8#64) =
                                                            some (BitVec.ofNat 32
                                                              (cipherToId c).toNat) := by
                                                          let FrC1 : Mem 64 → Prop :=
                                                            cell64 pTmp mdPtr ⋆
                                                            cell (t := i32) (pTmp + 8#64) 0#32 ⋆
                                                            cell (t := i32) (pTmp + 12#64) 0#32 ⋆
                                                            cell64 (pTmp + 16#64) 0#64 ⋆
                                                            cell64 (pTmp + 24#64) 0#64 ⋆
                                                            cell64 (pTmp + 32#64) 0#64 ⋆
                                                            region (pTmp + 40#64) 208
                                                          have h1 : (Eq (trP.At priorTrPtr) ⋆
                                                              (R_trP ⋆ FrC1)) mC1 := by
                                                            have := sep_mono (fun _ heq =>
                                                              heq ▸ hmTrP)
                                                              (by dsimp only [FrC1]; fperm hmC1 :
                                                                (Eq m0_st ⋆ FrC1) mC1)
                                                            fperm this
                                                          have h2 := loadVal_bits_mem_off ro
                                                            priorTrPtr trP.toBytes 248 8 32
                                                            trP.active_hash_type _ mC1
                                                            (SSL_TRANSCRIPT.toBytes_length trP)
                                                            (by decide) (by decide)
                                                            (SSL_TRANSCRIPT.slice_active_hash_type
                                                              trP) h1
                                                          simpa [htrAct] using h2
                                                        refine FC.Head.head_wpRoInd_load rfl
                                                          hldAct1 ?_
                                                        sym => fsteps_nogrp; ftactic =>
                                                          rename_i mC2 hmC2 hdisjC2
                                                          refine FC.Head.head_wpRoInd_call rfl
                                                            (hMemcpy _ _ _ _ ?_)
                                                          dsimp only [bsslMemcpyU8Spec, vals,
                                                            Arg.val]
                                                          right; right
                                                          simp only [add_sext0,
                                                            show (208 : BitVec 64).toNat = 208
                                                              from rfl]
                                                          let R_cp : Mem 64 → Prop :=
                                                            TranscriptHdrMem pTmp mdPtr
                                                              (BitVec.ofNat 32 (cipherToId c).toNat)
                                                              0#32 0#64 0#64 0#64 ⋆ Eq m0_st
                                                          refine ⟨trP.toBytes.drop 40, R_cp,
                                                            by simp [List.length_drop,
                                                              SSL_TRANSCRIPT.toBytes_length],
                                                            by dsimp only [R_cp, TranscriptHdrMem]
                                                               fperm hmC2,
                                                            Or.inl fun mr hmr => by
                                                              dsimp only [R_cp] at hmr
                                                              rcases sep_iff.mp hmr with
                                                                ⟨mH, _, hu, hd, _, rfl⟩
                                                              exact cpb_copy_prior_hash_src
                                                                (mH := mH) hmTrP
                                                                (sep_iff.mpr
                                                                  ⟨mH, m0_st, hu, hd, rfl, rfl⟩),
                                                            fun mC3 hmC3 => ?_⟩
                                                          dsimp only [R_cp] at hmC3
                                                          obtain ⟨hdisjC3, htrC3⟩ :=
                                                            cpb_copy_prior_hash_post haddr hmdNz
                                                              (by omega) hHashCtx hdisj0 hroTmp hmC3
                                                          sym => fsteps; tactic =>
                                                            exact ⟨hdisjC3, htrC3⟩
                    · -- Entry of `hlen` ternary join
                      intro Jhl hJhl
                      refine FC.Head.head_wpRoInd_load rfl hldCid ?_
                      rcases hcases with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                        (rw [h1]; sym => fsteps; tactic => exact ⟨rfl, rfl⟩)

#assert_std3 bssl_tls13_compute_psk_binder_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
