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
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_transcript_init_hash`
(`Proofs.Ssl.SslTranscript.bssl_transcript_init_hash`)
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript
open scoped LeanQbe.T.FC

private theorem cipherId_zext32_eq {cid : BitVec 16} {c : Tls13Cipher}
    (hc : Spec.cipherFromId? (UInt16.ofBitVec cid) = some c) :
    BitVec.setWidth 32 cid = BitVec.ofNat 32 (cipherToId c).toNat := by
  rcases cipherFromId?_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem cipherToId_inj {c1 c2 : Tls13Cipher}
    (h : BitVec.ofNat 32 (cipherToId c1).toNat = BitVec.ofNat 32 (cipherToId c2).toNat) :
    c1 = c2 := by
  cases c1 <;> cases c2 <;> first | rfl | (exfalso; revert h; decide)

private theorem pack_init_hash_post {ro : RoState} {trPtr mdPtr bufPtr : BitVec 64}
    {cipherId : BitVec 16} {bt : BufferedTranscript} {c : Tls13Cipher}
    {R1 : Mem 64 → Prop} {m' : Mem 64}
    (herrF : bt.err = false) (hmdEq : bt.md? = none)
    (hcid : Spec.cipherFromId? (UInt16.ofBitVec cipherId) = some c)
    (hcapLt1 : bt.bufferCap < 2 ^ 64) (hmdAddr : ro.addr (evpMdSym c.hash) = some mdPtr)
    (hmdPtrNe : mdPtr ≠ 0#64) (hbufMax : bt.buffer.length < maxHashMsgBytes c.hash)
    (hm' : (cell64 trPtr mdPtr ⋆ cell (t := i32) (trPtr + 8#64) (BitVec.setWidth 32 cipherId) ⋆
      cell (t := i32) (trPtr + 12#64) 0#32 ⋆ cell64 (trPtr + 16#64) 0#64 ⋆
      cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆ cell64 (trPtr + 32#64) bufPtr ⋆
      HashCtxMem c.hash bt.buffer (trPtr + 40#64) ⋆
      Eq ((List.replicate bt.buffer.length 0).At bufPtr) ⋆ R1) m') :
    (TranscriptStructMem ro trPtr (bt.initHash (UInt16.ofBitVec cipherId)).2 (some c) bufPtr ⋆
      Eq ((List.replicate bt.buffer.length 0).At bufPtr) ⋆ R1) m' := by
  have hBt' : (bt.initHash (UInt16.ofBitVec cipherId)).2 =
      { bt with md? := some c.hash, hashedMsgs := bt.buffer, buffer := [] } := by
    simp [BufferedTranscript.initHash, herrF, hmdEq, hcid]
  rw [hBt']
  have h1 : ((TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32 0#64
      (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆ HashCtxMem c.hash bt.buffer (trPtr + 40#64)) ⋆
      (Eq ((List.replicate bt.buffer.length 0).At bufPtr) ⋆ R1)) m' := by
    dsimp only [TranscriptHdrMem]; rw [← cipherId_zext32_eq hcid]; fperm hm'
  rcases sep_iff.mp h1 with ⟨m5tr, m5r, hu5, hd5, hm5tr, hm5r⟩
  have hst5 : TranscriptStructMem ro trPtr
      { bt with md? := some c.hash, hashedMsgs := bt.buffer, buffer := [] }
      (some c) bufPtr m5tr := by
    simp only [TranscriptStructMem, herrF, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hcapLt1, Nat.zero_le _, c, mdPtr, rfl, rfl, hmdAddr, hmdPtrNe, hbufMax, hm5tr⟩
  have h2 : (TranscriptStructMem ro trPtr
      { bt with md? := some c.hash, hashedMsgs := bt.buffer, buffer := [] }
      (some c) bufPtr ⋆ (Eq ((List.replicate bt.buffer.length 0).At bufPtr) ⋆ R1)) m' :=
    sep_iff.mpr ⟨m5tr, m5r, hu5, hd5, hst5, hm5r⟩
  fperm h2

private theorem init_hash_reinit_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hMd : EvpMdDispatch ro Ψ)
    {trPtr mdPtr bufPtr mdPtr0 : BitVec 64} {cipherId : BitVec 16} {actType0 : BitVec 32}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {c c0 : Tls13Cipher} {h0 : Tls13Hash}
    {H0 R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (htr0 : trPtr ≠ 0#64) (hcid : Spec.cipherFromId? (UInt16.ofBitVec cipherId) = some c)
    (hmdAddr : ro.addr (evpMdSym c.hash) = some mdPtr)
    (hcid0 : cid? = some c0) (hch0 : c0.hash = h0) (hAddr0 : ro.addr (evpMdSym h0) = some mdPtr0)
    (hmdNe0 : mdPtr0 ≠ 0#64) (hact0 : actType0 = BitVec.ofNat 32 (cipherToId c0).toNat)
    (hmFull0 : (cell64 trPtr mdPtr0 ⋆ cell (t := i32) (trPtr + 8#64) actType0 ⋆
      cell (t := i32) (trPtr + 12#64) 0#32 ⋆
      cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
      cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
      cell64 (trPtr + 32#64) bufPtr ⋆ H0 ⋆ R) m)
    (hQ : Q (if cid? = some c then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_hash_body (trPtr, cipherId, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_init_hash_body]
  have hCidZext := cipherId_zext32_eq hcid
  obtain ⟨_, _, hmdPtrNe, _⟩ := evpMdDispatch_lookup hMd c.hash hmdAddr
  rcases cipherFromId?_cases hcid with ⟨hcidEq, hcEq⟩ | ⟨hcidEq, hcEq⟩ | ⟨hcidEq, hcEq⟩ <;> (
    sym => fsteps_nogrp; tactic =>
      rename_i J hJ _
      first
      | (refine wpRoInd_call_m hSha256 ⟨mdPtr, by rwa [hcEq] at hmdAddr, ?_⟩)
      | (refine wpRoInd_call_m hSha384 ⟨mdPtr, by rwa [hcEq] at hmdAddr, ?_⟩)
      apply hJ; dsimp only [vals, Arg.val]
      by_cases hcc : c0 = c
      · subst hcc
        have hmdEqP : mdPtr0 = mdPtr := by
          rw [← hch0] at hAddr0; exact Option.some.inj (hAddr0.symm.trans hmdAddr)
        simp only [hcid0, ↓reduceIte] at hQ
        rw [hmdEqP, hact0, ← hCidZext] at hmFull0
        have hmdNe' : mdPtr ≠ 0#64 := hmdPtrNe
        sym => fsteps_nogrp
      · have hneOpt : cid? ≠ some c := by rw [hcid0]; intro h; exact hcc (Option.some.inj h)
        rw [ite_eq_right hneOpt] at hQ
        have hactNe : actType0 ≠ BitVec.setWidth 32 cipherId := by
          rw [hact0, hCidZext]; intro h; exact hcc (cipherToId_inj h)
        by_cases hmeq : mdPtr0 = mdPtr
        · rw [hmeq] at hmFull0; have hmdNe' : mdPtr ≠ 0#64 := hmdPtrNe; sym => fsteps_nogrp
        · sym => fsteps_nogrp)

private theorem init_hash_fresh_one_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMd : EvpMdDispatch ro Ψ)
    {trPtr mdPtr bufPtr : BitVec 64} {cipherId : BitVec 16} {bt : BufferedTranscript}
    {c : Tls13Cipher} {R1 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (htr0 : trPtr ≠ 0#64) (herrF : bt.err = false) (hmdEq : bt.md? = none)
    (hcid : Spec.cipherFromId? (UInt16.ofBitVec cipherId) = some c)
    (hcidSpec : cipherId = 0x1301#16 ∨ cipherId = 0x1302#16 ∨ cipherId = 0x1303#16)
    (hmdAddr : ro.addr (evpMdSym c.hash) = some mdPtr)
    (hbufMax : bt.buffer.length < maxHashMsgBytes c.hash) (hdisj : m.inter ro.mem = ∅)
    (hmBuf : (TranscriptStructMem ro trPtr bt none bufPtr ⋆ Eq (bt.buffer.At bufPtr) ⋆ R1) m)
    (hQ : ∀ m',
      (TranscriptStructMem ro trPtr (bt.initHash (UInt16.ofBitVec cipherId)).2 (some c) bufPtr ⋆
        Eq ((List.replicate bt.buffer.length 0).At bufPtr) ⋆ R1) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_hash_body (trPtr, cipherId, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_init_hash_body]
  obtain ⟨mdV, R_ro, hmdPtrNe, _, hroV, hInitInd, hUpdInd, _⟩ :=
    evpMdDispatch_lookup hMd c.hash hmdAddr
  have hmBufA : (TranscriptStructMem ro trPtr bt none bufPtr ⋆
      (Eq (bt.buffer.At bufPtr) ⋆ R1)) m := by fperm hmBuf
  rcases sep_iff.mp hmBufA with ⟨mtr1, mr1, hu1, hd1, hst1, hmr1⟩
  simp only [TranscriptStructMem, hmdEq, herrF, Bool.false_eq_true, ↓reduceIte] at hst1
  rcases hst1 with ⟨hcapLt1, hblLe1, _, hmT1⟩
  have hm1Base : (TranscriptHdrMem trPtr 0#64 0#32 0#32
      (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
      region (trPtr + 40#64) 208 ⋆ Eq (bt.buffer.At bufPtr) ⋆ R1) m := by
    have h1 : ((TranscriptHdrMem trPtr 0#64 0#32 0#32
        (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
        region (trPtr + 40#64) 208) ⋆ (Eq (bt.buffer.At bufPtr) ⋆ R1)) m :=
      sep_iff.mpr ⟨mtr1, mr1, hu1, hd1, hmT1, hmr1⟩
    fperm h1
  have hHashRo : ∀ m1, region (trPtr + 40#64) 208 m1 → m1.inter ro.mem = ∅ :=
    region_inter_ro_of_sep hdisj (by fperm hm1Base)
  clear hmBuf hmBufA
  dsimp only [TranscriptHdrMem] at hm1Base
  -- Step cipher check + `bssl_evp_sha{256,384}` call
  sym => fsteps_nogrp; all_goals tactic =>
    first
    | (exfalso
       rcases hcidSpec with rfl | rfl | rfl
       · exact ‹¬BitVec.setWidth 32 (0x1301#16) = 0x1301#32› rfl
       · exact ‹¬BitVec.setWidth 32 (0x1302#16) = 0x1302#32› rfl
       · exact ‹¬BitVec.setWidth 32 (0x1303#16) = 0x1303#32› rfl)
    | (rename_i J hJ _
       first
       | (have hc256 : c.hash = .sha256 := by
            rcases cipherFromId?_cases hcid with ⟨rfl, rfl⟩ | ⟨h384, _⟩ | ⟨rfl, rfl⟩
            · rfl
            · exfalso; exact ‹¬BitVec.setWidth 32 cipherId = 0x1302#32› (by rw [h384]; decide)
            · rfl
          refine wpRoInd_call_m hSha256 ⟨mdPtr, by rwa [hc256] at hmdAddr, ?_⟩)
       | (have hc384 : c.hash = .sha384 := by
            rcases cipherFromId?_cases hcid with ⟨h1, _⟩ | ⟨rfl, rfl⟩ | ⟨h3, _⟩
            · exfalso; have := ‹BitVec.setWidth 32 cipherId = 0x1302#32›; rw [h1] at this
              exact absurd this (by decide)
            · rfl
            · exfalso; have := ‹BitVec.setWidth 32 cipherId = 0x1302#32›; rw [h3] at this
              exact absurd this (by decide)
          refine wpRoInd_call_m hSha384 ⟨mdPtr, by rwa [hc384] at hmdAddr, ?_⟩)
       apply hJ; dsimp only [vals, Arg.val]
       sym => fsteps_nogrp; tactic =>
         rename_i m1 hm1 hdisj1
         let R_i : Mem 64 → Prop := fun mr =>
           (TranscriptHdrMem trPtr mdPtr (BitVec.setWidth 32 cipherId) 0#32
             (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
             Eq (bt.buffer.At bufPtr) ⋆ R1) mr ∧ mr.inter ro.mem = ∅
         have hm1_i : (region (trPtr + 40#64) 208 ⋆ R_i) m1 :=
           sep_carry_ro_disj hdisj1 (by dsimp only [TranscriptHdrMem]; fperm hm1)
         refine wpRoInd_callInd_m (Q' := fun _ m2 =>
           (HashCtxMem c.hash [] (trPtr + 40#64) ⋆ R_i) m2)
           (hInitInd (trPtr + 40#64) R_i m1 _ hm1_i fun _ hm2 => hm2)
           fun () m2 hm2 => ?_
         obtain ⟨hdisj2, hm2'⟩ := sep_restore_ro_disj
           (fun mx hx => hHashRo mx (hashCtxMem_to_region c.hash [] (trPtr + 40#64) mx hx)) hm2
         dsimp only [TranscriptHdrMem] at hm2'
         by_cases hbl0 : bt.buffer.length = 0
         · have hblBv : BitVec.ofNat 64 bt.buffer.length = 0#64 := by rw [hbl0]
           have hbtNil : bt.buffer = [] := List.eq_nil_of_length_eq_zero hbl0
           rw [hblBv] at hm2'
           sym => fsteps_nogrp; tactic =>
             refine pack_init_hash_post herrF hmdEq hcid hcapLt1 hmdAddr hmdPtrNe hbufMax ?_
             rw [hbl0, List.replicate_zero]; rw [hbtNil] at hm2' ⊢; fperm hm2'
         · have hblPos : 0 < bt.buffer.length := Nat.pos_of_ne_zero hbl0
           have hblToNat : (BitVec.ofNat 64 bt.buffer.length).toNat = bt.buffer.length := by
             rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64)]
           sym => fsteps_nogrp; tactic =>
             let R_u : Mem 64 → Prop :=
               TranscriptHdrMem trPtr mdPtr (BitVec.setWidth 32 cipherId) 0#32
                 (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                 Eq (bt.buffer.At bufPtr) ⋆ R1
             have hm2_u : (HashCtxMem c.hash [] (trPtr + 40#64) ⋆ R_u) m2 := by
               dsimp only [R_u, TranscriptHdrMem]; fperm hm2'
             have hRdBuf : TrFrameBytesReadable ro m2 R_u bufPtr bt.buffer :=
               fun mr hmr =>
                 ⟨TranscriptHdrMem trPtr mdPtr (BitVec.setWidth 32 cipherId) 0#32
                   (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆ R1,
                  by dsimp only [R_u] at hmr; fperm hmr⟩
             refine wpRoInd_callInd_m (Q' := fun _ m3 =>
               (HashCtxMem c.hash ([] ++ bt.buffer) (trPtr + 40#64) ⋆ R_u) m3)
               (hUpdInd (trPtr + 40#64) bufPtr (BitVec.ofNat 64 bt.buffer.length) []
                 bt.buffer R_u m2 _ hblToNat.symm (by simpa using hbufMax) hm2_u hRdBuf
                 fun _ hm3 => hm3)
               fun () m3 hm3 => ?_
             dsimp only [R_u, TranscriptHdrMem] at hm3
             rw [List.nil_append] at hm3
             sym => fsteps_nogrp; tactic =>
               have hm3r : (region bufPtr bt.buffer.length ⋆
                   (HashCtxMem c.hash bt.buffer (trPtr + 40#64) ⋆
                     cell64 trPtr mdPtr ⋆
                     cell (t := i32) (trPtr + 8#64) (BitVec.setWidth 32 cipherId) ⋆
                     cell (t := i32) (trPtr + 12#64) 0#32 ⋆
                     cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
                     cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
                     cell64 (trPtr + 32#64) bufPtr ⋆ R1)) m3 :=
                 eq_At_to_region_sep rfl (by fperm hm3)
               refine wpRoInd_call_m hZero ⟨_,
                 (by dsimp only [Arg.val]; rw [hblToNat]; exact hm3r), fun m4 hm4 => ?_⟩
               dsimp only [Arg.val] at hm4; rw [hblToNat] at hm4
               sym => fsteps_nogrp; tactic =>
                 rename_i m5 hm5
                 exact pack_init_hash_post herrF hmdEq hcid hcapLt1 hmdAddr hmdPtrNe
                   hbufMax (by fperm hm5))

/-- Functional WP proof for `bssl_transcript_init_hash(tr, cipher_id)` against
`bsslTranscriptInitHashSpec ro`: handles null/error/invalid-cipher rejection, idempotent
re-initialization (`1#32` iff cipher matches), and fresh initialization via `bssl_evp_sha{256,384}`
+ `.callInd md->init` + buffered `.callInd md->update` replay & buffer zeroization. -/
public theorem bssl_transcript_init_hash_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMd : EvpMdDispatch ro Ψ) :
    ∀ xs m Q X, bsslTranscriptInitHashSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_transcript_init_hash_body xs m Q X := by
  rintro ⟨trPtr, cipherId, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslTranscriptInitHashSpec] at hpre
  by_cases htr0 : trPtr = 0#64
  · subst htr0; rw [ite_eq_left rfl] at hpre
    dsimp only [Func.wpRoInd, bssl_transcript_init_hash_body]; sym => fsteps_nogrp
  · rw [ite_eq_right htr0] at hpre
    rcases hpre with ⟨bt, cid?, bufPtr, R, hmTr0, hrest⟩
    rcases sep_iff.mp hmTr0 with ⟨mtr, mr, hu, hd, hst, hmr⟩
    dsimp only [TranscriptStructMem] at hst
    rcases hst with ⟨hcapLt, hblLe, hmdSt⟩
    by_cases herr : bt.err = true
    · rw [ite_eq_left herr] at hrest
      dsimp only [Func.wpRoInd, bssl_transcript_init_hash_body]
      cases hmdEq : bt.md? with
      | none =>
        rw [hmdEq, herr] at hmdSt
        rcases hmdSt with ⟨_, actType, err, herrNe, hmT⟩
        have hmFull : (TranscriptHdrMem trPtr 0#64 actType err
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            region (trPtr + 40#64) 208 ⋆ R) m := by
          have h1 : ((TranscriptHdrMem trPtr 0#64 actType err
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208) ⋆ R) m := sep_iff.mpr ⟨mtr, mr, hu, hd, hmT, hmr⟩
          fperm h1
        dsimp only [TranscriptHdrMem] at hmFull; sym => fsteps_nogrp
      | some h =>
        rw [hmdEq, herr] at hmdSt
        rcases hmdSt with ⟨c0, mdPtr0, _, _, _, _, err, herrNe, hmT⟩
        have hmFull : (TranscriptHdrMem trPtr mdPtr0 (BitVec.ofNat 32 (cipherToId c0).toNat) err
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            region (trPtr + 40#64) 208 ⋆ R) m := by
          have h1 : ((TranscriptHdrMem trPtr mdPtr0 (BitVec.ofNat 32 (cipherToId c0).toNat) err
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208) ⋆ R) m := sep_iff.mpr ⟨mtr, mr, hu, hd, hmT, hmr⟩
          fperm h1
        dsimp only [TranscriptHdrMem] at hmFull; sym => fsteps_nogrp
    · have herrF : bt.err = false := Bool.eq_false_iff.mpr herr
      rw [ite_eq_right herr] at hrest
      cases hcid : Spec.cipherFromId? (UInt16.ofBitVec cipherId) with
      | none =>
        rw [hcid] at hrest
        dsimp only [Func.wpRoInd, bssl_transcript_init_hash_body]
        have hne : ¬ (cipherId = 0x1301#16 ∨ cipherId = 0x1302#16 ∨ cipherId = 0x1303#16) := by
          intro h; obtain ⟨c, hc⟩ := (cipherFromId?_iff cipherId).mpr h; rw [hc] at hcid
          exact nomatch hcid
        have h1 : cipherId ≠ 0x1301#16 := fun h => hne (Or.inl h)
        have h2 : cipherId ≠ 0x1302#16 := fun h => hne (Or.inr (Or.inl h))
        have h3 : cipherId ≠ 0x1303#16 := fun h => hne (Or.inr (Or.inr h))
        cases hmdEq : bt.md? with
        | none =>
          simp only [hmdEq, herrF, Bool.false_eq_true, ↓reduceIte] at hmdSt
          have hmFull : (TranscriptHdrMem trPtr 0#64 0#32 0#32
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208 ⋆ R) m := by
            have ha : ((TranscriptHdrMem trPtr 0#64 0#32 0#32 (BitVec.ofNat 64 bt.buffer.length)
                (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆ region (trPtr + 40#64) 208) ⋆ R) m :=
              sep_iff.mpr ⟨mtr, mr, hu, hd, hmdSt.2, hmr⟩
            fperm ha
          dsimp only [TranscriptHdrMem] at hmFull
          sym => fsteps_nogrp; all_goals tactic =>
            first
            | exact hrest
            | (exfalso; have := zext16_32_eq (by decide) (by simpa using ‹_›); contradiction)
        | some h0 =>
          simp only [hmdEq, herrF, Bool.false_eq_true, ↓reduceIte] at hmdSt
          rcases hmdSt with ⟨c0, mdPtr0, _, _, _, _, _, hmT⟩
          have hmFull : (TranscriptHdrMem trPtr mdPtr0 (BitVec.ofNat 32 (cipherToId c0).toNat) 0#32
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              HashCtxMem h0 bt.hashedMsgs (trPtr + 40#64) ⋆ R) m := by
            have ha : ((TranscriptHdrMem trPtr mdPtr0 (BitVec.ofNat 32 (cipherToId c0).toNat) 0#32
                (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                HashCtxMem h0 bt.hashedMsgs (trPtr + 40#64)) ⋆ R) m :=
              sep_iff.mpr ⟨mtr, mr, hu, hd, hmT, hmr⟩
            fperm ha
          dsimp only [TranscriptHdrMem] at hmFull
          sym => fsteps_nogrp; all_goals tactic =>
            first
            | exact hrest
            | (exfalso; have := zext16_32_eq (by decide) (by simpa using ‹_›); contradiction)
      | some c =>
        rw [hcid] at hrest
        rcases hrest with ⟨mdPtr, hmdAddr, hrest2⟩
        cases hmdEq : bt.md? with
        | some h0 =>
          rw [hmdEq] at hrest2
          simp only [Option.isSome_some, ↓reduceIte] at hrest2
          simp only [hmdEq, herrF, Bool.false_eq_true, ↓reduceIte] at hmdSt
          rcases hmdSt with ⟨c0, mdPtr0, hcid0, hch0, hAddr0, hmdNe0, _, hmT⟩
          have hmFull0 : (cell64 trPtr mdPtr0 ⋆
              cell (t := i32) (trPtr + 8#64) (BitVec.ofNat 32 (cipherToId c0).toNat) ⋆
              cell (t := i32) (trPtr + 12#64) 0#32 ⋆
              cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
              cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
              cell64 (trPtr + 32#64) bufPtr ⋆
              HashCtxMem h0 bt.hashedMsgs (trPtr + 40#64) ⋆ R) m := by
            have ha : ((TranscriptHdrMem trPtr mdPtr0 (BitVec.ofNat 32 (cipherToId c0).toNat) 0#32
                (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                HashCtxMem h0 bt.hashedMsgs (trPtr + 40#64)) ⋆ R) m :=
              sep_iff.mpr ⟨mtr, mr, hu, hd, hmT, hmr⟩
            dsimp only [TranscriptHdrMem] at ha; fperm ha
          exact init_hash_reinit_wp ro Γ Ψ hSha256 hSha384 hMd htr0 hcid hmdAddr hcid0 hch0
            hAddr0 hmdNe0 rfl hmFull0 hrest2
        | none =>
          rw [hmdEq] at hrest2
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrest2
          rcases hrest2 with ⟨R1, hbufMax, hdisj, hmBuf, hQ⟩
          exact init_hash_fresh_one_wp ro Γ Ψ hSha256 hSha384 hZero hMd htr0 herrF hmdEq hcid
            ((cipherFromId?_iff cipherId).mp ⟨c, hcid⟩) hmdAddr hbufMax hdisj hmBuf hQ

/-- Concrete non-vacuous witness: `bssl_transcript_init_hash_wp` rejects null `tr` with `0#32`. -/
public theorem bssl_transcript_init_hash_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMd : EvpMdDispatch ro Ψ) :
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_hash_body (0#64, 0x1301#16, ()) ∅
      (fun (rc, ()) m' => rc = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) :=
  bssl_transcript_init_hash_wp ro Γ Ψ hSha256 hSha384 hZero hMd (0#64, 0x1301#16, ()) ∅ _ _
    (by dsimp only [bsslTranscriptInitHashSpec]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩)

#assert_std3 bssl_transcript_init_hash_wp
#assert_std3 bssl_transcript_init_hash_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
