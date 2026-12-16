/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_transcript_update`
(`Proofs.Ssl.SslTranscript.bssl_transcript_update`)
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

/-- Functional WP proof for `bssl_transcript_update(tr, data, len)` against
`bsslTranscriptUpdateSpec ro` across sticky-error, streaming `.callInd tr->md->update`,
buffered-overflow, and buffered-append paths. -/
public theorem bssl_transcript_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMd : EvpMdDispatch ro Ψ) :
    ∀ xs m Q X, bsslTranscriptUpdateSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_transcript_update_body xs m Q X := by
  rintro ⟨trPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨bt, cid?, bufPtr, R, hpre⟩
  dsimp only [Func.wpRoInd, bssl_transcript_update_body]
  by_cases herr : bt.err = true
  · rw [ite_eq_left herr] at hpre
    rcases hpre with ⟨hm, hQ⟩
    rcases sep_iff.mp hm with ⟨mtr, mr, hu, hd, hst, hmr⟩
    dsimp only [TranscriptStructMem] at hst
    rcases hst with ⟨_, _, hmd⟩
    cases hmdEq : bt.md? with
    | none =>
      rw [hmdEq, herr] at hmd
      rcases hmd with ⟨_, actType, err, herrNe, hmTr⟩
      have hmFull : (TranscriptHdrMem trPtr 0#64 actType err
          (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
          region (trPtr + 40#64) 208 ⋆ R) m := by
        have h1 : ((TranscriptHdrMem trPtr 0#64 actType err
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            region (trPtr + 40#64) 208) ⋆ R) m := sep_iff.mpr ⟨mtr, mr, hu, hd, hmTr, hmr⟩
        fperm h1
      dsimp only [TranscriptHdrMem] at hmFull
      sym => fsteps_nogrp
    | some h =>
      rw [hmdEq, herr] at hmd
      rcases hmd with ⟨c, mdPtr, _, _, _, _, err, herrNe, hmTr⟩
      have hmFull : (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) err
          (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
          region (trPtr + 40#64) 208 ⋆ R) m := by
        have h1 : ((TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) err
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            region (trPtr + 40#64) 208) ⋆ R) m := sep_iff.mpr ⟨mtr, mr, hu, hd, hmTr, hmr⟩
        fperm h1
      dsimp only [TranscriptHdrMem] at hmFull
      sym => fsteps_nogrp
  · have herrF : bt.err = false := Bool.eq_false_iff.mpr herr
    rw [ite_eq_right herr] at hpre
    cases hmdEq : bt.md? with
    | some h =>
      rw [hmdEq] at hpre
      rcases hpre with ⟨dataBs, hdl, hmax, hdisj, hm, hRd, hQ⟩
      rcases sep_iff.mp hm with ⟨mtr, mr, hu, hd, hst, hmr⟩
      dsimp only [TranscriptStructMem] at hst
      rw [hmdEq, herrF] at hst
      rcases hst with ⟨hcapLt, hblLe, c, mdPtr, rfl, hch, hAddr, hmdNe, _, hmTr⟩
      obtain ⟨mdV, R_ro, _, _, hro, _, hUpd, _⟩ := evpMdDispatch_lookup hMd h hAddr
      have hmFull : (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
          (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
          HashCtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ R) m := by
        have h1 : ((TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            HashCtxMem h bt.hashedMsgs (trPtr + 40#64)) ⋆ R) m :=
          sep_iff.mpr ⟨mtr, mr, hu, hd, hmTr, hmr⟩
        fperm h1
      have hldU := evpMd_load_update hdisj hro
      dsimp only [TranscriptHdrMem] at hmFull
      sym => fsteps_nogrp; tactic =>
        let R_u : Mem 64 → Prop :=
          TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆ R
        have hmU : (HashCtxMem h bt.hashedMsgs (trPtr + 40#64) ⋆ R_u) m := by
          dsimp only [R_u, TranscriptHdrMem]; fperm hmFull
        refine wpRoInd_callInd_m (Q' := fun _ m' =>
          (HashCtxMem h (bt.hashedMsgs ++ dataBs) (trPtr + 40#64) ⋆ R_u) m')
          (hUpd (trPtr + 40#64) dataPtr len bt.hashedMsgs dataBs R_u m _ hdl hmax hmU
            (trFrameBytesReadable_lift hRd) fun _ hm' => hm')
          fun () m1 hm1 => by
            sym => fsteps_nogrp; tactic =>
              have hUpdBt : (bt.update dataBs).2 =
                  { bt with hashedMsgs := bt.hashedMsgs ++ dataBs } := by
                simp [BufferedTranscript.update, herrF, hmdEq]
              rw [hUpdBt]
              dsimp only [R_u] at hm1
              have h1 : ((TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat)
                  0#32 (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
                  HashCtxMem h (bt.hashedMsgs ++ dataBs) (trPtr + 40#64)) ⋆ R) m1 := by fperm hm1
              rcases sep_iff.mp h1 with ⟨m1tr, m1r, hu1, hd1, hm1tr, hm1r⟩
              refine sep_iff.mpr ⟨m1tr, m1r, hu1, hd1, ?_, hm1r⟩
              simp only [TranscriptStructMem, hmdEq, herrF, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hcapLt, hblLe, c, mdPtr, rfl, hch, hAddr, hmdNe,
                by simpa [List.length_append] using hmax, hm1tr⟩
    | none =>
      rw [hmdEq] at hpre
      by_cases hovf : bt.bufferCap - bt.buffer.length < len.toNat
      · rw [ite_eq_left hovf] at hpre
        rcases hpre with ⟨hm, hQ⟩
        rcases sep_iff.mp hm with ⟨mtr, mr, hu, hd, hst, hmr⟩
        simp only [TranscriptStructMem, hmdEq, herrF, Bool.false_eq_true, ↓reduceIte] at hst
        rcases hst with ⟨hcapLt, hblLe, _, hmTr⟩
        have hmFull : (TranscriptHdrMem trPtr 0#64 0#32 0#32
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            region (trPtr + 40#64) 208 ⋆ R) m := by
          have h1 : ((TranscriptHdrMem trPtr 0#64 0#32 0#32
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208) ⋆ R) m := sep_iff.mpr ⟨mtr, mr, hu, hd, hmTr, hmr⟩
          fperm h1
        have hsub : BitVec.ofNat 64 bt.bufferCap - BitVec.ofNat 64 bt.buffer.length =
            BitVec.ofNat 64 (bt.bufferCap - bt.buffer.length) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hcapLt,
              Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64)]; exact hblLe)]
          simp [Nat.mod_eq_of_lt hcapLt,
            Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bt.bufferCap - bt.buffer.length < 2 ^ 64)]
        dsimp only [TranscriptHdrMem] at hmFull
        sym => fsteps_nogrp; tactic =>
          rename_i m1 hm1
          have h1 : ((TranscriptHdrMem trPtr 0#64 0#32 1#32
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208) ⋆ R) m1 := by
            dsimp only [TranscriptHdrMem]; fperm hm1
          rcases sep_iff.mp h1 with ⟨m1tr, m1r, hu1, hd1, hm1tr, hm1r⟩
          refine sep_iff.mpr ⟨m1tr, m1r, hu1, hd1, ?_, hm1r⟩
          simp only [TranscriptStructMem, ↓reduceIte]
          exact ⟨hcapLt, hblLe, trivial, 0#32, 1#32, by decide, hm1tr⟩
      · rw [ite_eq_right hovf] at hpre
        rcases hpre with ⟨dataBs, hdl, hm, hRd, hQ⟩
        dsimp only [TranscriptStateMem, TranscriptBufMem] at hm
        have hmA : (TranscriptStructMem ro trPtr bt none bufPtr ⋆
            (Eq (bt.buffer.At bufPtr) ⋆
              region (bufPtr + BitVec.ofNat 64 bt.buffer.length)
                (bt.bufferCap - bt.buffer.length) ⋆ R)) m := by fperm hm
        rcases sep_iff.mp hmA with ⟨mtr, mr, hu, hd, hst, hmr⟩
        simp only [TranscriptStructMem, hmdEq, herrF, Bool.false_eq_true, ↓reduceIte] at hst
        rcases hst with ⟨hcapLt, hblLe, _, hmTr⟩
        have hmFull : (TranscriptHdrMem trPtr 0#64 0#32 0#32
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            region (trPtr + 40#64) 208 ⋆ Eq (bt.buffer.At bufPtr) ⋆
            region (bufPtr + BitVec.ofNat 64 bt.buffer.length)
              (bt.bufferCap - bt.buffer.length) ⋆ R) m := by
          have h1 : ((TranscriptHdrMem trPtr 0#64 0#32 0#32
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208) ⋆
              (Eq (bt.buffer.At bufPtr) ⋆
                region (bufPtr + BitVec.ofNat 64 bt.buffer.length)
                  (bt.bufferCap - bt.buffer.length) ⋆ R)) m :=
            sep_iff.mpr ⟨mtr, mr, hu, hd, hmTr, hmr⟩
          fperm h1
        have hsub : BitVec.ofNat 64 bt.bufferCap - BitVec.ofNat 64 bt.buffer.length =
            BitVec.ofNat 64 (bt.bufferCap - bt.buffer.length) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hcapLt,
              Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64)]; exact hblLe)]
          simp [Nat.mod_eq_of_lt hcapLt,
            Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bt.bufferCap - bt.buffer.length < 2 ^ 64)]
        have hregSp : region (bufPtr + BitVec.ofNat 64 bt.buffer.length)
            (bt.bufferCap - bt.buffer.length) =
            (region (bufPtr + BitVec.ofNat 64 bt.buffer.length) len.toNat ⋆
              region (bufPtr + BitVec.ofNat 64 bt.buffer.length + BitVec.ofNat 64 len.toNat)
                (bt.bufferCap - bt.buffer.length - len.toNat)) := by
          have hsum : len.toNat + (bt.bufferCap - bt.buffer.length - len.toNat) =
              bt.bufferCap - bt.buffer.length := by omega
          simpa [hsum] using region_split (a := bufPtr + BitVec.ofNat 64 bt.buffer.length)
            (n1 := len.toNat) (n2 := bt.bufferCap - bt.buffer.length - len.toNat) (by omega)
        rw [hregSp] at hmFull
        dsimp only [TranscriptHdrMem] at hmFull
        sym => fsteps_nogrp; tactic =>
          let R_cp : Mem 64 → Prop :=
            (cell64 trPtr 0#64 ⋆ cell (t := i32) (trPtr + 8#64) 0#32 ⋆
              cell (t := i32) (trPtr + 12#64) 0#32 ⋆
              cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
              cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
              cell64 (trPtr + 32#64) bufPtr ⋆ region (trPtr + 40#64) 208 ⋆
              Eq (bt.buffer.At bufPtr) ⋆
              region (bufPtr + BitVec.ofNat 64 bt.buffer.length + BitVec.ofNat 64 len.toNat)
                (bt.bufferCap - bt.buffer.length - len.toNat)) ⋆ R
          refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨dataBs, R_cp, hdl,
            (by dsimp only [Arg.val, R_cp]; fperm hmFull),
            Or.inl (trFrameBytesReadable_lift hRd), fun m1 hm1 => ?_⟩))
          dsimp only [Arg.val, R_cp] at hm1
          have hm1m := sep_bytes_merge (p := bufPtr) (xs := bt.buffer) (ys := dataBs)
            (by omega) (by fperm hm1)
          have hadd : BitVec.ofNat 64 bt.buffer.length + len =
              BitVec.ofNat 64 (bt.buffer.length + dataBs.length) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hdl]
            rw [Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : bt.buffer.length + len.toNat < 2 ^ 64)]
          have hptrAdd : bufPtr + BitVec.ofNat 64 bt.buffer.length + BitVec.ofNat 64 len.toNat =
              bufPtr + BitVec.ofNat 64 (bt.buffer ++ dataBs).length := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, hdl]
            rw [Nat.mod_eq_of_lt (by omega : bt.buffer.length < 2 ^ 64),
              Nat.mod_eq_of_lt len.isLt,
              Nat.mod_eq_of_lt (by omega : bt.buffer.length + len.toNat < 2 ^ 64)]
            omega
          clear hm1 hmFull hm hmA
          sym => fsteps_nogrp; tactic =>
            rename_i m2 hm2
            have hUpdBt : (bt.update dataBs).2 = { bt with buffer := bt.buffer ++ dataBs } := by
              have hnot : ¬ (dataBs.length > bt.bufferCap - bt.buffer.length) := by omega
              simp [BufferedTranscript.update, herrF, hmdEq, hnot]
            rw [hUpdBt]
            dsimp only [TranscriptStateMem, TranscriptBufMem]
            rw [hptrAdd, show bt.bufferCap - bt.buffer.length - len.toNat =
                bt.bufferCap - (bt.buffer ++ dataBs).length by
                simp only [List.length_append, hdl]; omega] at hm2
            rw [hadd] at hm2
            have h1 : ((TranscriptHdrMem trPtr 0#64 0#32 0#32
                (BitVec.ofNat 64 (bt.buffer ++ dataBs).length) (BitVec.ofNat 64 bt.bufferCap)
                bufPtr ⋆ region (trPtr + 40#64) 208) ⋆
                (Eq ((bt.buffer ++ dataBs).At bufPtr) ⋆
                  region (bufPtr + BitVec.ofNat 64 (bt.buffer ++ dataBs).length)
                    (bt.bufferCap - (bt.buffer ++ dataBs).length) ⋆ R)) m2 := by
              dsimp only [TranscriptHdrMem]; rw [List.length_append] at hm2 ⊢; fperm hm2
            rcases sep_iff.mp h1 with ⟨m2tr, m2r, hu2, hd2, hm2tr, hm2r⟩
            have hst2 : TranscriptStructMem ro trPtr { bt with buffer := bt.buffer ++ dataBs }
                none bufPtr m2tr := by
              simp only [TranscriptStructMem, hmdEq, herrF, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hcapLt, by simp only [List.length_append]; omega, trivial, hm2tr⟩
            have h2 : (TranscriptStructMem ro trPtr { bt with buffer := bt.buffer ++ dataBs }
                none bufPtr ⋆ (Eq ((bt.buffer ++ dataBs).At bufPtr) ⋆
                  region (bufPtr + BitVec.ofNat 64 (bt.buffer ++ dataBs).length)
                    (bt.bufferCap - (bt.buffer ++ dataBs).length) ⋆ R)) m2 :=
              sep_iff.mpr ⟨m2tr, m2r, hu2, hd2, hst2, hm2r⟩
            fperm h2

#assert_std3 bssl_transcript_update_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
