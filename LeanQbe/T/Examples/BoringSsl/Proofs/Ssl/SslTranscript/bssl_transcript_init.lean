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
# WP Soundness Proof for `bssl_transcript_init` (`Proofs.Ssl.SslTranscript.bssl_transcript_init`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript
open scoped LeanQbe.T.FC

/-- Functional WP proof for `bssl_transcript_init(tr, buf, cap)` against
`bsslTranscriptInitSpec`: accepts uninitialized `region trPtr 248`, initializes all header fields,
zeroes `hash.raw` (`208` B), and returns `1#32`. -/
public theorem bssl_transcript_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslTranscriptInitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_transcript_init_body xs m Q X := by
  rintro ⟨trPtr, bufPtr, cap, ⟨⟩⟩ m Q X ⟨R, hmReg, hQ⟩
  dsimp only [Func.wpRoInd, bssl_transcript_init_body]
  obtain ⟨bs, hbsL, hmBs⟩ := region_to_eq_At hmReg
  let old : SSL_TRANSCRIPT := SSL_TRANSCRIPT.fromBytes bs
  have hm : (Eq (old.At trPtr) ⋆ R) m := by
    dsimp only [SSL_TRANSCRIPT.At, old]; rwa [SSL_TRANSCRIPT.toBytes_fromBytes bs hbsL]
  clear hmReg hmBs
  rw [transcript_At_eq_hdr] at hm; dsimp only [TranscriptHdrMem] at hm
  sym => fsteps_nogrp; tactic =>
    rename_i m1 hm1
    have hm1r : (region (trPtr + 40#64) 208 ⋆
        (cell64 trPtr 0#64 ⋆ cell (t := i32) (trPtr + 8#64) 0#32 ⋆
          cell (t := i32) (trPtr + 12#64) 0#32 ⋆ cell64 (trPtr + 16#64) 0#64 ⋆
          cell64 (trPtr + 24#64) cap ⋆ cell64 (trPtr + 32#64) bufPtr ⋆ R)) m1 :=
      eq_At_to_region_sep (bs := old.toBytes.drop 40)
        (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length]) (by fperm hm1)
    refine wpRoInd_call_m hZero ⟨_,
      (by dsimp only [Arg.val]
          rw [show trPtr + 40 + BitVec.signExtend 64 0 = trPtr + 40#64 from by simp,
            show (208 : BitVec 64).toNat = 208 from rfl]
          exact hm1r),
      fun m2 hm2 => ?_⟩
    dsimp only [Arg.val] at hm2
    rw [show (208 : BitVec 64).toNat = 208 from rfl,
      show trPtr + 40 + BitVec.signExtend 64 0 = trPtr + 40#64 from by simp] at hm2
    sym =>
      fsteps_nogrp; tactic =>
        have hz : (bssl_hash_ctx_u.mk 0#1664).toBytes = List.replicate 208 0 := by
          change Int.toBytes 208 (0#1664).toInt = List.replicate 208 0
          rw [BitVec.toInt_zero, int_toBytes_zero]
        have hdrop : (transcriptInitVal bufPtr cap).toBytes.drop 40 = List.replicate 208 0 := by
          have htk : ((transcriptInitVal bufPtr cap).toBytes.drop 40).take 208 =
              (transcriptInitVal bufPtr cap).toBytes.drop 40 :=
            List.take_of_length_le (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
          rw [← htk, SSL_TRANSCRIPT.slice_hash,
            show (transcriptInitVal bufPtr cap).hash = bssl_hash_ctx_u.mk 0#1664 from rfl, hz]
        rw [transcript_At_eq_hdr, hdrop]; dsimp only [TranscriptHdrMem, transcriptInitVal]
        fperm hm2

/-- Concrete non-vacuous witness: `bssl_transcript_init_wp` initializes an arbitrary `248`-byte
heap region at `0x4000` with buffer `0x5000` and capacity `64`. -/
public theorem bssl_transcript_init_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    let trPtr : BitVec 64 := 0x4000#64
    let bufPtr : BitVec 64 := 0x5000#64
    let m0 : Mem 64 := (List.replicate 248 (0xAA : UInt8)).At trPtr
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_body (trPtr, bufPtr, 64#64, ()) m0
      (fun (rc, ()) m1 => rc = 1#32 ∧ (Eq ((transcriptInitVal bufPtr 64#64).At trPtr) ⋆ emp) m1)
      (fun _ _ _ _ => False) :=
  bssl_transcript_init_wp ro Γ Ψ hZero (0x4000#64, 0x5000#64, 64#64, ()) _ _ _
    ⟨emp, by rw [sep_emp]; exact ⟨List.replicate 248 0xAA, List.length_replicate, rfl⟩,
      fun _ hm1 => ⟨rfl, hm1⟩⟩

#assert_std3 bssl_transcript_init_wp
#assert_std3 bssl_transcript_init_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
