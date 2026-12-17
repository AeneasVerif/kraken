/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
import LeanQbe.T.Logic.FrameCalc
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
# FrameCalc V2.9 WP Proof of `bssl_ssl_write` (Chunked Fragmentation + Partial-Write Resume)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

private theorem unwind_slot8_wr {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 8 ⋆ R) m) : ∃ mRest, (Eq mRest ⋆ region p 8) m ∧ R mRest := by
  have hc : (R ⋆ region p 8) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem cell64_to_reg8_wr {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hx => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩) h

/-- Invalid-argument (`num < 0 ∨ (num > 0 ∧ buf = 0)`) path of `bssl_ssl_write`. -/
private theorem bssl_ssl_write_badarg_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (sslPtr bufPtr : BitVec 64) (num : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hs0 : sslPtr ≠ 0#64) (ssl : BSSL_SSL) (R : Mem 64 → Prop)
    (hm : (Eq (ssl.At sslPtr) ⋆ R) m) (hm0 : ssl.mode_set ≠ 0#8)
    (hbadArg : num.slt 0#32 = true ∨ ((0#32 : BitVec 32).slt num = true ∧ bufPtr = 0#64))
    (hQ : ∀ m0, (Eq (({ ssl with rwstate := 0#32, err_code := 80#32 }).At sslPtr) ⋆ R) m0 →
      Q (-1#32, ()) m0) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_write_body (sslPtr, bufPtr, num, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_write_body]
  have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
  rcases hbadArg with hneg | ⟨hpos, hb0⟩
  · sym => fsteps; ftactic => framecalc
  · subst hb0
    have hnotNeg : num.slt 0#32 = false := by
      simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq,
        decide_eq_false_iff_not] at hpos ⊢; omega
    sym => fsteps; ftactic => framecalc

set_option maxHeartbeats 400000 in
/-- Dead or write-shutdown path of `bssl_ssl_write`. -/
private theorem bssl_ssl_write_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (sslPtr bufPtr : BitVec 64) (num : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hs0 : sslPtr ≠ 0#64) (ssl : BSSL_SSL) (R : Mem 64 → Prop)
    (hm : (Eq (ssl.At sslPtr) ⋆ R) m) (hm0 : ssl.mode_set ≠ 0#8)
    (hnotNeg : num.slt 0#32 = false)
    (hnb : ¬((0#32 : BitVec 32).slt num = true ∧ bufPtr = 0#64))
    (hdead : ssl.srv.hs.dead ≠ 0#8 ∨ ssl.write_shutdown ≠ 0#8)
    (hQ : ∀ m0,
      let ec := if ssl.err_code = 0#32 then 80#32 else ssl.err_code
      (Eq (({ ssl with rwstate := 0#32, err_code := ec }).At sslPtr) ⋆ R) m0 →
      Q (-1#32, ()) m0) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_write_body (sslPtr, bufPtr, num, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_write_body]
  have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
  by_cases hpos : (0#32 : BitVec 32).slt num = true
  · have hbNe : bufPtr ≠ 0#64 := fun h => hnb ⟨hpos, h⟩
    by_cases hec0 : ssl.err_code = 0#32
    · rw [ite_eq_left hec0] at hQ
      rcases hdead with hd | hws
      · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
        sym => fsteps; ftactic => framecalc
      · have hws' : BitVec.setWidth 32 ssl.write_shutdown ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hws
        by_cases hd : ssl.srv.hs.dead = 0#8
        · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd]; decide
          sym => fsteps; ftactic => framecalc
        · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
          sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hec0] at hQ
      rcases hdead with hd | hws
      · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
        sym => fsteps; ftactic => framecalc
      · have hws' : BitVec.setWidth 32 ssl.write_shutdown ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hws
        by_cases hd : ssl.srv.hs.dead = 0#8
        · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd]; decide
          sym => fsteps; ftactic => framecalc
        · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
          sym => fsteps; ftactic => framecalc
  · have hnotPos : (0#32 : BitVec 32).slt num = false := Bool.eq_false_iff.mpr hpos
    by_cases hec0 : ssl.err_code = 0#32
    · rw [ite_eq_left hec0] at hQ
      rcases hdead with hd | hws
      · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
        sym => fsteps; ftactic => framecalc
      · have hws' : BitVec.setWidth 32 ssl.write_shutdown ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hws
        by_cases hd : ssl.srv.hs.dead = 0#8
        · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd]; decide
          sym => fsteps; ftactic => framecalc
        · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
          sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hec0] at hQ
      rcases hdead with hd | hws
      · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
        sym => fsteps; ftactic => framecalc
      · have hws' : BitVec.setWidth 32 ssl.write_shutdown ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hws
        by_cases hd : ssl.srv.hs.dead = 0#8
        · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd]; decide
          sym => fsteps; ftactic => framecalc
        · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
          sym => fsteps; ftactic => framecalc

/-- Zero-length (`num = 0`) path of `bssl_ssl_write` (runs auto-handshake if `in_init`). -/
private theorem bssl_ssl_write_zero_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {doHsSpec : Spec [i64] [i32]}
    (hInInit : Γ.Has "bssl_ssl_in_init" bsslSslInInitSpec)
    (hDoHs : Γ.Has "bssl_ssl_do_handshake" doHsSpec) (hDoHsMono : doHsSpec.Mono)
    (sslPtr bufPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hs0 : sslPtr ≠ 0#64) (ssl : BSSL_SSL) (R : Mem 64 → Prop)
    (hm : (Eq (ssl.At sslPtr) ⋆ R) m) (hm0 : ssl.mode_set ≠ 0#8)
    (hd0 : ssl.srv.hs.dead = 0#8) (hws0 : ssl.write_shutdown = 0#8)
    (hrest :
      let ssl0 := { ssl with rwstate := 0#32 }
      if sslInInitVal ssl0 ≠ 0#32 then
        ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
          doHsSpec (sslPtr, ()) m0
            (fun (hrc, ()) mh => if hrc.sle 0#32 then Q (hrc, ()) mh else Q (0#32, ()) mh)
            (fun _ _ _ _ => False)
      else ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 → Q (0#32, ()) m0) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_write_body (sslPtr, bufPtr, 0#32, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_write_body]
  have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
  have hd0' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd0]; decide
  have hws0' : BitVec.setWidth 32 ssl.write_shutdown = 0#32 := by rw [hws0]; decide
  let ssl0 : BSSL_SSL := { ssl with rwstate := 0#32 }
  sym =>
    fsteps; ftactic =>
      rename_i m0 hm0s _ _ _
      have hm0'' : (Eq (ssl0.At sslPtr) ⋆ R) m0 := by
        dsimp only [ssl0, BSSL_SSL.At]; framecalc using hm0s
      refine wpRoInd_call_m hInInit ?_
      dsimp only [bsslSslInInitSpec, vals, Arg.val]; rw [ite_eq_right hs0]
      refine ⟨ssl0, R, hm0'', ?_⟩
      by_cases hii : sslInInitVal ssl0 ≠ 0#32
      · rw [ite_eq_left hii] at hrest
        sym =>
          fsteps; ftactic =>
            refine wpRoInd_call_m hDoHs
              (hDoHsMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) (hrest m0 hm0''))
            rintro ⟨hrc, ⟨⟩⟩ mh hh; dsimp only at hh
            by_cases hhrc : hrc.sle 0#32 = true
            · rw [ite_eq_left hhrc] at hh; sym => fsteps
            · rw [ite_eq_right hhrc] at hh; sym => fsteps
      · rw [ite_eq_right hii] at hrest
        have hii0 : sslInInitVal ssl0 = 0#32 := Classical.byContradiction hii
        rw [hii0]; have h0 := hrest m0 hm0''
        sym => fsteps; ftactic => exact h0

-- preflight: allow-maxhb: chunked TLS 1.3 record-sealing and BIO flush loop WP proof
set_option maxHeartbeats 800000 in
/-- Positive-length (`num > 0`) path of `bssl_ssl_write`: auto-handshake, pending-write resume,
`max_send_fragment` clamp, and chunked record loop. -/
private theorem bssl_ssl_write_pos_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {doHsSpec : Spec [i64] [i32]}
    {flushSpec : Spec [i64] [i32]}
    {sendRecSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hInInit : Γ.Has "bssl_ssl_in_init" bsslSslInInitSpec)
    (hDoHs : Γ.Has "bssl_ssl_do_handshake" doHsSpec) (hDoHsMono : doHsSpec.Mono)
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec) (hFlushMono : flushSpec.Mono)
    (hSendRec : Γ.Has "bssl_tls13_app_send_record_cap" sendRecSpec)
    (hSendRecMono : sendRecSpec.Mono)
    (sslPtr bufPtr : BitVec 64) (num : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hs0 : sslPtr ≠ 0#64) (ssl : BSSL_SSL) (R : Mem 64 → Prop)
    (hm : (Eq (ssl.At sslPtr) ⋆ R) m) (hm0 : ssl.mode_set ≠ 0#8)
    (hnotNeg : num.slt 0#32 = false) (hpos : (0#32 : BitVec 32).slt num = true)
    (hbNe : bufPtr ≠ 0#64) (hnum0 : num ≠ 0#32)
    (hd0 : ssl.srv.hs.dead = 0#8) (hws0 : ssl.write_shutdown = 0#8)
    (hrest :
      let ssl0 := { ssl with rwstate := 0#32 }
      let postHs : Mem 64 → Prop := fun mh =>
        flushSpec (sslPtr, ()) mh
          (fun (fl, ()) m1 =>
            if fl.sle 0#32 then Q (fl, ()) m1
            else
              ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                let want : BitVec 64 := BitVec.signExtend 64 num
                let off0 : BitVec 64 := ssl1.unreported_bytes_written
                let mf0 : BitVec 64 := BitVec.setWidth 64 ssl1.max_send_fragment
                let maxFrag : BitVec 64 :=
                  if mf0 = 0#64 ∨ (16384#64 : BitVec 64).ult mf0 then 16384#64 else mf0
                if ssl1.pending_write_pt_len ≠ 0#64 then
                  let off1 := off0 + ssl1.pending_write_pt_len
                  if want.ule off1 ∨ (ssl1.mode &&& 1#32) ≠ 0#32 then
                    let sslDone := { ssl1 with
                      pending_write_pt_len := 0#64, unreported_bytes_written := 0#64 }
                    ∀ m2, (Eq (sslDone.At sslPtr) ⋆ R1) m2 → Q (BitVec.setWidth 32 off1, ()) m2
                  else
                    let sslCont := { ssl1 with pending_write_pt_len := 0#64 }
                    ∀ m2, (Eq (sslCont.At sslPtr) ⋆ R1) m2 →
                      ∃ n, sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want maxFrag
                        Q n off1 m2
                else
                  ∃ n, sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want maxFrag
                    Q n off0 m1)
          (fun _ _ _ _ => False)
      if sslInInitVal ssl0 ≠ 0#32 then
        ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
          doHsSpec (sslPtr, ()) m0
            (fun (hrc, ()) mh => if hrc.sle 0#32 then Q (hrc, ()) mh else postHs mh)
            (fun _ _ _ _ => False)
      else ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 → postHs m0) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_write_body (sslPtr, bufPtr, num, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_write_body]
  have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
  have hd0' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd0]; decide
  have hws0' : BitVec.setWidth 32 ssl.write_shutdown = 0#32 := by rw [hws0]; decide
  let ssl0 : BSSL_SSL := { ssl with rwstate := 0#32 }
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m0 hm0s _ _ _ _
      have hm0'' : (Eq (ssl0.At sslPtr) ⋆ R) m0 := by
        dsimp only [ssl0, BSSL_SSL.At]; framecalc using hm0s
      have hPostJ : ∀ mh,
          flushSpec (sslPtr, ()) mh
            (fun (fl, ()) m1 =>
              if fl.sle 0#32 then Q (fl, ()) m1
              else
                ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                  (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                  let want : BitVec 64 := BitVec.signExtend 64 num
                  let off0 : BitVec 64 := ssl1.unreported_bytes_written
                  let mf0 : BitVec 64 := BitVec.setWidth 64 ssl1.max_send_fragment
                  let maxFrag : BitVec 64 :=
                    if mf0 = 0#64 ∨ (16384#64 : BitVec 64).ult mf0 then 16384#64 else mf0
                  if ssl1.pending_write_pt_len ≠ 0#64 then
                    let off1 := off0 + ssl1.pending_write_pt_len
                    if want.ule off1 ∨ (ssl1.mode &&& 1#32) ≠ 0#32 then
                      let sslDone := { ssl1 with
                        pending_write_pt_len := 0#64, unreported_bytes_written := 0#64 }
                      ∀ m2, (Eq (sslDone.At sslPtr) ⋆ R1) m2 → Q (BitVec.setWidth 32 off1, ()) m2
                    else
                      let sslCont := { ssl1 with pending_write_pt_len := 0#64 }
                      ∀ m2, (Eq (sslCont.At sslPtr) ⋆ R1) m2 →
                        ∃ n, sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want maxFrag
                          Q n off1 m2
                  else
                    ∃ n, sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want maxFrag
                      Q n off0 m1)
            (fun _ _ _ _ => False) → J () mh := by
        intro mh hflIn; apply hJ () mh
        sym =>
          fsteps; ftactic =>
            refine wpRoInd_call_m hFlush
              (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hflIn)
            rintro ⟨fl, ⟨⟩⟩ m1 h1; dsimp only at h1
            by_cases hfl : fl.sle 0#32 = true
            · rw [ite_eq_left hfl] at h1; sym => fsteps
            · rw [ite_eq_right hfl] at h1; rcases h1 with ⟨ssl1, R1, hm1, hrest1⟩
              let want : BitVec 64 := BitVec.signExtend 64 num
              let mf0 : BitVec 64 := BitVec.setWidth 64 ssl1.max_send_fragment
              let maxFrag : BitVec 64 :=
                if mf0 = 0#64 ∨ (16384#64 : BitVec 64).ult mf0 then 16384#64 else mf0
              sym =>
                fstep; ftactic =>
                  refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hfl) fun _ => ?_
                  sym =>
                    fstep; fstep; fstep; ftactic =>
                      refine FC.Head.wpRoInd_join_group (ts := [i64])
                        (fun (off, ()) m2 =>
                          ∃ (ssl2 : BSSL_SSL) (R2 : Mem 64 → Prop),
                            (Eq (ssl2.At sslPtr) ⋆ R2) m2 ∧
                            ssl2.max_send_fragment = ssl1.max_send_fragment ∧
                            ∃ n, sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want maxFrag
                              Q n off m2) ?_ ?_
                      · rintro _ ⟨off, ⟨⟩⟩ m2 ⟨ssl2, R2, hm2, hmfEq, n, hinv⟩
                        sym =>
                          fstep; fstep; fstep; ftactic =>
                            refine FC.Head.wpRoInd_join_group (ts := [i64])
                              (fun (mf, ()) m3 =>
                                mf = maxFrag ∧
                                ∃ n, sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want
                                  maxFrag Q n off m3) ?_ ?_
                            · rintro _ ⟨mf, ⟨⟩⟩ m3 ⟨rfl, n0, hinv0⟩
                              refine FC.Head.wpRoInd_join_group (ts := [i32, i64])
                                (fun (_, offE, ()) mE =>
                                  ∃ (sslE : BSSL_SSL) (RE : Mem 64 → Prop),
                                    (Eq (sslE.At sslPtr) ⋆ RE) mE ∧
                                    ∀ mEnd,
                                      (Eq (({ sslE with unreported_bytes_written := 0#64 }).At
                                        sslPtr) ⋆ RE) mEnd →
                                      Q (BitVec.setWidth 32 offE, ()) mEnd) ?_ ?_
                              · rintro _ ⟨_, offE, ⟨⟩⟩ mE ⟨sslE, RE, hmE, hQend⟩
                                sym => fsteps; ftactic => framecalc
                              · intro Jbr hJbr
                                refine aead_wpRoInd_loop1 (ts := [i32, i64])
                                  (fun k xs ml =>
                                    sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want
                                      maxFrag Q k xs.2.1 ml) ?_ ?_
                                · rintro J k ⟨curFl, curOff, ⟨⟩⟩ ml ih hinvK
                                  cases k with
                                  | zero =>
                                    rcases hinvK with ⟨hdoneW, sslL, RL, hml, hQend⟩
                                    have hgeN : want.toNat ≤ curOff.toNat := by
                                      simpa [BitVec.ule] using hdoneW
                                    sym => fsteps_nogrp; ftactic =>
                                      exact ⟨sslL, RL, hml, hQend⟩
                                  | succ k' =>
                                    rcases hinvK with ⟨sslL, RL, hml, hstep⟩
                                    by_cases hdoneW : want.ule curOff = true
                                    · rw [ite_eq_left hdoneW] at hstep
                                      have hgeN : want.toNat ≤ curOff.toNat := by
                                        simpa [BitVec.ule] using hdoneW
                                      sym => fsteps_nogrp; ftactic =>
                                        exact ⟨sslL, RL, hml, hstep⟩
                                    · rw [ite_eq_right hdoneW] at hstep
                                      have hltN : curOff.toNat < want.toNat := by
                                        simp only [BitVec.ule, decide_eq_true_eq] at hdoneW; omega
                                      let rem := want - curOff
                                      let chunk := if rem.ult maxFrag then rem else maxFrag
                                      sym =>
                                        fstep; ftactic =>
                                          refine FC.Head.head_wpRoInd_jnz rfl (fun _ => ?_)
                                            (fun h => by
                                              dsimp only [want] at hltN
                                              simp only [Arg.val, BitVec.ult,
                                                decide_eq_false_iff_not] at h; omega)
                                          sym =>
                                            fstep; ftactic =>
                                              refine FC.Head.wpRoInd_join_group (ts := [i64])
                                                (fun (ch, ()) mc => ch = chunk ∧ mc = ml) ?_ ?_
                                              · rintro _ ⟨ch, ⟨⟩⟩ mc ⟨rfl, rfl⟩
                                                refine FC.Head.head_wpRoInd_stackalloc hml
                                                  ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                                intro recLenPtr segR _ hRL _ mS hmS done hdone
                                                have haddr0 :
                                                    recLenPtr + BitVec.signExtend 64
                                                      (0 : BitVec 32) * (8 : BitVec 64) =
                                                    recLenPtr := by simp
                                                sym =>
                                                  fsteps_nogrp; ftactic =>
                                                    rename_i mSr hmSr
                                                    have hmSr' : (cell64 recLenPtr 0#64 ⋆
                                                        Eq (sslL.At sslPtr) ⋆ RL) mSr := by
                                                      dsimp only [BSSL_SSL.At]
                                                      framecalc using hmSr
                                                    refine wpRoInd_call_m hSendRec
                                                      (hSendRecMono _ _ _ _ _ _ ?_
                                                        (fun _ _ _ _ hf => False.elim hf)
                                                        (by dsimp only [vals, Arg.val]
                                                            rw [haddr0]
                                                            exact hstep recLenPtr mSr hmSr'))
                                                    rintro ⟨src, ⟨⟩⟩ m2
                                                      ⟨recLen, ssl2, R2, hm2, hrest2⟩
                                                    dsimp only at hrest2
                                                    by_cases hsrc : src = 1#32
                                                    · subst hsrc
                                                      rw [ite_eq_right (by simp)] at hrest2
                                                      have hm2' : (cell64
                                                          (recLenPtr + BitVec.signExtend 64
                                                            (0 : BitVec 32) * (8 : BitVec 64))
                                                          recLen ⋆
                                                          Eq (ssl2.toBytes.At sslPtr) ⋆ R2) m2 := by
                                                        rw [haddr0]; exact hm2
                                                      clear hm2
                                                      sym =>
                                                        fsteps_nogrp; ftactic =>
                                                          rename_i m3 hm3
                                                          let sslW := { ssl2 with
                                                            write_buf_off := 0#64,
                                                            write_buf_len := recLen,
                                                            pending_write_pt_len := chunk }
                                                          have hm3' : (cell64 recLenPtr recLen ⋆
                                                              Eq (sslW.At sslPtr) ⋆ R2) m3 := by
                                                            rw [haddr0] at hm3
                                                            dsimp only [sslW, BSSL_SSL.At]
                                                            framecalc using hm3
                                                          refine wpRoInd_call_m hFlush
                                                            (hFlushMono _ _ _ _ _ _ ?_
                                                              (fun _ _ _ _ hf => False.elim hf)
                                                              (hrest2 m3 hm3'))
                                                          rintro ⟨fl2, ⟨⟩⟩ m4
                                                            ⟨ssl4, R4, hm4, hrest4⟩
                                                          dsimp only at hrest4
                                                          by_cases hfl2 : fl2.sle 0#32 = true
                                                          · rw [ite_eq_left hfl2] at hrest4
                                                            sym => fsteps; ftactic =>
                                                              rename_i m5 hm5
                                                              let sslU := { ssl4 with
                                                                unreported_bytes_written := curOff }
                                                              obtain ⟨mRest, hUnw, hR⟩ :=
                                                                unwind_slot8_wr (by
                                                                  dsimp only [sslU, BSSL_SSL.At]
                                                                  framecalc using hm5 :
                                                                    (region recLenPtr 8 ⋆
                                                                      (Eq (sslU.At sslPtr) ⋆
                                                                        R4)) m5)
                                                              exact ⟨mRest, hUnw, hrest4 mRest hR⟩
                                                          · rw [ite_eq_right hfl2] at hrest4
                                                            by_cases hpw :
                                                                (ssl4.mode &&& 1#32) = 0#32
                                                            · rw [ite_eq_right (by simp [hpw])]
                                                                at hrest4
                                                              sym => fsteps_nogrp; ftactic =>
                                                                rename_i m5 hm5
                                                                let sslN := { ssl4 with
                                                                  pending_write_pt_len := 0#64 }
                                                                obtain ⟨mRest, hUnw, hR⟩ :=
                                                                  unwind_slot8_wr (by
                                                                    dsimp only [sslN, BSSL_SSL.At]
                                                                    framecalc using hm5 :
                                                                      (region recLenPtr 8 ⋆
                                                                        (Eq (sslN.At sslPtr) ⋆
                                                                          R4)) m5)
                                                                refine ⟨mRest, hUnw, ?_⟩
                                                                sym => fsteps_nogrp; ftactic =>
                                                                  exact ih k'
                                                                    (fl2, curOff + chunk, ()) mRest
                                                                    (Nat.lt_succ_self _)
                                                                    (hrest4 mRest hR)
                                                            · rw [ite_eq_left hpw] at hrest4
                                                              sym => fsteps_nogrp; ftactic =>
                                                                rename_i m5 hm5
                                                                let sslN := { ssl4 with
                                                                  pending_write_pt_len := 0#64 }
                                                                obtain ⟨mRest, hUnw, hR⟩ :=
                                                                  unwind_slot8_wr (by
                                                                    dsimp only [sslN, BSSL_SSL.At]
                                                                    framecalc using hm5 :
                                                                      (region recLenPtr 8 ⋆
                                                                        (Eq (sslN.At sslPtr) ⋆
                                                                          R4)) m5)
                                                                refine ⟨mRest, hUnw, ?_⟩
                                                                sym => fsteps_nogrp; ftactic =>
                                                                  exact ⟨sslN, R4, hR, hrest4⟩
                                                    · rw [ite_eq_left hsrc] at hrest2
                                                      by_cases hrn : src.slt 0#32 = true
                                                      · rw [ite_eq_left hrn] at hrest2
                                                        sym => fsteps; ftactic =>
                                                          rename_i m5 hm5
                                                          let sslE := { ssl2 with
                                                            err_code := 0#32 - src,
                                                            write_shutdown := 2#8,
                                                            unreported_bytes_written := 0#64 }
                                                          obtain ⟨mRest, hUnw, hR⟩ :=
                                                            unwind_slot8_wr (cell64_to_reg8_wr (by
                                                              dsimp only [sslE, BSSL_SSL.At]
                                                              framecalc using hm5 :
                                                                (cell64 recLenPtr recLen ⋆
                                                                  (Eq (sslE.At sslPtr) ⋆ R2)) m5))
                                                          exact ⟨mRest, hUnw, hrest2 mRest hR⟩
                                                      · rw [ite_eq_right hrn] at hrest2
                                                        sym => fsteps; ftactic =>
                                                          rename_i m5 hm5
                                                          let sslE := { ssl2 with
                                                            err_code := 80#32,
                                                            write_shutdown := 2#8,
                                                            unreported_bytes_written := 0#64 }
                                                          obtain ⟨mRest, hUnw, hR⟩ :=
                                                            unwind_slot8_wr (cell64_to_reg8_wr (by
                                                              dsimp only [sslE, BSSL_SSL.At]
                                                              framecalc using hm5 :
                                                                (cell64 recLenPtr recLen ⋆
                                                                  (Eq (sslE.At sslPtr) ⋆ R2)) m5))
                                                          exact ⟨mRest, hUnw, hrest2 mRest hR⟩
                                              · intro Jc hJc
                                                by_cases hrc : rem.ult maxFrag = true
                                                · have hltC : rem.toNat < maxFrag.toNat := by
                                                    simpa [BitVec.ult] using hrc
                                                  sym => fsteps; ftactic =>
                                                    exact ⟨by dsimp only [chunk]
                                                              rw [ite_eq_left hrc], rfl⟩
                                                · have hgeC : maxFrag.toNat ≤ rem.toNat := by
                                                    simp only [BitVec.ult,
                                                      decide_eq_true_eq] at hrc; omega
                                                  sym => fsteps; ftactic =>
                                                    exact ⟨by dsimp only [chunk]
                                                              rw [ite_eq_right hrc], rfl⟩
                                · intro J hJ
                                  sym => fsteps_nogrp; ftactic =>
                                    exact hJ n0 (fl, off, ()) m3 hinv0
                            · intro Jm hJm
                              by_cases hmfBad :
                                  mf0 = 0#64 ∨ (16384#64 : BitVec 64).ult mf0 = true
                              · have hmfE : maxFrag = 16384#64 := by
                                  dsimp only [maxFrag]; rw [ite_eq_left hmfBad]
                                rcases hmfBad with h0 | hbig
                                · sym => fsteps; ftactic => exact ⟨hmfE.symm, n, hinv⟩
                                · have hbigN : 16384 < mf0.toNat := by
                                    simpa [BitVec.ult] using hbig
                                  by_cases h0 : mf0 = 0#64
                                  · sym => fsteps
                                  · sym => fsteps; ftactic => exact ⟨hmfE.symm, n, hinv⟩
                              · have hmfE : maxFrag = mf0 := by
                                  dsimp only [maxFrag]; rw [ite_eq_right hmfBad]
                                have h0 : mf0 ≠ 0#64 := fun h => hmfBad (Or.inl h)
                                have hleN : mf0.toNat ≤ 16384 := by
                                  have hnb : ¬(16384#64 : BitVec 64).ult mf0 = true :=
                                    fun h => hmfBad (Or.inr h)
                                  simp only [BitVec.ult, BitVec.toNat_ofNat,
                                    decide_eq_true_eq] at hnb; omega
                                sym => fsteps; ftactic => exact ⟨by rw [hmfE, hmfEq], n, hinv⟩
                      · intro Joff hJoff
                        by_cases hpend : ssl1.pending_write_pt_len = 0#64
                        · rw [ite_eq_right (by simp [hpend])] at hrest1
                          sym => fsteps; ftactic => exact ⟨ssl1, R1, hm1, rfl, hrest1⟩
                        · rw [ite_eq_left hpend] at hrest1
                          let off1 := ssl1.unreported_bytes_written + ssl1.pending_write_pt_len
                          by_cases hretEarly :
                              want.ule off1 = true ∨ (ssl1.mode &&& 1#32) ≠ 0#32
                          · rw [ite_eq_left hretEarly] at hrest1
                            rcases hretEarly with hge | hpw
                            · have hgeN : want.toNat ≤ off1.toNat := by
                                simpa [BitVec.ule] using hge
                              sym => fsteps; ftactic => framecalc
                            · by_cases hge : want.ule off1 = true
                              · have hgeN : want.toNat ≤ off1.toNat := by
                                  simpa [BitVec.ule] using hge
                                sym => fsteps; ftactic => framecalc
                              · have hltN : off1.toNat < want.toNat := by
                                  simp only [BitVec.ule, decide_eq_true_eq] at hge; omega
                                sym => fsteps; ftactic => framecalc
                          · rw [ite_eq_right hretEarly] at hrest1
                            have hltN : off1.toNat < want.toNat := by
                              have h : ¬want.ule off1 = true := fun x => hretEarly (Or.inl x)
                              simp only [BitVec.ule, decide_eq_true_eq] at h; omega
                            have hpw0 : (ssl1.mode &&& 1#32) = 0#32 :=
                              Classical.byContradiction fun h => hretEarly (Or.inr h)
                            sym => fsteps; ftactic =>
                              rename_i m2 hm2 _
                              let sslCont := { ssl1 with pending_write_pt_len := 0#64 }
                              have hm2' : (Eq (sslCont.At sslPtr) ⋆ R1) m2 := by
                                dsimp only [sslCont, BSSL_SSL.At]; framecalc using hm2
                              exact ⟨sslCont, R1, hm2', rfl, hrest1 m2 hm2'⟩
      refine wpRoInd_call_m hInInit ?_
      dsimp only [bsslSslInInitSpec, vals, Arg.val]; rw [ite_eq_right hs0]
      refine ⟨ssl0, R, hm0'', ?_⟩
      by_cases hii : sslInInitVal ssl0 ≠ 0#32
      · rw [ite_eq_left hii] at hrest
        sym =>
          fsteps; ftactic =>
            refine wpRoInd_call_m hDoHs
              (hDoHsMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) (hrest m0 hm0''))
            rintro ⟨hrc, ⟨⟩⟩ mh hh; dsimp only at hh
            by_cases hhrc : hrc.sle 0#32 = true
            · rw [ite_eq_left hhrc] at hh; sym => fsteps
            · rw [ite_eq_right hhrc] at hh
              sym => fstep; ftactic =>
                refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hhrc) fun _ => ?_
                exact FC.Head.head_wpRoInd_jump rfl rfl (hPostJ mh hh)
      · rw [ite_eq_right hii] at hrest
        have hii0 : sslInInitVal ssl0 = 0#32 := Classical.byContradiction hii
        rw [hii0]
        sym => fstep; ftactic =>
          refine FC.Head.head_wpRoInd_jnz rfl (fun h => by simp [Arg.val] at h) fun _ => ?_
          exact FC.Head.head_wpRoInd_jump rfl rfl (hPostJ m0 (hrest m0 hm0''))

/-- WP soundness proof for `bssl_ssl_write` against `bsslSslWriteDirectSpec`. -/
public theorem bssl_ssl_write_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {doHsSpec : Spec [i64] [i32]}
    {flushSpec : Spec [i64] [i32]}
    {sendRecSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hInInit : Γ.Has "bssl_ssl_in_init" bsslSslInInitSpec)
    (hDoHs : Γ.Has "bssl_ssl_do_handshake" doHsSpec) (hDoHsMono : doHsSpec.Mono)
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec) (hFlushMono : flushSpec.Mono)
    (hSendRec : Γ.Has "bssl_tls13_app_send_record_cap" sendRecSpec)
    (hSendRecMono : sendRecSpec.Mono) :
    ∀ xs m Q X, bsslSslWriteDirectSpec doHsSpec flushSpec sendRecSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_write_body xs m Q X := by
  rintro ⟨sslPtr, bufPtr, num, ⟨⟩⟩ m Q X hpre
  by_cases hs0 : sslPtr = 0#64
  · subst hs0; dsimp only [Func.wpRoInd, bssl_ssl_write_body, bsslSslWriteDirectSpec] at hpre ⊢
    rw [ite_eq_left rfl] at hpre; sym => fsteps
  · dsimp only [bsslSslWriteDirectSpec] at hpre; rw [ite_eq_right hs0] at hpre
    rcases hpre with ⟨ssl, R, hm, hrest⟩
    by_cases hm0 : ssl.mode_set = 0#8
    · dsimp only [Func.wpRoInd, bssl_ssl_write_body]; rw [ite_eq_left hm0] at hrest
      have hm0' : BitVec.setWidth 32 ssl.mode_set = 0#32 := by rw [hm0]; decide
      sym => fsteps
    · rw [ite_eq_right hm0] at hrest
      by_cases hbadArg : num.slt 0#32 = true ∨ ((0#32 : BitVec 32).slt num = true ∧ bufPtr = 0#64)
      · rw [ite_eq_left hbadArg] at hrest
        exact bssl_ssl_write_badarg_wp ro Γ Ψ sslPtr bufPtr num m Q X hs0 ssl R hm hm0 hbadArg hrest
      · rw [ite_eq_right hbadArg] at hrest
        have hnotNeg : num.slt 0#32 = false :=
          Bool.eq_false_iff.mpr fun h => hbadArg (Or.inl h)
        have hnb : ¬((0#32 : BitVec 32).slt num = true ∧ bufPtr = 0#64) :=
          fun h => hbadArg (Or.inr h)
        by_cases hdead : ssl.srv.hs.dead ≠ 0#8 ∨ ssl.write_shutdown ≠ 0#8
        · rw [ite_eq_left hdead] at hrest
          exact bssl_ssl_write_dead_wp ro Γ Ψ sslPtr bufPtr num m Q X hs0 ssl R hm hm0 hnotNeg
            hnb hdead hrest
        · rw [ite_eq_right hdead] at hrest
          have hd0 : ssl.srv.hs.dead = 0#8 :=
            Classical.byContradiction fun h => hdead (Or.inl h)
          have hws0 : ssl.write_shutdown = 0#8 :=
            Classical.byContradiction fun h => hdead (Or.inr h)
          by_cases hnum0 : num = 0#32
          · subst hnum0; simp only [↓reduceIte] at hrest
            exact bssl_ssl_write_zero_wp ro Γ Ψ hInInit hDoHs hDoHsMono sslPtr bufPtr m Q X hs0
              ssl R hm hm0 hd0 hws0 hrest
          · have hpos : (0#32 : BitVec 32).slt num = true := by
              simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq,
                decide_eq_false_iff_not] at hnotNeg ⊢
              have hne : num.toInt ≠ 0 :=
                fun h => hnum0 (by apply BitVec.eq_of_toInt_eq; simpa using h)
              omega
            have hbNe : bufPtr ≠ 0#64 := fun h => hnb ⟨hpos, h⟩
            simp only [ite_eq_right hnum0] at hrest
            exact bssl_ssl_write_pos_wp ro Γ Ψ hInInit hDoHs hDoHsMono hFlush hFlushMono hSendRec
              hSendRecMono sslPtr bufPtr num m Q X hs0 ssl R hm hm0 hnotNeg hpos hbNe hnum0 hd0
              hws0 hrest

#assert_std3 bssl_ssl_write_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
