/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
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
# FrameCalc V2.9 WP Proof of Two-Stage `bssl_ssl_shutdown` (RFC 8446 §6.1)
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
open scoped LeanQbe.T.FC

private theorem bv8_zext32_eq_1_iff (b : BitVec 8) :
    (BitVec.setWidth 32 b = 1#32) ↔ (b = 1#8) := by revert b; decide

private theorem bv8_zext32_eq_2_iff_sh (b : BitVec 8) :
    (BitVec.setWidth 32 b = 2#32) ↔ (b = 2#8) := by revert b; decide

private theorem unwind_slot8_sh {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 8 ⋆ R) m) : ∃ mRest, (Eq mRest ⋆ region p 8) m ∧ R mRest := by
  have hc : (R ⋆ region p 8) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem cell64_to_reg8_sh {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hx => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩) h

set_option maxHeartbeats 600000 in
/-- WP soundness proof for two-stage `bssl_ssl_shutdown` against `bsslSslShutdownDirectSpec`. -/
public theorem bssl_ssl_shutdown_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {flushSpec : Spec [i64] [i32]}
    {closeNotifySpec : Spec [i64, i64, i64, i64] [i32]}
    {readImplSpec : Spec [i64] [i32]}
    (hInInit : Γ.Has "bssl_ssl_in_init" bsslSslInInitSpec)
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec)
    (hFlushMono : flushSpec.Mono)
    (hCn : Γ.Has "bssl_tls13_close_notify_cap" closeNotifySpec)
    (hCnMono : closeNotifySpec.Mono)
    (hReadImpl : Γ.Has "ssl_read_impl" readImplSpec)
    (hReadImplMono : readImplSpec.Mono) :
    ∀ xs m Q X, bsslSslShutdownDirectSpec flushSpec closeNotifySpec readImplSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_shutdown_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_shutdown_body, bsslSslShutdownDirectSpec] at hpre ⊢
  by_cases hs0 : sslPtr = 0#64
  · subst hs0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right hs0] at hpre; rcases hpre with ⟨ssl, R, hm, hrest⟩
    by_cases hm0 : ssl.mode_set = 0#8
    · rw [ite_eq_left hm0] at hrest
      have hm0' : BitVec.setWidth 32 ssl.mode_set = 0#32 := by rw [hm0]; decide
      sym => fsteps
    · rw [ite_eq_right hm0] at hrest
      have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
      sym =>
        fsteps_nogrp; ftactic =>
          rename_i m0 hm0s
          let ssl0 : BSSL_SSL := { ssl with rwstate := 0#32 }
          have hm0' : (Eq (ssl0.toBytes.At sslPtr) ⋆ R) m0 := by
            dsimp only [ssl0]; framecalc using hm0s
          clear hm0s
          refine wpRoInd_call_m hInInit ?_
          dsimp only [bsslSslInInitSpec, vals, Arg.val]; rw [ite_eq_right hs0]
          refine ⟨ssl0, R, hm0', ?_⟩
          by_cases hii : sslInInitVal ssl0 ≠ 0#32
          · rw [ite_eq_left hii] at hrest
            sym => fsteps; ftactic => exact hm0'
          · rw [ite_eq_right hii] at hrest
            have hii0 : sslInInitVal ssl0 = 0#32 := Classical.byContradiction hii
            rw [hii0]
            by_cases hq : ssl0.quiet_shutdown ≠ 0#8
            · rw [ite_eq_left hq] at hrest
              have hq32 : BitVec.setWidth 32 ssl0.quiet_shutdown ≠ 0#32 :=
                (bv8_zext32_ne_zero _).mpr hq
              sym => fsteps_nogrp; ftactic =>
                rename_i m1 hm1; framecalc using hm1
            · rw [ite_eq_right hq] at hrest
              have hq0 : ssl0.quiet_shutdown = 0#8 := Classical.byContradiction hq
              have hq32 : BitVec.setWidth 32 ssl0.quiet_shutdown = 0#32 := by rw [hq0]; decide
              by_cases hws1 : ssl0.write_shutdown ≠ 1#8
              · rw [ite_eq_left hws1] at hrest
                have hws1' : BitVec.setWidth 32 ssl0.write_shutdown ≠ 1#32 :=
                  fun h => hws1 ((bv8_zext32_eq_1_iff _).mp h)
                by_cases hdead : ssl0.write_shutdown = 2#8 ∨ ssl0.srv.hs.dead ≠ 0#8
                · rw [ite_eq_left hdead] at hrest
                  by_cases hec0 : ssl0.err_code = 0#32
                  · rw [ite_eq_left hec0] at hrest
                    rcases hdead with hw2 | hd
                    · have hw2' : BitVec.setWidth 32 ssl0.write_shutdown = 2#32 :=
                        (bv8_zext32_eq_2_iff_sh _).mpr hw2
                      sym => fsteps; ftactic => rename_i m1 hm1; framecalc using hm1
                    · have hd' : BitVec.setWidth 32 ssl0.srv.hs.dead ≠ 0#32 :=
                        (bv8_zext32_ne_zero _).mpr hd
                      by_cases hw2 : ssl0.write_shutdown = 2#8
                      · have hw2' : BitVec.setWidth 32 ssl0.write_shutdown = 2#32 :=
                          (bv8_zext32_eq_2_iff_sh _).mpr hw2
                        sym => fsteps; ftactic => rename_i m1 hm1; framecalc using hm1
                      · have hw2' : BitVec.setWidth 32 ssl0.write_shutdown ≠ 2#32 :=
                          fun h => hw2 ((bv8_zext32_eq_2_iff_sh _).mp h)
                        sym => fsteps; ftactic => rename_i m1 hm1; framecalc using hm1
                  · rw [ite_eq_right hec0] at hrest
                    rcases hdead with hw2 | hd
                    · have hw2' : BitVec.setWidth 32 ssl0.write_shutdown = 2#32 :=
                        (bv8_zext32_eq_2_iff_sh _).mpr hw2
                      sym => fsteps; ftactic => framecalc using hm0'
                    · have hd' : BitVec.setWidth 32 ssl0.srv.hs.dead ≠ 0#32 :=
                        (bv8_zext32_ne_zero _).mpr hd
                      by_cases hw2 : ssl0.write_shutdown = 2#8
                      · have hw2' : BitVec.setWidth 32 ssl0.write_shutdown = 2#32 :=
                          (bv8_zext32_eq_2_iff_sh _).mpr hw2
                        sym => fsteps; ftactic => framecalc using hm0'
                      · have hw2' : BitVec.setWidth 32 ssl0.write_shutdown ≠ 2#32 :=
                          fun h => hw2 ((bv8_zext32_eq_2_iff_sh _).mp h)
                        sym => fsteps; ftactic => framecalc using hm0'
                · rw [ite_eq_right hdead] at hrest
                  have hw2 : ssl0.write_shutdown ≠ 2#8 := fun h => hdead (Or.inl h)
                  have hd0 : ssl0.srv.hs.dead = 0#8 :=
                    Classical.byContradiction fun h => hdead (Or.inr h)
                  have hw2' : BitVec.setWidth 32 ssl0.write_shutdown ≠ 2#32 :=
                    fun h => hw2 ((bv8_zext32_eq_2_iff_sh _).mp h)
                  have hd0' : BitVec.setWidth 32 ssl0.srv.hs.dead = 0#32 := by rw [hd0]; decide
                  sym =>
                    fsteps; ftactic =>
                      refine wpRoInd_call_m hFlush
                        (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                          (hrest m0 hm0'))
                      rintro ⟨fl, ⟨⟩⟩ m1 h1; dsimp only at h1
                      by_cases hfl : fl.sle 0#32 = true
                      · rw [ite_eq_left hfl] at h1; sym => fsteps
                      · rw [ite_eq_right hfl] at h1; rcases h1 with ⟨ssl1, R1, hm1, hrest1⟩
                        sym =>
                          fstep; ftactic =>
                            refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hfl) fun _ => ?_
                            refine FC.Head.wpRoInd_join_group (ts := [])
                              (fun () mq =>
                                flushSpec (sslPtr, ()) mq
                                  (fun (fl2, ()) m5 =>
                                    if fl2.sle 0#32 then Q (-1#32, ()) m5
                                    else ∃ (ssl5 : BSSL_SSL) (R5 : Mem 64 → Prop),
                                      (Eq (ssl5.At sslPtr) ⋆ R5) m5 ∧
                                      ∀ m6,
                                        (Eq (({ ssl5 with write_shutdown := 1#8 }).At sslPtr) ⋆
                                          R5) m6 →
                                        Q (if ssl5.read_shutdown = 1#8 then 1#32 else 0#32, ()) m6)
                                  (fun _ _ _ _ => False)) ?_ ?_
                            · rintro _ ⟨⟩ mq hfl2
                              refine wpRoInd_call_m hFlush
                                (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hfl2)
                              rintro ⟨fl2, ⟨⟩⟩ m5 h5; dsimp only at h5
                              by_cases hfl2l : fl2.sle 0#32 = true
                              · rw [ite_eq_left hfl2l] at h5; sym => fsteps
                              · rw [ite_eq_right hfl2l] at h5; rcases h5 with ⟨ssl5, R5, hm5, hQ5⟩
                                by_cases hrs1 : ssl5.read_shutdown = 1#8
                                · rw [ite_eq_left hrs1] at hQ5
                                  have hrs1' : BitVec.setWidth 32 ssl5.read_shutdown = 1#32 :=
                                    (bv8_zext32_eq_1_iff _).mpr hrs1
                                  sym => fsteps; ftactic => rename_i m6 hm6; framecalc using hm6
                                · rw [ite_eq_right hrs1] at hQ5
                                  have hrs1' : BitVec.setWidth 32 ssl5.read_shutdown ≠ 1#32 :=
                                    fun h => hrs1 ((bv8_zext32_eq_1_iff _).mp h)
                                  sym => fsteps; ftactic => rename_i m6 hm6; framecalc using hm6
                            · intro Jq hJq
                              by_cases hq0 : ssl1.close_notify_queued = 0#8
                              · rw [ite_eq_left hq0] at hrest1
                                have hq0' : BitVec.setWidth 32 ssl1.close_notify_queued = 0#32 := by
                                  rw [hq0]; decide
                                sym =>
                                  fstep; fstep; fstep; fstep; ftactic =>
                                    refine FC.Head.head_wpRoInd_jnz rfl (fun _ => ?_)
                                      (fun h => by simp [Arg.val, hq0'] at h)
                                    refine FC.Head.head_wpRoInd_stackalloc hm1
                                      ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                    intro cnLenPtr segC _ hCL _ m2 hm2 done hdone
                                    have haddr0 :
                                        cnLenPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                          (8 : BitVec 64) = cnLenPtr := by simp
                                    sym =>
                                      fsteps_nogrp; ftactic =>
                                        rename_i m3 hm3
                                        have hm3' : (cell64 cnLenPtr 0#64 ⋆
                                            Eq (ssl1.At sslPtr) ⋆ R1) m3 := by
                                          dsimp only [BSSL_SSL.At]; framecalc using hm3
                                        refine wpRoInd_call_m hCn
                                          (hCnMono _ _ _ _ _ _ ?_
                                            (fun _ _ _ _ hf => False.elim hf)
                                            (by dsimp only [vals, Arg.val]; rw [haddr0]
                                                exact hrest1 cnLenPtr m3 hm3'))
                                        rintro ⟨rc, ⟨⟩⟩ m4 ⟨cnLen, ssl3, R3, hm4, hrest3⟩
                                        dsimp only at hrest3
                                        by_cases hrc : rc = 1#32
                                        · subst hrc; rw [ite_eq_right (by simp)] at hrest3
                                          have hm4' : (cell64
                                              (cnLenPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                                (8 : BitVec 64)) cnLen ⋆
                                              Eq (ssl3.toBytes.At sslPtr) ⋆ R3) m4 := by
                                            rw [haddr0]; exact hm4
                                          clear hm4
                                          sym =>
                                            fsteps_nogrp; ftactic =>
                                              rename_i m5 hm5
                                              let sslQ := { ssl3 with
                                                write_buf_off := 0#64, write_buf_len := cnLen,
                                                close_notify_queued := 1#8 }
                                              obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_sh
                                                (cell64_to_reg8_sh (by
                                                  rw [haddr0] at hm5
                                                  dsimp only [sslQ, BSSL_SSL.At]
                                                  framecalc using hm5 :
                                                    (cell64 cnLenPtr cnLen ⋆
                                                      (Eq (sslQ.At sslPtr) ⋆ R3)) m5))
                                              refine ⟨mRest, hUnw, ?_⟩
                                              sym => fsteps_nogrp; ftactic =>
                                                exact hrest3 mRest hR
                                        · rw [ite_eq_left hrc] at hrest3
                                          by_cases hrn : rc.slt 0#32 = true
                                          · rw [ite_eq_left hrn] at hrest3
                                            sym =>
                                              fsteps; ftactic =>
                                                rename_i m5 hm5
                                                let sslE := { ssl3 with
                                                  err_code := 0#32 - rc, write_shutdown := 2#8 }
                                                obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_sh
                                                  (cell64_to_reg8_sh (by
                                                    dsimp only [sslE, BSSL_SSL.At]
                                                    framecalc using hm5 :
                                                      (cell64 cnLenPtr cnLen ⋆
                                                        (Eq (sslE.At sslPtr) ⋆ R3)) m5))
                                                exact ⟨mRest, hUnw, hrest3 mRest hR⟩
                                          · rw [ite_eq_right hrn] at hrest3
                                            sym =>
                                              fsteps; ftactic =>
                                                rename_i m5 hm5
                                                let sslE := { ssl3 with
                                                  err_code := 80#32, write_shutdown := 2#8 }
                                                obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_sh
                                                  (cell64_to_reg8_sh (by
                                                    dsimp only [sslE, BSSL_SSL.At]
                                                    framecalc using hm5 :
                                                      (cell64 cnLenPtr cnLen ⋆
                                                        (Eq (sslE.At sslPtr) ⋆ R3)) m5))
                                                exact ⟨mRest, hUnw, hrest3 mRest hR⟩
                              · rw [ite_eq_right hq0] at hrest1
                                have hq0' : BitVec.setWidth 32 ssl1.close_notify_queued ≠ 0#32 :=
                                  (bv8_zext32_ne_zero _).mpr hq0
                                sym => fsteps; ftactic => exact hrest1
              · rw [ite_eq_right hws1] at hrest
                have hws1e : ssl0.write_shutdown = 1#8 := Classical.byContradiction hws1
                have hws1' : BitVec.setWidth 32 ssl0.write_shutdown = 1#32 :=
                  (bv8_zext32_eq_1_iff _).mpr hws1e
                by_cases hrs1 : ssl0.read_shutdown ≠ 1#8
                · rw [ite_eq_left hrs1] at hrest
                  have hrs1' : BitVec.setWidth 32 ssl0.read_shutdown ≠ 1#32 :=
                    fun h => hrs1 ((bv8_zext32_eq_1_iff _).mp h)
                  by_cases happ : ssl0.app_buf_off.ult ssl0.app_buf_len = true
                  · rw [ite_eq_left happ] at hrest
                    have happN : ssl0.app_buf_off.toNat < ssl0.app_buf_len.toNat := by
                      simpa [BitVec.ult] using happ
                    sym => fsteps; ftactic => rename_i m1 hm1; framecalc using hm1
                  · rw [ite_eq_right happ] at hrest
                    have happN : ssl0.app_buf_len.toNat ≤ ssl0.app_buf_off.toNat := by
                      simp only [BitVec.ult, decide_eq_true_eq] at happ; omega
                    sym =>
                      fsteps; ftactic =>
                        refine wpRoInd_call_m hReadImpl
                          (hReadImplMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                            (hrest m0 hm0'))
                        rintro ⟨rrc, ⟨⟩⟩ m1 ⟨ssl1, R1, hm1, hrest1⟩
                        dsimp only at hrest1
                        by_cases hpos : (0#32 : BitVec 32).slt rrc = true
                        · rw [ite_eq_left hpos] at hrest1
                          sym => fsteps; ftactic => rename_i m2 hm2; framecalc using hm2
                        · rw [ite_eq_right hpos] at hrest1
                          by_cases hrs1b : ssl1.read_shutdown = 1#8
                          · rw [ite_eq_left hrs1b] at hrest1
                            have hrs1b' : BitVec.setWidth 32 ssl1.read_shutdown = 1#32 :=
                              (bv8_zext32_eq_1_iff _).mpr hrs1b
                            sym => fsteps
                          · rw [ite_eq_right hrs1b] at hrest1
                            have hrs1b' : BitVec.setWidth 32 ssl1.read_shutdown ≠ 1#32 :=
                              fun h => hrs1b ((bv8_zext32_eq_1_iff _).mp h)
                            sym => fsteps
                · rw [ite_eq_right hrs1] at hrest
                  have hrs1e : ssl0.read_shutdown = 1#8 := Classical.byContradiction hrs1
                  have hrs1' : BitVec.setWidth 32 ssl0.read_shutdown = 1#32 :=
                    (bv8_zext32_eq_1_iff _).mpr hrs1e
                  sym => fsteps; ftactic => exact hm0'

#assert_std3 bssl_ssl_shutdown_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
