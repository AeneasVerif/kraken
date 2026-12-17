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
# FrameCalc V2.9 WP Proof of `bssl_ssl_key_update`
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

private theorem unwind_slot8 {klenPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region klenPtr 8 ⋆ R) m) :
    ∃ mRest, (Eq mRest ⋆ region klenPtr 8) m ∧ R mRest := by
  have hc : (R ⋆ region klenPtr 8) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem cell64_to_region8 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hx => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩) h

set_option maxHeartbeats 400000 in
/-- WP soundness proof for `bssl_ssl_key_update` against `bsslSslKeyUpdateDirectSpec`. -/
public theorem bssl_ssl_key_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {flushSpec : Spec [i64] [i32]}
    {sendKuSpec : Spec [i64, i8, i64, i64, i64] [i32]}
    (hInInit : Γ.Has "bssl_ssl_in_init" bsslSslInInitSpec)
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec)
    (hFlushMono : flushSpec.Mono)
    (hSendKu : Γ.Has "bssl_tls13_send_key_update_cap" sendKuSpec)
    (hSendKuMono : sendKuSpec.Mono) :
    ∀ xs m Q X, bsslSslKeyUpdateDirectSpec flushSpec sendKuSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_key_update_body xs m Q X := by
  rintro ⟨sslPtr, reqType, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_key_update_body, bsslSslKeyUpdateDirectSpec] at hpre ⊢
  by_cases hs0 : sslPtr = 0#64
  · subst hs0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right hs0] at hpre; rcases hpre with ⟨ssl, R, hm, hrest⟩
    by_cases hm0 : ssl.mode_set = 0#8
    · rw [ite_eq_left (Or.inl hm0)] at hrest
      have hm0' : BitVec.setWidth 32 ssl.mode_set = 0#32 := by rw [hm0]; decide
      sym => fsteps
    · have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
      sym =>
        fsteps; ftactic =>
          refine wpRoInd_call_m hInInit ?_
          dsimp only [bsslSslInInitSpec, vals, Arg.val]; rw [ite_eq_right hs0]
          refine ⟨ssl, R, hm, ?_⟩
          by_cases hii : sslInInitVal ssl ≠ 0#32
          · rw [ite_eq_left (Or.inr (Or.inl hii))] at hrest; sym => fsteps
          · have hii0 : sslInInitVal ssl = 0#32 := Classical.byContradiction hii
            rw [hii0]
            by_cases hneg : reqType.slt 0#32 = true
            · rw [ite_eq_left (Or.inr (Or.inr (Or.inl hneg)))] at hrest; sym => fsteps
            · by_cases hgt1 : (1#32 : BitVec 32).slt reqType = true
              · rw [ite_eq_left (Or.inr (Or.inr (Or.inr hgt1)))] at hrest; sym => fsteps
              · rw [ite_eq_right (by
                  intro h; rcases h with h | h | h | h
                  · exact hm0 h
                  · exact hii h
                  · exact hneg h
                  · exact hgt1 h)] at hrest
                sym =>
                  fsteps; ftactic =>
                    rename_i m0 hm0'
                    have hm0'' : (Eq (({ ssl with rwstate := 0#32 }).At sslPtr) ⋆ R) m0 := by
                      framecalc using hm0'
                    refine wpRoInd_call_m hFlush
                      (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                        (hrest m0 hm0''))
                    rintro ⟨fl, ⟨⟩⟩ m1 h1; dsimp only at h1
                    by_cases hfl : fl.sle 0#32 = true
                    · rw [ite_eq_left hfl] at h1; sym => fsteps
                    · rw [ite_eq_right hfl] at h1; rcases h1 with ⟨ssl1, R1, hm1, hrest1⟩
                      sym =>
                        fstep; ftactic =>
                          refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hfl) fun _ => ?_
                          refine FC.Head.head_wpRoInd_stackalloc hm1
                            ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                          intro klenPtr segK _ hKL _ m2 hm2 done hdone
                          have haddr0 :
                              klenPtr + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) =
                              klenPtr := by simp
                          sym =>
                            fsteps_nogrp; ftactic =>
                              rename_i m3 hm3
                              have hm3' : (cell64 klenPtr 0#64 ⋆ Eq (ssl1.At sslPtr) ⋆ R1) m3 := by
                                dsimp only [BSSL_SSL.At]; framecalc using hm3
                              refine wpRoInd_call_m hSendKu
                                (hSendKuMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                                  (by dsimp only [vals, Arg.val]; rw [haddr0]
                                      exact hrest1 klenPtr m3 hm3'))
                              rintro ⟨rc, ⟨⟩⟩ m4 ⟨klen, ssl3, R3, hm4, hrest3⟩
                              dsimp only at hrest3
                              by_cases hrc : rc = 1#32
                              · subst hrc; rw [ite_eq_right (by simp)] at hrest3
                                have hm4' : (cell64
                                    (klenPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                      (8 : BitVec 64)) klen ⋆
                                    Eq (ssl3.toBytes.At sslPtr) ⋆ R3) m4 := by
                                  rw [haddr0]; exact hm4
                                by_cases hk0 : klen = 0#64
                                · subst hk0; rw [ite_eq_left rfl] at hrest3
                                  clear hm4
                                  sym =>
                                    fsteps; ftactic =>
                                      obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8 (cell64_to_region8
                                        (by rw [haddr0] at hm4'; dsimp only [BSSL_SSL.At]
                                            fperm hm4' : (cell64 klenPtr 0#64 ⋆
                                              (Eq (ssl3.At sslPtr) ⋆ R3)) m4))
                                      refine ⟨mRest, hUnw, ?_⟩
                                      sym => fsteps_nogrp; ftactic => exact hR
                                · rw [ite_eq_right hk0] at hrest3
                                  clear hm4
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                      rename_i m5 hm5
                                      let ssl4 := { ssl3 with
                                        write_buf_off := 0#64, write_buf_len := klen }
                                      have hm5' : (cell64 klenPtr klen ⋆
                                          Eq (ssl4.At sslPtr) ⋆ R3) m5 := by
                                        rw [haddr0] at hm5; dsimp only [ssl4, BSSL_SSL.At]
                                        framecalc using hm5
                                      refine wpRoInd_call_m hFlush
                                        (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                                          (hrest3 m5 hm5'))
                                      rintro ⟨fl2, ⟨⟩⟩ m6 ⟨R5, hm6, hQ⟩
                                      dsimp only at hQ
                                      obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8 hm6
                                      by_cases hfl2 : fl2.sle 0#32 = true
                                      · rw [ite_eq_left hfl2] at hQ
                                        sym => fsteps; ftactic =>
                                          refine ⟨mRest, hUnw, ?_⟩
                                          sym => fsteps_nogrp
                                      · rw [ite_eq_right hfl2] at hQ
                                        sym => fsteps; ftactic =>
                                          refine ⟨mRest, hUnw, ?_⟩
                                          sym => fsteps_nogrp
                              · rw [ite_eq_left hrc] at hrest3
                                by_cases hrn : rc.slt 0#32 = true
                                · rw [ite_eq_left hrn] at hrest3
                                  sym =>
                                    fsteps; ftactic =>
                                      rename_i m5 hm5
                                      let sslE := { ssl3 with err_code := 0#32 - rc }
                                      obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8 (cell64_to_region8
                                        (by dsimp only [sslE, BSSL_SSL.At]
                                            framecalc using hm5 :
                                              (cell64 klenPtr klen ⋆
                                                (Eq (sslE.At sslPtr) ⋆ R3)) m5))
                                      refine ⟨mRest, hUnw, ?_⟩
                                      sym => fsteps_nogrp; ftactic => exact hR
                                · rw [ite_eq_right hrn] at hrest3
                                  sym =>
                                    fsteps; ftactic =>
                                      rename_i m5 hm5
                                      let sslE := { ssl3 with err_code := 80#32 }
                                      obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8 (cell64_to_region8
                                        (by dsimp only [sslE, BSSL_SSL.At]
                                            framecalc using hm5 :
                                              (cell64 klenPtr klen ⋆
                                                (Eq (sslE.At sslPtr) ⋆ R3)) m5))
                                      refine ⟨mRest, hUnw, ?_⟩
                                      sym => fsteps_nogrp; ftactic => exact hR

#assert_std3 bssl_ssl_key_update_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
