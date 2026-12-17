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
# FrameCalc V2.9 WP Proof of `ssl_abort_with_alert`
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

private theorem bv8_zext32_eq_2_iff_ab (b : BitVec 8) :
    (BitVec.setWidth 32 b = 2#32) ↔ (b = 2#8) := by revert b; decide

private theorem unwind_slot8_ab {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 8 ⋆ R) m) : ∃ mRest, (Eq mRest ⋆ region p 8) m ∧ R mRest := by
  have hc : (R ⋆ region p 8) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem cell64_to_reg8_ab {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hx => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩) h

set_option maxHeartbeats 400000 in
/-- WP soundness proof for `ssl_abort_with_alert` against `sslAbortWithAlertSpec`. -/
public theorem ssl_abort_with_alert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32]}
    {flushSpec : Spec [i64] [i32]}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit_cap" failEmitSpec)
    (hFailEmitMono : failEmitSpec.Mono)
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec)
    (hFlushMono : flushSpec.Mono) :
    ∀ xs m Q X, sslAbortWithAlertSpec failEmitSpec flushSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_abort_with_alert_body xs m Q X := by
  rintro ⟨sslPtr, alert, allowPlain, ⟨⟩⟩ m Q X ⟨ssl, R, hm, hrest⟩
  dsimp only [Func.wpRoInd, ssl_abort_with_alert_body]
  refine FC.Head.head_wpRoInd_stackalloc hm ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
  intro alenPtr segA _ hAL _ m0 hm0 done hdone
  have haddr0 : alenPtr + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) =
      alenPtr := by simp
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m1 hm1
      have hm1' : (cell64 alenPtr 0#64 ⋆ Eq (ssl.At sslPtr) ⋆ R) m1 := by
        dsimp only [BSSL_SSL.At]; framecalc using hm1
      refine wpRoInd_call_m hFailEmit
        (hFailEmitMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
          (by dsimp only [vals, Arg.val]; rw [haddr0]
              exact hrest alenPtr m1 hm1'))
      rintro ⟨_, ⟨⟩⟩ m2 ⟨alen, ssl1, R1, hm2, hrest1⟩
      dsimp only at hrest1
      refine FC.Head.wpRoInd_join_group (ts := [])
        (fun () mj =>
          let ssl1' :=
            if ssl1.mode_set = 2#8 then
              { ssl1 with srv := { ssl1.srv with srv_state := 255#32 } }
            else ssl1
          (cell64 alenPtr alen ⋆ Eq (ssl1'.toBytes.At sslPtr) ⋆ R1) mj) ?_ ?_
      · rintro _ ⟨⟩ mj hmj
        refine FC.Head.wpRoInd_join_group (ts := [])
          (fun () mf =>
            ∃ (sslf : BSSL_SSL) (Rf : Mem 64 → Prop),
              (region alenPtr 8 ⋆ Eq (sslf.At sslPtr) ⋆ Rf) mf ∧
              let sslEnd := { sslf with
                err_code := alert, read_shutdown := 2#8, write_shutdown := 2#8 }
              ∀ mEnd, (Eq (sslEnd.At sslPtr) ⋆ Rf) mEnd → Q (-1#32, ()) mEnd) ?_ ?_
        · rintro _ ⟨⟩ mf ⟨sslf, Rf, hmf, hQend⟩
          sym =>
            fsteps_nogrp; ftactic =>
              rename_i mEnd hmEnd
              let sslEnd := { sslf with
                err_code := alert, read_shutdown := 2#8, write_shutdown := 2#8 }
              obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_ab
                (by dsimp only [sslEnd, BSSL_SSL.At]
                    framecalc using hmEnd :
                      (region alenPtr 8 ⋆ (Eq (sslEnd.At sslPtr) ⋆ Rf)) mEnd)
              exact ⟨mRest, hUnw, hQend mRest hR⟩
        · intro Jf hJf
          have hmj' : (cell64 (alenPtr + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64))
              alen ⋆ Eq ((if ssl1.mode_set = 2#8 then
                { ssl1 with srv := { ssl1.srv with srv_state := 255#32 } } else ssl1).toBytes.At
                sslPtr) ⋆ R1) mj := by
            rw [haddr0]; exact hmj
          clear hmj
          by_cases ha0 : alen = 0#64
          · subst ha0; rw [ite_eq_left rfl] at hrest1
            sym => fsteps_nogrp; ftactic =>
              exact hrest1 mj (by rw [haddr0] at hmj'; exact hmj')
          · rw [ite_eq_right ha0] at hrest1
            sym =>
              fsteps_nogrp; ftactic =>
                rename_i m3 hm3
                let ssl1' :=
                  if ssl1.mode_set = 2#8 then
                    { ssl1 with srv := { ssl1.srv with srv_state := 255#32 } }
                  else ssl1
                let ssl2 := { ssl1' with write_buf_off := 0#64, write_buf_len := alen }
                have hm3' : (cell64 alenPtr alen ⋆ Eq (ssl2.At sslPtr) ⋆ R1) m3 := by
                  rw [haddr0] at hm3; dsimp only [ssl2, ssl1', BSSL_SSL.At]
                  framecalc using hm3
                refine wpRoInd_call_m hFlush
                  (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                    (hrest1 m3 hm3'))
                rintro ⟨_, ⟨⟩⟩ m4 h4; sym => fsteps_nogrp; ftactic => exact h4
      · intro Jm hJm
        by_cases hm2s : ssl1.mode_set = 2#8
        · have hm2s' : BitVec.setWidth 32 ssl1.mode_set = 2#32 :=
            (bv8_zext32_eq_2_iff_ab _).mpr hm2s
          sym => fsteps_nogrp; ftactic =>
            rename_i m3 hm3; rw [ite_eq_left hm2s]; framecalc using hm3
        · have hm2s' : BitVec.setWidth 32 ssl1.mode_set ≠ 2#32 :=
            fun h => hm2s ((bv8_zext32_eq_2_iff_ab _).mp h)
          sym => fsteps_nogrp; ftactic =>
            rw [ite_eq_right hm2s]; exact hm2

#assert_std3 ssl_abort_with_alert_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
