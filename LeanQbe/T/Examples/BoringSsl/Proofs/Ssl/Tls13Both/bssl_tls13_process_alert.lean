/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_process_alert` (`Proofs.Ssl.Tls13Both`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem bv8_add1_trunc (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x + 1#32) = x + 1#8 := by bv_omega

set_option maxHeartbeats 400000 in
/-- Unified WP soundness proof of `bssl_tls13_process_alert` against
`bsslTls13ProcessAlertSpec ro`. -/
public theorem bssl_tls13_process_alert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hFail : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro)) :
    ∀ a m Q X, bsslTls13ProcessAlertSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_process_alert_body a m Q X := by
  rintro ⟨hsPtr, alertPtr, alertLen, outRecPtr, outRecLenPtr, allowPlain, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslTls13ProcessAlertSpec, withZeroOutLen] at hpre
  unfold Func.wpRoInd bssl_tls13_process_alert_body
  refine wpRoInd_join (ts := [])
    (fun () m1 =>
      if hsPtr = 0#64 ∨ alertPtr = 0#64 then Q (-80#32, ()) m1
      else if alertLen ≠ 2#64 then
        bsslTls13FailEmitSpec ro (hsPtr, 50#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X
      else
        ∃ level desc : UInt8, BytesReadable ro m1 alertPtr [level, desc] ∧
          if level = 1 then
            if desc = sslAdCloseNotify then Q (0#32, ()) m1
            else if desc ≠ sslAdUserCanceled then
              bsslTls13FailEmitSpec ro
                (hsPtr, 50#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X
            else
              ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
                (Eq (hs.At hsPtr) ⋆ R) m1 ∧
                let cnt' : BitVec 8 := hs.warning_alert_count + 1#8
                let hs1 := hs.set_warning_alert_count cnt'
                ∀ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 →
                  if 4 < cnt'.toNat then
                    bsslTls13FailEmitSpec ro
                      (hsPtr, 10#32, outRecPtr, outRecLenPtr, allowPlain, ()) m2 Q X
                  else Q (2#32, ()) m2
          else if level = 2 then
            ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
              (Eq (hs.At hsPtr) ⋆ R) m1 ∧
              let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
              let pad : BitVec 32 :=
                if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
              let hs1 := hs.set_peer_alert_received peerAd
              ∀ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 →
                bsslTls13FailClosedSpec ro (hsPtr, pad, ()) m2 (fun () m3 => Q (-pad, ()) m3) X
          else
            bsslTls13FailEmitSpec ro
              (hsPtr, 47#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X)
    (fun J hJ => ?_) (fun () m1 hK => ?_)
  · by_cases hol0 : outRecLenPtr = 0#64
    · rw [ite_eq_left hol0] at hpre
      sym => fsteps_nogrp; tactic => exact hpre
    · rw [ite_eq_right hol0] at hpre
      rcases hpre with ⟨R_l, hreg, hK⟩
      obtain ⟨v0, hc0⟩ := region_to_cell64 hreg
      clear hreg
      sym => fsteps_nogrp; tactic => exact hK _ (by framecalc)
  · by_cases hnull : hsPtr = 0#64 ∨ alertPtr = 0#64
    · rw [ite_eq_left hnull] at hK
      rcases hnull with rfl | rfl
      · sym => fsteps_nogrp
      · sym => fsteps_nogrp
    · rw [ite_eq_right hnull] at hK
      simp only [not_or] at hnull; obtain ⟨hhsNe, halNe⟩ := hnull
      by_cases hlen2 : alertLen ≠ 2#64
      · rw [ite_eq_left hlen2] at hK
        sym => fsteps_nogrp; ftactic =>
          exact wpRoInd_call_post hEmit hK fun r m' hr => hr
      · rw [ite_eq_right hlen2] at hK
        have hlenEq : alertLen = 2#64 := Classical.not_not.mp hlen2
        subst hlenEq
        rcases hK with ⟨level, desc, hbr, hcases⟩
        have hl0 := load_byte_of_bytesReadable hbr (off := 0) (by simp) (by simp)
        have hl1 := load_byte_of_bytesReadable hbr (off := 1) (by simp) (by simp)
        rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at hl0
        sym => fsteps_nogrp; ftactic =>
          refine ⟨level.toBitVec, by simpa [bv64_add_sext0] using hl0, ?_⟩
          sym => fsteps_nogrp; ftactic =>
            refine ⟨desc.toBitVec, by simpa [bv64_signExtend_one] using hl1, ?_⟩
            by_cases hlv1 : level = 1
            · rw [ite_eq_left hlv1] at hcases
              subst hlv1
              by_cases hcn : desc = sslAdCloseNotify
              · rw [ite_eq_left hcn] at hcases; subst hcn
                sym => fsteps_nogrp
              · rw [ite_eq_right hcn] at hcases
                have hcnBv : desc.toBitVec ≠ 0#8 := fun h => hcn (UInt8.eq_of_toBitVec_eq h)
                have hcn32 : BitVec.setWidth 32 desc.toBitVec ≠ 0#32 :=
                  (bv8_zext32_ne_zero _).mpr hcnBv
                by_cases huc : desc ≠ sslAdUserCanceled
                · rw [ite_eq_left huc] at hcases
                  have huc32 : BitVec.setWidth 32 desc.toBitVec ≠ 90#32 := by
                    intro h; apply huc; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    have := congrArg BitVec.toNat h
                    rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this
                  sym => fsteps_nogrp; ftactic =>
                    exact wpRoInd_call_post hEmit hcases fun r m' hr => hr
                · rw [ite_eq_right huc] at hcases
                  have hucEq : desc = sslAdUserCanceled := Classical.not_not.mp huc
                  subst hucEq
                  rcases hcases with ⟨hs, R, hm1, hcont⟩
                  have hadd : (hs.warning_alert_count + 1#8).toNat =
                      (hs.warning_alert_count.toNat + 1) % 256 := by
                    rw [BitVec.toNat_add]; rfl
                  have h4 : (4 : BitVec 32).toNat = 4 := rfl
                  by_cases hovf : 4 < (hs.warning_alert_count + 1#8).toNat
                  · sym => fsteps_nogrp; all_goals ftactic =>
                      first
                      | (rename_i m2 hm2
                         rw [bv8_add1_trunc] at hm2
                         have hcnt := hcont m2 hm2; rw [ite_eq_left hovf] at hcnt
                         exact wpRoInd_call_post hEmit hcnt fun r m' hr => hr)
                      | (exfalso; omega)
                  · sym => fsteps_nogrp; all_goals ftactic =>
                      first
                      | (exfalso; omega)
                      | (rename_i m2 hm2
                         rw [bv8_add1_trunc] at hm2
                         have hcnt := hcont m2 hm2; rw [ite_eq_right hovf] at hcnt
                         exact hcnt)
            · rw [ite_eq_right hlv1] at hcases
              have hlv1Bv : BitVec.setWidth 32 level.toBitVec ≠ 1#32 := by
                intro h; apply hlv1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                have := congrArg BitVec.toNat h
                rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this
              by_cases hlv2 : level = 2
              · rw [ite_eq_left hlv2] at hcases
                subst hlv2
                rcases hcases with ⟨hs, R, hm1, hcont⟩
                by_cases hd0 : desc = 0
                · subst hd0
                  simp only [not_true_eq_false, ↓reduceIte] at hcont
                  sym => fsteps_nogrp; ftactic =>
                    rename_i m2 hm2
                    refine wpRoInd_call_post hFail (hcont m2 hm2) fun () m3 h3 => ?_
                    dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
                      lift1, lift2, i32]
                    exact h3
                · simp only [hd0, not_false_eq_true, ↓reduceIte] at hcont
                  have hdBv : desc.toBitVec ≠ 0#8 := fun h => hd0 (UInt8.eq_of_toBitVec_eq h)
                  have hd32 : BitVec.setWidth 32 desc.toBitVec ≠ 0#32 :=
                    (bv8_zext32_ne_zero _).mpr hdBv
                  have hpadEq : BitVec.setWidth 32 desc.toBitVec = BitVec.ofNat 32 desc.toNat := by
                    apply BitVec.eq_of_toNat_eq
                    rw [bv_zext_toNat (by decide : 8 ≤ 32), BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt
                        (by have := desc.toBitVec.isLt; dsimp [UInt8.toNat] at *; omega)]
                    rfl
                  have hcont' : ∀ m2, (Eq ((hs.set_peer_alert_received desc.toBitVec).toBytes.At
                      hsPtr) ⋆ R) m2 →
                      bsslTls13FailClosedSpec ro (hsPtr, BitVec.setWidth 32 desc.toBitVec, ()) m2
                        (fun () m3 => Q (-BitVec.setWidth 32 desc.toBitVec, ()) m3) X := by
                    rwa [hpadEq]
                  sym => fsteps_nogrp; ftactic =>
                    rename_i m2 hm2
                    rw [show BitVec.setWidth 8 (BitVec.setWidth 32 desc.toBitVec) = desc.toBitVec
                      from by bv_omega] at hm2
                    refine wpRoInd_call_post hFail (hcont' m2 hm2) fun () m3 h3 => ?_
                    dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2,
                      i32]
                    exact h3
              · rw [ite_eq_right hlv2] at hcases
                have hlv2Bv : BitVec.setWidth 32 level.toBitVec ≠ 2#32 := by
                  intro h; apply hlv2; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  have := congrArg BitVec.toNat h
                  rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this
                sym => fsteps_nogrp; ftactic =>
                  exact wpRoInd_call_post hEmit hcases fun r m' hr => hr

#assert_std3 bssl_tls13_process_alert_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
