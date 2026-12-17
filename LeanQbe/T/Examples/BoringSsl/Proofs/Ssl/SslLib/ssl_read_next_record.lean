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
# FrameCalc V2.9 WP Proof of `ssl_read_next_record`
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

private theorem zext64_u16_ofNat {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

/-- WP soundness proof for `ssl_read_next_record` against `sslReadNextRecordSpec`. -/
public theorem ssl_read_next_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {fillSpec : Spec [i64, i64] [i32]}
    {abortSpec : Spec [i64, i32, i8] [i32]}
    (hFill : Γ.Has "ssl_fill_read_buf" fillSpec)
    (hFillMono : fillSpec.Mono)
    (hU16 : Γ.Has "sl_u16" (slU16Spec ro))
    (hAbort : Γ.Has "ssl_abort_with_alert" abortSpec)
    (hAbortMono : abortSpec.Mono) :
    ∀ xs m Q X, sslReadNextRecordSpec ro fillSpec abortSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_read_next_record_body xs m Q X := by
  rintro ⟨sslPtr, allowPlain, outRlenPtr, ⟨⟩⟩ m Q X ⟨oldLen, R0, hm0, hrest⟩
  dsimp only [Func.wpRoInd, ssl_read_next_record_body]
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m0 hm0'
      refine wpRoInd_call_m hFill
        (hFillMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) (hrest m0 (by fperm hm0')))
      rintro ⟨hr, ⟨⟩⟩ m1 h1; dsimp only at h1
      by_cases hhr : hr.sle 0#32 = true
      · rw [ite_eq_left hhr] at h1; sym => fsteps
      · rw [ite_eq_right hhr] at h1; rcases h1 with ⟨ssl, b0, b1, R1, hm1, hRd, hrest1⟩
        sym =>
          fsteps; ftactic =>
            refine wpRoInd_call_m hU16 ⟨b0, b1, hRd, ?_⟩
            have hlt16 : b0.toNat * 256 + b1.toNat < 2 ^ 16 := by
              have := UInt8.toNat_lt b0; have := UInt8.toNat_lt b1; omega
            have hz : BitVec.setWidth 64 (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat)) =
                BitVec.ofNat 64 (b0.toNat * 256 + b1.toNat) := zext64_u16_ofNat hlt16
            by_cases hovf : 16704 < b0.toNat * 256 + b1.toNat
            · rw [ite_eq_left hovf] at hrest1
              sym =>
                fsteps; ftactic =>
                  exact FC.Head.head_wpRoInd_call_ret rfl rfl
                    (hAbort _ m1 Q X (hAbortMono _ _ _ _ _ _ (fun _ _ h => h)
                      (fun _ _ _ _ hf => False.elim hf) hrest1))
            · rw [ite_eq_right hovf] at hrest1
              sym =>
                fsteps; ftactic =>
                  refine wpRoInd_call_m hFill
                    (hFillMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) (by
                      rw [hz]; exact hrest1))
                  rintro ⟨br, ⟨⟩⟩ m2 h2; dsimp only at h2
                  by_cases hbr : br.sle 0#32 = true
                  · rw [ite_eq_left hbr] at h2; sym => fsteps
                  · rw [ite_eq_right hbr] at h2; rcases h2 with ⟨curOut, R2, hm2, hQ⟩
                    sym => fsteps; ftactic =>
                      rename_i m3 hm3; rw [hz] at hm3; fperm hm3

#assert_std3 ssl_read_next_record_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
