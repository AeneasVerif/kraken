/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_ssl_peek` (Non-Consuming Plaintext Peek)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_ssl_peek` against `bsslSslPeekDirectSpec`:
rejects null `ssl` or positive `num` with null `buf`, delegates to `ssl_read_impl`, and copies
`min num avail` bytes into `buf` without modifying `ssl.app_buf_off` or `ssl.app_buf_len`. -/
public theorem bssl_ssl_peek_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {readImplSpec : Spec [i64] [i32]}
    (hReadImpl : Γ.Has "ssl_read_impl" readImplSpec)
    (hReadImplMono : readImplSpec.Mono)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, bsslSslPeekDirectSpec readImplSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_peek_body xs m Q X := by
  rintro ⟨sslPtr, bufPtr, num, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_peek_body, bsslSslPeekDirectSpec] at hpre ⊢
  by_cases hbad : sslPtr = 0#64 ∨ ((0#32 : BitVec 32).slt num = true ∧ bufPtr = 0#64)
  · rw [ite_eq_left hbad] at hpre
    sym =>
      fsteps
      all_goals ftactic =>
        exfalso; rcases hbad with h | ⟨hpos, h0⟩
        · exact ‹¬sslPtr = 0#64› h
        · first | exact ‹¬bufPtr = 0#64› h0 | contradiction
  · rw [ite_eq_right hbad] at hpre
    have hsNe : sslPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hnb : ¬ ((0#32 : BitVec 32).slt num = true ∧ bufPtr = 0#64) := fun h => hbad (Or.inr h)
    by_cases hnumLe : num.sle 0#32 = true
    · have hnotPos : (0#32 : BitVec 32).slt num = false := by
        simp only [BitVec.sle, BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at hnumLe ⊢
        omega
      sym =>
        fsteps; ftactic =>
          refine wpRoInd_call_m hReadImpl
            (hReadImplMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hpre)
          rintro ⟨rc, ⟨⟩⟩ m1 h1
          by_cases hrcLe : rc.sle 0#32 = true
          · rw [ite_eq_left hrcLe] at h1; sym => fsteps
          · rw [ite_eq_right hrcLe, ite_eq_left hnumLe] at h1; sym => fsteps
    · have ⟨hnumPos, hnumLt31⟩ := bv32_sle0_false_pos (Bool.eq_false_iff.mpr hnumLe)
      have hpos : (0#32 : BitVec 32).slt num = true := by
        simp only [BitVec.slt, decide_eq_true_eq, BitVec.sle, decide_eq_true_eq] at hnumLe ⊢
        omega
      have hbNe : bufPtr ≠ 0#64 := fun h => hnb ⟨hpos, h⟩
      sym =>
        fsteps; ftactic =>
          refine wpRoInd_call_m hReadImpl
            (hReadImplMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hpre)
          rintro ⟨rc, ⟨⟩⟩ m1 h1
          by_cases hrcLe : rc.sle 0#32 = true
          · rw [ite_eq_left hrcLe] at h1; sym => fsteps
          · rw [ite_eq_right hrcLe, ite_eq_right hnumLe] at h1
            rcases h1 with ⟨ssl, appBs, R, hoffLe, hlenLe, hmax, hm1, hQ⟩
            have hsext : BitVec.signExtend 64 num = BitVec.ofNat 64 num.toNat :=
              bv32_sext64_pos hnumLt31
            let avail := ssl.app_buf_len.toNat - ssl.app_buf_off.toNat
            let take := min num.toNat avail
            let slice := (appBs.drop ssl.app_buf_off.toNat).take take
            have hsliceL : slice.length = take := by
              dsimp only [slice, take, avail]; rw [List.length_take, List.length_drop]; omega
            have hsub : (ssl.app_buf_len - ssl.app_buf_off).toNat = avail := by
              dsimp only [avail]
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hoffLe)]
            have hwant : (BitVec.signExtend 64 num).toNat = num.toNat := by
              rw [hsext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hRdSlice : ∀ mr, (Eq (ssl.At sslPtr) ⋆ Eq (appBs.At ssl.app_buf) ⋆ R) mr →
                ∃ R', (Eq (slice.At (ssl.app_buf + ssl.app_buf_off)) ⋆ R') mr := by
              intro mr hmr
              have hsp1 := Mem.At_append_sep (appBs.take ssl.app_buf_off.toNat)
                (appBs.drop ssl.app_buf_off.toNat) ssl.app_buf (by simp; omega)
              have htk1L : (appBs.take ssl.app_buf_off.toNat).length = ssl.app_buf_off.toNat :=
                List.length_take_of_le (by omega)
              rw [htk1L, List.take_append_drop,
                show BitVec.ofNat 64 ssl.app_buf_off.toNat = ssl.app_buf_off by simp] at hsp1
              have hsp2 := Mem.At_append_sep slice ((appBs.drop ssl.app_buf_off.toNat).drop take)
                (ssl.app_buf + ssl.app_buf_off) (by simp [slice, take, avail]; omega)
              rw [List.take_append_drop] at hsp2
              rw [hsp1, hsp2] at hmr
              exact ⟨_, by fperm hmr⟩
            by_cases hlt : num.toNat < avail
            · have htakeEq : take = num.toNat := Nat.min_eq_left (by omega)
              have hsextEq : BitVec.setWidth 32 (BitVec.signExtend 64 num) =
                  BitVec.ofNat 32 take := by
                rw [htakeEq, hsext]; exact bv64_trunc32_ofNat (by omega)
              sym =>
                fsteps; ftactic =>
                  refine wpRoInd_call_m hMemcpy ?_
                  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                  refine Or.inr (Or.inr ⟨slice,
                    Eq (ssl.At sslPtr) ⋆ Eq (appBs.At ssl.app_buf) ⋆ R,
                    by rw [hsliceL, hwant, htakeEq],
                    by rw [hwant, ← htakeEq]; fperm hm1,
                    Or.inl hRdSlice, fun m2 hm2 => ?_⟩)
                  sym => fsteps_nogrp; ftactic =>
                    rw [hsextEq]; exact hQ m2 (by fperm hm2)
            · have htakeEq : take = avail := Nat.min_eq_right (by omega)
              have hsubBv : ssl.app_buf_len - ssl.app_buf_off = BitVec.ofNat 64 take := by
                apply BitVec.eq_of_toNat_eq
                rw [hsub, htakeEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have htrunc : BitVec.setWidth 32 (ssl.app_buf_len - ssl.app_buf_off) =
                  BitVec.ofNat 32 take := by
                rw [hsubBv]; exact bv64_trunc32_ofNat (by omega)
              sym =>
                fsteps; ftactic =>
                  refine wpRoInd_call_m hMemcpy ?_
                  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                  refine Or.inr (Or.inr ⟨slice,
                    Eq (ssl.At sslPtr) ⋆ Eq (appBs.At ssl.app_buf) ⋆ R,
                    by rw [hsliceL, hsub, htakeEq],
                    by rw [hsub, ← htakeEq]; fperm hm1,
                    Or.inl hRdSlice, fun m2 hm2 => ?_⟩)
                  sym => fsteps_nogrp; ftactic =>
                    rw [htrunc]; exact hQ m2 (by fperm hm2)

#assert_std3 bssl_ssl_peek_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
