/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_ssl_read` (Arbitrary-Chunk Plaintext Consumption + Scrub)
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
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_ssl_read` against `bsslSslReadDirectSpec` (delegating to
`bssl_ssl_peek`, zeroing the consumed prefix of `ssl.app_buf`, and advancing/resetting
`app_buf_off`). -/
public theorem bssl_ssl_read_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {peekSpec : Spec [i64, i64, i32] [i32]}
    (hPeek : Γ.Has "bssl_ssl_peek" peekSpec)
    (hPeekMono : peekSpec.Mono)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslSslReadDirectSpec peekSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_read_body xs m Q X := by
  rintro ⟨sslPtr, bufPtr, num, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_read_body, bsslSslReadDirectSpec] at hpre ⊢
  refine wpRoInd_call_m hPeek
    (hPeekMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hpre)
  rintro ⟨rc, ⟨⟩⟩ m1 h1
  by_cases hle : rc.sle 0#32 = true
  · rw [ite_eq_left hle] at h1; sym => fsteps
  · rw [ite_eq_right hle] at h1
    rcases h1 with ⟨ssl, appBs, R, hfit, hlenLe, hmax, hm1, hQ⟩
    dsimp only at hfit
    have ⟨hpos, hlt31⟩ := bv32_sle0_false_pos (Bool.eq_false_iff.mpr hle)
    have hsext : BitVec.signExtend 64 rc = BitVec.ofNat 64 rc.toNat := bv32_sext64_pos hlt31
    have hsextNat : (BitVec.signExtend 64 rc).toNat = rc.toNat := by
      rw [hsext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsp1 := Mem.At_append_sep (appBs.take ssl.app_buf_off.toNat)
      (appBs.drop ssl.app_buf_off.toNat) ssl.app_buf (by simp; omega)
    have htk1L : (appBs.take ssl.app_buf_off.toNat).length = ssl.app_buf_off.toNat :=
      List.length_take_of_le (by omega)
    rw [htk1L, List.take_append_drop, show BitVec.ofNat 64 ssl.app_buf_off.toNat = ssl.app_buf_off
      by simp] at hsp1
    let tail0 := appBs.drop ssl.app_buf_off.toNat
    have hsp2 := Mem.At_append_sep (tail0.take rc.toNat)
      (tail0.drop rc.toNat) (ssl.app_buf + ssl.app_buf_off) (by simp [tail0]; omega)
    have htk2L : (tail0.take rc.toNat).length = rc.toNat :=
      List.length_take_of_le (by simp [tail0]; omega)
    rw [htk2L, List.take_append_drop] at hsp2
    let Rmz : Mem 64 → Prop :=
      Eq (ssl.At sslPtr) ⋆ Eq ((appBs.take ssl.app_buf_off.toNat).At ssl.app_buf) ⋆
      Eq ((tail0.drop rc.toNat).At (ssl.app_buf + ssl.app_buf_off + BitVec.ofNat 64 rc.toNat)) ⋆ R
    have hm1Mz : (region (ssl.app_buf + ssl.app_buf_off) rc.toNat ⋆ Rmz) m1 := by
      have h1a : (Eq ((tail0.take rc.toNat).At (ssl.app_buf + ssl.app_buf_off)) ⋆ Rmz) m1 := by
        dsimp only [Rmz] at hm1 hsp1 hsp2 ⊢
        rw [hsp1, hsp2] at hm1; fperm hm1
      exact sep_mono (fun _ (hx : _ = _) => ⟨tail0.take rc.toNat, htk2L, hx.symm⟩) h1a
    sym =>
      fsteps; ftactic =>
        refine wpRoInd_call_m hMemzero ?_
        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
        refine ⟨Rmz, by rw [hsextNat]; exact hm1Mz, fun m2 hm2 => ?_⟩
        rw [hsextNat] at hm2
        have hdropEq : tail0.drop rc.toNat = appBs.drop (ssl.app_buf_off.toNat + rc.toNat) := by
          dsimp only [tail0]; rw [List.drop_drop, Nat.add_comm]
        have hcomb2 := Mem.At_append_sep (List.replicate rc.toNat 0)
          (appBs.drop (ssl.app_buf_off.toNat + rc.toNat)) (ssl.app_buf + ssl.app_buf_off)
          (by simp; omega)
        rw [List.length_replicate] at hcomb2
        have hcomb1 := Mem.At_append_sep (appBs.take ssl.app_buf_off.toNat)
          (List.replicate rc.toNat 0 ++ appBs.drop (ssl.app_buf_off.toNat + rc.toNat)) ssl.app_buf
          (by simp [htk1L]; omega)
        rw [htk1L, show BitVec.ofNat 64 ssl.app_buf_off.toNat = ssl.app_buf_off by simp] at hcomb1
        let appBs' := appBs.take ssl.app_buf_off.toNat ++ List.replicate rc.toNat 0 ++
          appBs.drop (ssl.app_buf_off.toNat + rc.toNat)
        have hm2' : (Eq (ssl.At sslPtr) ⋆ Eq (appBs'.At ssl.app_buf) ⋆ R) m2 := by
          dsimp only [appBs', Rmz] at hm2 hcomb1 hcomb2 ⊢
          rw [hdropEq] at hm2
          rw [List.append_assoc, hcomb1, hcomb2]; fperm hm2
        let newOff := ssl.app_buf_off + BitVec.signExtend 64 rc
        by_cases hfull : ssl.app_buf_len.ule newOff = true
        · rw [ite_eq_left hfull] at hQ
          have hfullN : ssl.app_buf_len.toNat ≤ newOff.toNat := by simpa [BitVec.ule] using hfull
          sym => fsteps; ftactic =>
            rename_i m3 hm3; framecalc using hm3
        · rw [ite_eq_right hfull] at hQ
          have hltN : newOff.toNat < ssl.app_buf_len.toNat := by
            simp only [BitVec.ule, decide_eq_true_eq] at hfull; omega
          sym => fsteps; ftactic =>
            rename_i m3 hm3; framecalc using hm3

#assert_std3 bssl_ssl_read_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
