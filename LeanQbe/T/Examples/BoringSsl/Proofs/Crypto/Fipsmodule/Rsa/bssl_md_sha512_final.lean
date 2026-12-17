/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Sha512Bridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_md_sha512_final`

Proves `bssl_md_sha512_final_wp` against `bsslMdSha512FinalSpec` by composing
`sha512_init_k`, `SHA512_Final`, and `bssl_memzero_u8` over stack `kbuf[80]` and `wbuf[16]`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Ctx
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

/-- FrameCalc V2.9 WP proof for `bssl_md_sha512_final`. -/
public theorem bssl_md_sha512_final_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hFin : Γ.Has "SHA512_Final" sha512CtxFinal208Spec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslMdSha512FinalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_md_sha512_final_body xs m Q X := by
  rintro ⟨out64, rawCtx, ⟨⟩⟩ m Q X ⟨acc, R, h96, hm, hQ⟩
  rw [bsslSha512CtxMem_eq_ctx208 acc rawCtx h96] at hm
  dsimp only [Func.wpRoInd, bssl_md_sha512_final_body]
  sym => fsteps_nogrp; tactic =>
    rename_i kptr kbs _ hkL _ m1 hm1 _ _
    refine wpRoInd_zero_init_loop (by decide) hkL (by fperm (sep_eq_m_elim hm hm1))
      fun m2 hm2 _ => ?_
    have hm2r := eq_At_to_region_sep (bs := List.replicate 640 0) (n := 640)
      (List.length_replicate ..) hm2; clear hm2
    sym => fstep; tactic =>
      rename_i wptr wbs _ hwL _ m3 hm3 _ _
      have hm3' : (bytes wptr wbs ⋆ (region kptr 640 ⋆
          region out64 64 ⋆ Sha512Ctx208Mem (sha512CtxStateOfAcc acc) rawCtx ⋆ R)) m3 := by
        have h := sep_eq_m_elim hm2r hm3; rw [bytes_eq_eq_At]; fperm h
      clear hm3
      sym => fsteps_nogrp; tactic =>
        rename_i m_cur pk16 _ _ hm_w
        have hm_w' : (region kptr 640 ⋆ (region wptr 128 ⋆
            region out64 64 ⋆ Sha512Ctx208Mem (sha512CtxStateOfAcc acc) rawCtx ⋆ R)) m_cur := by
          rw [bytes_eq_eq_At] at hm_w
          have hw := eq_At_to_region_sep (p := wptr) (bs := pk16) (n := 128) (by omega)
            (by fperm hm_w)
          fperm hw
        have h0m : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
        refine wpRoInd_call_m (hint := .auto) hInitK ⟨_, by
          dsimp only [Arg.val, lift2]; rw [h0m, BitVec.add_zero]; exact hm_w', fun m4 hm4 => ?_⟩
        dsimp only [Arg.val, lift2] at hm4
        rw [h0m, BitVec.add_zero] at hm4
        have hnumLt : ¬ (128 ≤ (sha512CtxStateOfAcc acc).num.toNat) := by
          rw [sha512CtxStateOfAcc_num_toNat]; exact Nat.not_le.mpr (Nat.mod_lt _ (by decide))
        have hmdOk : ¬ ((sha512CtxStateOfAcc acc).mdLen.toNat ≠ 48 ∧
            (sha512CtxStateOfAcc acc).mdLen.toNat ≠ 64) := by
          intro h; exact h.2 rfl
        have hnumEq : (sha512CtxStateOfAcc acc).num.toNat =
            (sha512CtxStateOfAcc acc).p.length := by
          rw [sha512CtxStateOfAcc_num_toNat, sha512CtxStateOfAcc_p_length]
        have hpLt : (sha512CtxStateOfAcc acc).p.length < 128 := by
          rw [sha512CtxStateOfAcc_p_length]; exact Nat.mod_lt _ (by decide)
        refine wpRoInd_call_m (hint := .auto) hFin ⟨sha512CtxStateOfAcc acc, R, ?_⟩
        dsimp only [Arg.val, lift2]
        rw [h0m, BitVec.add_zero, BitVec.add_zero, ite_eq_right hnumLt, ite_eq_right hmdOk]
        refine ⟨hnumEq, hpLt, by fperm hm4, fun m5 hm5 => ?_⟩
        rw [sha512CtxStateOfAcc_final acc h96, bytes_eq_eq_At, bytes_eq_eq_At] at hm5
        obtain ⟨kbs', hkL', hm5k⟩ := sep_array64_to_eq_At
          (by rw [Sha512.k512Words_length]; decide) (by fperm hm5 :
            (array64 kptr Sha512.k512Words ⋆ (Eq ((Sha512.Spec.sha512 acc).At out64) ⋆
              Eq ((List.replicate 208 0).At rawCtx) ⋆ region wptr 128 ⋆ R)) m5)
        rw [Sha512.k512Words_length] at hkL'
        have hm5r := eq_At_to_region_sep (p := kptr) (n := 640) hkL' hm5k
        sym => fsteps_nogrp; tactic =>
          refine wpRoInd_call_m (hint := .auto) hZero ⟨_, by
            dsimp only [Arg.val, lift2]; rw [h0m, BitVec.add_zero]; exact hm5r, fun m6 hm6 => ?_⟩
          dsimp only [Arg.val, lift2] at hm6
          rw [h0m, BitVec.add_zero, show (640 : BitVec 64).toNat = 640 from rfl] at hm6
          sym => fsteps_nogrp; tactic =>
            refine wpRoInd_call_m (hint := .auto) hZero ⟨_, by
              dsimp only [Arg.val, lift2]; rw [h0m, BitVec.add_zero]; fperm hm6, fun m7 hm7 => ?_⟩
            dsimp only [Arg.val, lift2] at hm7
            rw [h0m, BitVec.add_zero, show (128 : BitVec 64).toNat = 128 from rfl] at hm7
            have hrK := eq_At_to_region_sep (p := kptr) (bs := List.replicate 640 0) (n := 640)
              (List.length_replicate ..) (by fperm (eq_At_to_region_sep (p := wptr)
                (bs := List.replicate 128 0) (n := 128) (List.length_replicate ..) (by fperm hm7)))
            obtain ⟨m8, hm8s, hm8p⟩ := sep_region_reclaim_l (p := wptr) (sz := 128) (by fperm hrK)
            obtain ⟨m9, hm9s, hm9p⟩ := sep_region_reclaim_l (p := kptr) (sz := 640) (by fperm hm8p)
            sym => fsteps_nogrp; tactic =>
              refine ⟨m8, hm8s, by sym => fsteps_nogrp; tactic =>
                exact ⟨m9, hm9s, by sym => fsteps_nogrp; tactic => fperm hm9p⟩⟩

#assert_std3 bssl_md_sha512_final_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
