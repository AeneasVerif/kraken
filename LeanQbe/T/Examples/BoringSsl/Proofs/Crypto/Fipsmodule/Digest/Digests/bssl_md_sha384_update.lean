/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtxProofs
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.Basic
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
# FrameCalc WP Proof of `bssl_md_sha384_update`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_md_sha384_update` against `bsslMdSha384UpdateSpec`. -/
public theorem bssl_md_sha384_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha512_init_k" Sha384.sha512InitKSpec)
    (hUpd : Γ.Has "bssl_sha384_update" Sha384.bsslSha384UpdateSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslMdSha384UpdateSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_md_sha384_update_body xs m Q X := by
  rintro ⟨rawCtx, dataPtr, len, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_md_sha384_update_body, bsslMdSha384UpdateSpec] at hspec ⊢
  by_cases h0 : len = 0#64
  · subst h0; rw [ite_eq_left rfl] at hspec
    sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hspec
    rcases hspec with ⟨acc, dataBs, R, hdl, h96, hm, hread, hQ⟩
    obtain ⟨m_rest, hm_ext, hrepack⟩ := digest_frame_ram_extract hm hread
    rw [bsslSha384CtxMem_eq_sha384] at hm_ext
    have hdata : dataBs.length < 2 ^ 64 := hdl ▸ len.isLt
    sym => fsteps_nogrp; tactic =>
      rename_i kptr kbs _ hkL _ m1 hm1 _ _
      refine wpRoInd_zero_init_loop (by decide) hkL (by fperm (sep_eq_m_elim hm_ext hm1))
        fun m2 hm2 _ => ?_
      have hm2r := eq_At_to_region_sep (bs := List.replicate 640 0) (n := 640)
        (List.length_replicate ..) hm2; clear hm2
      sym => fstep; tactic =>
        rename_i wptr wbs _ hwL _ m3 hm3 _ _
        have hm3' : (bytes wptr wbs ⋆ (region kptr 640 ⋆
            Sha384.BsslSha384CtxMem acc rawCtx ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest)) m3 := by
          have h := sep_eq_m_elim hm2r hm3; rw [bytes_eq_eq_At]; fperm h
        clear hm3
        sym => fsteps_nogrp; tactic =>
          rename_i m_cur pk16 _ _ hm_w
          have hm_w' : (region kptr 640 ⋆ (region wptr 128 ⋆
              Sha384.BsslSha384CtxMem acc rawCtx ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest)) m_cur := by
            rw [bytes_eq_eq_At] at hm_w
            have hw := eq_At_to_region_sep (p := wptr) (bs := pk16) (n := 128) (by omega)
              (by fperm hm_w)
            fperm hw
          refine wpRoInd_call_m hInitK ⟨_, hm_w', fun m4 hm4 => ?_⟩
          dsimp only [Arg.val] at hm4
          refine wpRoInd_call_m hUpd ⟨acc, Eq m_rest, by omega, ?_⟩
          simp only [Arg.val, h0, ↓reduceIte, show acc.length + len.toNat < 2 ^ 96 by omega]
          refine ⟨dataBs, by omega, by omega, by rw [bytes_eq_eq_At]; fperm hm4,
            fun m5 hm5 => ?_⟩
          rw [bytes_eq_eq_At, ← hdl, List.take_length] at hm5
          refine sha384_zero2_wp hZero (by fperm hm5) fun _ m8 m9 hm8s hm9s hm9p => by
            sym => fsteps_nogrp; tactic =>
              refine ⟨m8, hm8s, by sym => fsteps_nogrp; tactic =>
                exact ⟨m9, hm9s, by
                  sym => fsteps_nogrp; tactic =>
                    rw [← bsslSha384CtxMem_eq_sha384] at hm9p
                    exact hrepack (BsslSha384CtxMem (acc ++ dataBs) rawCtx) m9 (by fperm hm9p)⟩⟩

#assert_std3 bssl_md_sha384_update_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
