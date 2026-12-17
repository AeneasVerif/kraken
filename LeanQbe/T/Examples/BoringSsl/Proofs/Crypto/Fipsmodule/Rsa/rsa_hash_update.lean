/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `rsa_hash_update`

Proves `rsa_hash_update_wp` against `rsaHashUpdateSpec ro`: dispatches `0`/`1`/`2` to
`bssl_md_sha{256,384,512}_update`, advancing `RsaHashCtxMem alg acc ctx208`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open scoped LeanQbe.T.FC

private theorem frame_readable_extend {P R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (h : DigestFrameBytesReadable R p bs) :
    DigestFrameBytesReadable (P ⋆ R) p bs := by
  intro mr hmr
  rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, hP, hR⟩
  obtain ⟨R', h2⟩ := h m2 hR
  exact ⟨R' ⋆ Eq m1, by
    have h1 : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩
    fperm h1⟩

/-- FrameCalc V2.9 WP proof for `rsa_hash_update`. -/
public theorem rsa_hash_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (h256 : Γ.Has "bssl_md_sha256_update" (bsslMdSha256UpdateSpec ro))
    (h384 : Γ.Has "bssl_md_sha384_update" (bsslMdSha384UpdateSpec ro))
    (h512 : Γ.Has "bssl_md_sha512_update" (bsslMdSha512UpdateSpec ro)) :
    ∀ a m Q X, rsaHashUpdateSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ rsa_hash_update_body a m Q X := by
  rintro ⟨hid, ctx208, dataPtr, len, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd rsa_hash_update_body
  dsimp only [rsaHashUpdateSpec] at hspec
  by_cases h0 : hid = 0#32
  · subst h0
    have hof : RsaHashAlg.ofId? (UInt32.ofBitVec 0#32) = some .sha256 := rfl
    rw [hof] at hspec; dsimp only at hspec
    by_cases hl0 : len = 0#64
    · subst hl0; rw [ite_eq_left rfl] at hspec
      sym => fsteps_nogrp; tactic =>
        refine rsa_wpRoInd_call_has h256 (fun _ m1 => m1 = m)
          (by dsimp only [bsslMdSha256UpdateSpec, vals, Arg.val]; rw [ite_eq_left rfl])
          fun _ m1 hm1 => by subst hm1; sym => fsteps_nogrp
    · rw [ite_eq_right hl0] at hspec
      obtain ⟨acc, dataBs, R, hdl, hmax, hm, hread, hQ⟩ := hspec
      dsimp only [RsaHashCtxMem, rsaHashMaxBytes] at hm hmax
      sym => fsteps_nogrp; tactic =>
        refine rsa_wpRoInd_call_has h256
          (fun _ m1 => (BsslSha256CtxMem (acc ++ dataBs) ctx208 ⋆
            (region (ctx208 + 112#64) 96 ⋆ R)) m1)
          (by
            dsimp only [bsslMdSha256UpdateSpec, vals, Arg.val]; rw [ite_eq_right hl0]
            exact ⟨acc, dataBs, region (ctx208 + 112#64) 96 ⋆ R, hdl, by omega, by fperm hm,
              frame_readable_extend hread, fun _ hm1 => hm1⟩)
          fun _ m1 hm1 => by
            sym => fsteps_nogrp; tactic => dsimp only [RsaHashCtxMem]; fperm hm1
  · by_cases h1 : hid = 1#32
    · subst h1
      have hof : RsaHashAlg.ofId? (UInt32.ofBitVec 1#32) = some .sha384 := rfl
      rw [hof] at hspec; dsimp only at hspec
      by_cases hl0 : len = 0#64
      · subst hl0; rw [ite_eq_left rfl] at hspec
        sym => fsteps_nogrp; tactic =>
          refine rsa_wpRoInd_call_has h384 (fun _ m1 => m1 = m)
            (by dsimp only [bsslMdSha384UpdateSpec, vals, Arg.val]; rw [ite_eq_left rfl])
            fun _ m1 hm1 => by subst hm1; sym => fsteps_nogrp
      · rw [ite_eq_right hl0] at hspec
        obtain ⟨acc, dataBs, R, hdl, hmax, hm, hread, hQ⟩ := hspec
        dsimp only [RsaHashCtxMem, rsaHashMaxBytes] at hm hmax
        sym => fsteps_nogrp; tactic =>
          refine rsa_wpRoInd_call_has h384
            (fun _ m1 => (BsslSha384CtxMem (acc ++ dataBs) ctx208 ⋆ R) m1)
            (by
              dsimp only [bsslMdSha384UpdateSpec, vals, Arg.val]; rw [ite_eq_right hl0]
              exact ⟨acc, dataBs, R, hdl, hmax, hm, hread, fun _ hm1 => hm1⟩)
            fun _ m1 hm1 => by sym => fsteps_nogrp; tactic => exact hm1
    · by_cases h2 : hid = 2#32
      · subst h2
        have hof : RsaHashAlg.ofId? (UInt32.ofBitVec 2#32) = some .sha512 := rfl
        rw [hof] at hspec; dsimp only at hspec
        by_cases hl0 : len = 0#64
        · subst hl0; rw [ite_eq_left rfl] at hspec
          sym => fsteps_nogrp; tactic =>
            refine rsa_wpRoInd_call_has h512 (fun _ m1 => m1 = m)
              (by dsimp only [bsslMdSha512UpdateSpec, vals, Arg.val]; rw [ite_eq_left rfl])
              fun _ m1 hm1 => by subst hm1; sym => fsteps_nogrp
        · rw [ite_eq_right hl0] at hspec
          obtain ⟨acc, dataBs, R, hdl, hmax, hm, hread, hQ⟩ := hspec
          dsimp only [RsaHashCtxMem, rsaHashMaxBytes] at hm hmax
          sym => fsteps_nogrp; tactic =>
            refine rsa_wpRoInd_call_has h512
              (fun _ m1 => (BsslSha512CtxMem (acc ++ dataBs) ctx208 ⋆ R) m1)
              (by
                dsimp only [bsslMdSha512UpdateSpec, vals, Arg.val]; rw [ite_eq_right hl0]
                exact ⟨acc, dataBs, R, hdl, hmax, hm, hread, fun _ hm1 => hm1⟩)
              fun _ m1 hm1 => by sym => fsteps_nogrp; tactic => exact hm1
      · have hnone : RsaHashAlg.ofId? (UInt32.ofBitVec hid) = none := by
          unfold RsaHashAlg.ofId?
          split
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h0
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h1
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h2
          · rfl
        rw [hnone] at hspec; dsimp only at hspec
        sym => fsteps_nogrp

#assert_std3 rsa_hash_update_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
