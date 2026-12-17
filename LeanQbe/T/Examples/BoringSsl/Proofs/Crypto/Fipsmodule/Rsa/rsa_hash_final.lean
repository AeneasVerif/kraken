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
# FrameCalc V2.9 WP Proof of `rsa_hash_final`

Proves `rsa_hash_final_wp` against `rsaHashFinalSpec`: dispatches `0`/`1`/`2` to
`bssl_md_sha{256,384,512}_final`, writing `rsaHashDigest alg acc` and restoring `region ctx208 208`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

/-- FrameCalc V2.9 WP proof for `rsa_hash_final`. -/
public theorem rsa_hash_final_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (h256 : Γ.Has "bssl_md_sha256_final" bsslMdSha256FinalSpec)
    (h384 : Γ.Has "bssl_md_sha384_final" bsslMdSha384FinalSpec)
    (h512 : Γ.Has "bssl_md_sha512_final" bsslMdSha512FinalSpec) :
    ∀ a m Q X, rsaHashFinalSpec a m Q X →
      Func.wpRoInd ro Γ Ψ rsa_hash_final_body a m Q X := by
  rintro ⟨hid, outPtr, ctx208, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd rsa_hash_final_body
  dsimp only [rsaHashFinalSpec] at hspec
  by_cases h0 : hid = 0#32
  · subst h0
    obtain ⟨acc, R, hmax, hm, hQ⟩ := hspec
    dsimp only [RsaHashCtxMem, rsaHashMaxBytes, RsaHashAlg.digestLen] at hm hmax
    sym => fsteps_nogrp; tactic =>
      refine rsa_wpRoInd_call_has h256
        (fun _ m1 => (Eq ((Sha256.sha256Digest acc).At outPtr) ⋆
          Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At ctx208) ⋆
          region (ctx208 + 112#64) 96 ⋆ R) m1)
        ⟨acc, region (ctx208 + 112#64) 96 ⋆ R, by omega, by fperm hm, fun _ hm1 => by
          dsimp only [Arg.val] at hm1 ⊢; fperm hm1⟩
        fun _ m1 hm1 => by
          sym => fsteps_nogrp; tactic =>
            have hr1 := eq_At_to_region_sep (bs := List.replicate bsslSha256CtxBytes (0 : UInt8))
              (n := 112) List.length_replicate (by fperm hm1)
            have hr2 : (region ctx208 208 ⋆ Eq ((Sha256.sha256Digest acc).At outPtr) ⋆ R) m1 := by
              rw [show (208 : Nat) = 112 + 96 from rfl,
                region_split (a := ctx208) (n1 := 112) (n2 := 96) (by decide)]
              fperm hr1
            dsimp only [rsaHashDigest]; fperm hr2
  · by_cases h1 : hid = 1#32
    · subst h1
      obtain ⟨acc, R, hmax, hm, hQ⟩ := hspec
      dsimp only [RsaHashCtxMem, rsaHashMaxBytes, RsaHashAlg.digestLen] at hm hmax
      sym => fsteps_nogrp; tactic =>
        refine rsa_wpRoInd_call_has h384
          (fun _ m1 => (Eq ((Sha384.Spec.sha384 acc).At outPtr) ⋆
            Eq ((List.replicate bsslSha512CtxBytes (0 : UInt8)).At ctx208) ⋆ R) m1)
          ⟨acc, R, hmax, hm, fun _ hm1 => hm1⟩
          fun _ m1 hm1 => by
            sym => fsteps_nogrp; tactic =>
              have hr := eq_At_to_region_sep (bs := List.replicate bsslSha512CtxBytes (0 : UInt8))
                (n := 208) List.length_replicate (by fperm hm1)
              dsimp only [rsaHashDigest]; fperm hr
    · by_cases h2 : hid = 2#32
      · subst h2
        obtain ⟨acc, R, hmax, hm, hQ⟩ := hspec
        dsimp only [RsaHashCtxMem, rsaHashMaxBytes, RsaHashAlg.digestLen] at hm hmax
        sym => fsteps_nogrp; tactic =>
          refine rsa_wpRoInd_call_has h512
            (fun _ m1 => (Eq ((Sha512.Spec.sha512 acc).At outPtr) ⋆
              Eq ((List.replicate bsslSha512CtxBytes (0 : UInt8)).At ctx208) ⋆ R) m1)
            ⟨acc, R, hmax, hm, fun _ hm1 => hm1⟩
            fun _ m1 hm1 => by
              sym => fsteps_nogrp; tactic =>
                have hr := eq_At_to_region_sep (bs := List.replicate bsslSha512CtxBytes (0 : UInt8))
                  (n := 208) List.length_replicate (by fperm hm1)
                dsimp only [rsaHashDigest]; fperm hr
      · have hnone : RsaHashAlg.ofId? (UInt32.ofBitVec hid) = none := by
          unfold RsaHashAlg.ofId?
          split
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h0
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h1
          · exact absurd (congrArg UInt32.toBitVec ‹_›) h2
          · rfl
        rw [hnone] at hspec; dsimp only at hspec
        sym => fsteps_nogrp

#assert_std3 rsa_hash_final_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
