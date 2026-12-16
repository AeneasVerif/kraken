/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtxProofs
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.Basic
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
# FrameCalc WP Proof of `bssl_md_sha384_init`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_md_sha384_init` against `bsslMdSha384InitSpec`. -/
public theorem bssl_md_sha384_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_sha384_init" Sha384.bsslSha384InitSpec) :
    ∀ xs m Q X, bsslMdSha384InitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_md_sha384_init_body xs m Q X := by
  rintro ⟨rawCtx, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpRoInd, bssl_md_sha384_init_body]
  refine wpRoInd_call_m hInit ⟨R, hm, fun m1 hm1 => ?_⟩
  rw [← bsslSha384CtxMem_eq_sha384] at hm1
  sym => fsteps_nogrp; tactic => exact hm1

#assert_std3 bssl_md_sha384_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
