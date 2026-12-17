/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Sha512Bridge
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
# FrameCalc V2.9 WP Proof of `bssl_md_sha512_init`

Proves `bssl_md_sha512_init_wp` against `bsslMdSha512InitSpec` by calling `SHA512_Init`
(`Sha512.Ctx.sha512CtxInitSpec`) and bridging via `bsslSha512CtxMem_eq_ctx208`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Sha512.Ctx
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

/-- FrameCalc V2.9 WP proof for `bssl_md_sha512_init`. -/
public theorem bssl_md_sha512_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "SHA512_Init" sha512CtxInitSpec) :
    ∀ xs m Q X, bsslMdSha512InitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_md_sha512_init_body xs m Q X := by
  rintro ⟨rawCtx, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpRoInd, bssl_md_sha512_init_body]
  refine wpRoInd_call_m hInit ⟨R, hm, fun m1 hm1 => ?_⟩
  dsimp only [Arg.val] at hm1
  rw [← sha512CtxStateOfAcc_nil, ← bsslSha512CtxMem_eq_ctx208 [] rawCtx (by decide)] at hm1
  sym => fsteps_nogrp; tactic => exact hm1

#assert_std3 bssl_md_sha512_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
