/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
import LeanQbe.T.Logic.MemLemmas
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
# WP Soundness Proof for `rec_zero_aead_ctx` (`Proofs.Ssl.SslAeadCtx.rec_zero_aead_ctx`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

/-- Functional WP proof for `rec_zero_aead_ctx(actx)` against `recZeroAeadCtxSpec`: zeroes every
active field of `SSL_AEAD_CTX` (`608` B) while preserving unreachable padding `actx.ctx._pad0`. -/
public theorem rec_zero_aead_ctx_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, recZeroAeadCtxSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ rec_zero_aead_ctx_body xs m Q X := by
  rintro ⟨actxPtr, ⟨⟩⟩ m Q X ⟨actx, R, hm, hQ⟩
  dsimp only [Func.wpRoInd, rec_zero_aead_ctx_body]
  sym =>
    fsteps_nogrp
    fcall! hZero
    ftactic =>
      simp only [sext0_mul8_add, show (560 : BitVec 64).toNat = 560 from rfl,
        show (24 : Nat) + 560 = 584 from rfl, replicate_8n_eq_c0Arr_u64 70,
        SSL_AEAD_CTX.set_ctx_state_toBytes] at hm
    fsteps_nogrp
    fcall! hZero
    ftactic =>
      simp only [sext0_add, show (12 : BitVec 64).toNat = 12 from rfl,
        show (592 : Nat) + 12 = 604 from rfl, replicate_n_eq_c0Arr_u8 12,
        SSL_AEAD_CTX.set_fixed_nonce_toBytes] at hm
    fsteps_nogrp
    fframe

#assert_std3 rec_zero_aead_ctx_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
