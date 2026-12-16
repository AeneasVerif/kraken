/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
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
# WP Soundness Proof for `bssl_aead_ctx_cleanup` (`Proofs.Ssl.SslAeadCtx.bssl_aead_ctx_cleanup`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

/-- `ro`-aware WP proof for `bssl_aead_ctx_cleanup(actx)` against `bsslAeadCtxCleanupSpec ro`:
dispatches `.callInd aead->cleanup` when `actx->ctx.aead != nullptr ∧ cleanup != nullptr`, then
zeroes every sensitive field to `zeroSslAeadCtx actx.ctx._pad0`. -/
public theorem bssl_aead_ctx_cleanup_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZeroCtx : Γ.Has "rec_zero_aead_ctx" recZeroAeadCtxSpec)
    (hClean : EvpAeadCleanupDispatch ro Ψ) :
    ∀ xs m Q X, bsslAeadCtxCleanupSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_ctx_cleanup_body xs m Q X := by
  rintro ⟨actxPtr, ⟨⟩⟩ m Q X ⟨actx, R, hm, hroOpt, hQ⟩
  dsimp only [Func.wpRoInd, bssl_aead_ctx_cleanup_body]
  refine FC.Head.wpRoInd_join_group
    (fun () ml => ∃ a1 : SSL_AEAD_CTX, a1.ctx._pad0 = actx.ctx._pad0 ∧
      (Eq (a1.At actxPtr) ⋆ R) ml)
    (by
      rintro _ ⟨⟩ ml ⟨a1, hpad, hml⟩
      sym =>
        fcall! hZeroCtx
        fsteps_nogrp
        ftactic => rw [hpad] at hm; exact hm)
    (fun J hJ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hne : actx.ctx.aead ≠ 0#64 := by simpa using hc
            obtain ⟨hdisj, aead, R_ro, hro⟩ := hroOpt hne
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hclNe : aead.cleanup ≠ 0#64 := by simpa using hc
                  have hInd := hClean actx.ctx.aead aead R_ro hro hclNe
                  sym =>
                    fsteps_nogrp
                    fcall_ind! hInd
                    ftactic =>
                      simp only [sext0_mul8_add, show (24 : Nat) + 560 = 584 from rfl,
                        replicate_8n_eq_c0Arr_u64 70, SSL_AEAD_CTX.set_ctx_state_toBytes] at hm
                    fsteps_nogrp
                    ftactic => exact ⟨actx.set_ctx_state (zeroArrU64 70), rfl, hm⟩
              · ftactic => exact ⟨actx, rfl, hm⟩
        · ftactic => exact ⟨actx, rfl, hm⟩)

#assert_std3 bssl_aead_ctx_cleanup_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
