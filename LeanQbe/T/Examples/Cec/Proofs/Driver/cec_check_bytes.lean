/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_bytes
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_ctx
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_run_ctx
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_check_bytes` (`Proofs.Driver.cec_check_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common

/-- WP soundness proof for `cec_check_bytes`. -/
public theorem cec_check_bytes_wp (Γ : Env)
    (hInit : ∀ xs m Q X, cecInitCtxSpec xs m Q X →
      Γ "cec_init_ctx" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hRun : ∀ xs m Q X, cecRunCtxSpec xs m Q X →
      Γ "cec_run_ctx" [i64] [i64] xs m Q X) :
    ∀ xs m Q X, cecCheckBytesSpec xs m Q X →
      Func.wp Γ cec_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨probBs, hintsBs, workBs, R, hprobLen, hhintsLen, hworkLen, hm, hQ⟩
  apply wp_call_of_spec
  apply hInit
  simp only [vals, Arg.val]
  refine ⟨workBs, probBs, hintsBs, R, hworkLen, hprobLen, hhintsLen,
    by framecalc using hm, ?_⟩
  intro ctxAddr m1 hSucc hFail
  sym =>
    fsteps_nogrp
    · ftactic =>
        obtain ⟨workBs', hwl', hm1'⟩ := hFail (by assumption)
        refine hQ cecReject64 workBs' m1 hwl' (Or.inr (Or.inr rfl))
          (fun h => by simp [cecReject64, cecAccept64] at h)
          (fun h => by simp [cecReject64, cecSat64] at h)
          (by framecalc using hm1')
    · ftactic =>
        obtain ⟨s, b, orig, ng, outs, hctx, hwb, hwe, hpp, hhp, _, _, hex, hm1'⟩ :=
          hSucc (by assumption)
        have hle : s.work_base.toNat ≤ s.work_end.toNat := by
          rw [hwb, hwe]; omega
        apply wp_call_of_spec
        apply hRun
        simp only [vals, Arg.val]
        refine ⟨s, b, probBs, hintsBs, orig, ng, outs, R, by rw [hctx, hwb],
          hex, hle, hm1', ?_⟩
        rintro res workBs' m2 hwl' hdom hacc hsat hm2'
        sym =>
          fsteps
          ftactic =>
            refine hQ res workBs' m2 (by rw [hwl', hwb, hwe]; omega) hdom
              (fun h => ⟨⟨orig, outs⟩, hex.2.2.1, hacc h⟩)
              (fun h => ⟨⟨orig, outs⟩, hex.2.2.1, hsat h⟩) ?_
            by_cases hemp : hintsBs.isEmpty
            · have hnil : hintsBs = [] := List.isEmpty_iff.mp hemp
              subst hnil
              rw [← hwb, ← hpp]
              simp only [bytesMem_nil] at hm2' ⊢
              framecalc using hm2'
            · rw [← hwb, ← hpp, ← hhp hemp]
              framecalc using hm2'

end LeanQbe.T.Examples.Cec.Proofs.Driver