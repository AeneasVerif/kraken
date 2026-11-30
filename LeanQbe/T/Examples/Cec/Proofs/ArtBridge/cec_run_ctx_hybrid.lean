/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_run_ctx_hybrid
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_exec_hint_op_hybrid
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_run_ctx
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP Proof of `cec_run_ctx_hybrid` (`Proofs.ArtBridge.cec_run_ctx_hybrid`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref

/-- WP soundness proof for `cec_run_ctx_hybrid` against `cecRunCtxHybridSpec`. -/
public theorem cec_run_ctx_hybrid_wp (Γ : Env)
    (hRun : Γ.Has "cec_run_ctx" cecRunCtxSpec)
    (hExecHyb : Γ.Has "cec_exec_hint_op_hybrid" cecExecHintOpHybridSpec) :
    ∀ xs m Q X, cecRunCtxHybridSpec xs m Q X → Func.wp Γ cec_run_ctx_hybrid_body xs m Q X := by
  rintro ⟨cxPtr, hdPtr, ⟨⟩⟩ m Q X
    ⟨s, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R, hcx, hex, hle, hm, hQ⟩
  unfold Func.wp cec_run_ctx_hybrid_body
  have hmLoad := hm
  unfold cecFullMem cecArenaMem at hmLoad
  rw [← hcx, cecCtxMem_eq_At] at hmLoad
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec
        apply hRun
        simp only [vals, Arg.val]
        refine ⟨s, b, probBs, hintsBs, orig, ng, outs,
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R,
          hcx, hex, hle, by framecalc using hm, ?_⟩
        intro res workBs' m1 hwl hdom hacc hsat hm1
        sym =>
          fsteps
          ftactic =>
            exact hQ res workBs' m1 hwl hdom hacc hsat (by framecalc using hm1)
    · ftactic =>
        have hnePtr : s.hints_ptr ≠ s.hints_end := by assumption
        have hnEmp : ¬ hintsBs.isEmpty := by
          intro hemp
          have hhh := hex.2.2.2.2.1
          simp only [hemp, ↓reduceIte] at hhh
          exact hnePtr (hhh.1.trans hhh.2.symm)
        refine wp_loop_inv (ts := [i32])
          (fun (opI, ()) ml =>
            ∃ (sI : CecCtxState) (bI : CecBufs) (ngI : Aig),
              opI.toNat ≤ s.n_ops.toNat ∧
              sI.work_base = s.work_base ∧ sI.work_end = s.work_end ∧
              sI.prob_ptr = s.prob_ptr ∧ sI.prob_end = s.prob_end ∧
              sI.hints_ptr = s.hints_ptr ∧ sI.hints_end = s.hints_end ∧
              sI.n_ops = s.n_ops ∧ sI.vm_ctx = s.vm_ctx ∧ sI.wasm_fuel = s.wasm_fuel ∧
              CecExecInv sI bI probBs hintsBs orig ngI outs ∧
              (cecFullMem sI bI probBs hintsBs ⋆
                cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) ml)
          (fun (opI, ()) _ => s.n_ops.toNat - opI.toNat)
          (fun J hJ => by
            sym =>
              fsteps
              tactic =>
                exact ⟨s, b, ng, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  hex, hm⟩)
          (fun J (opI, ()) ml
              ⟨sI, bI, ngI, hiLe, hwbI, hweI, hppI, hpeI, hhpI, hheI, hnopsI, hvmI, hfuelI,
                hexI, hmI⟩ ih => by
            have hmILoad := hmI
            unfold cecFullMem cecArenaMem at hmILoad
            rw [hwbI, ← hcx, cecCtxMem_eq_At] at hmILoad
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hiLt : opI.toNat < s.n_ops.toNat := by
                    have hlt : opI.toNat < sI.n_ops.toNat := by assumption
                    rw [hnopsI] at hlt; exact hlt
                  apply wp_call_of_spec
                  apply hExecHyb
                  simp only [vals, Arg.val]
                  refine ⟨sI, bI, d, probBs, hintsBs, orig, ngI, outs, memBase, memCap, R,
                    by rw [hcx, hwbI], hexI, hnEmp, by rw [hvmI]; exact hmI, ?_⟩
                  intro ok s' b' ng' m' hex' hfields' hm'
                  rw [hvmI] at hm'
                  sym =>
                    fsteps_nogrp
                    · ftactic => bv_omega
                    · ftactic =>
                        have hi1Nat : (opI + 1).toNat = opI.toNat + 1 := by
                          have := s.n_ops.isLt; bv_omega
                        exact ⟨s', b', ng', by rw [hi1Nat]; omega,
                          by rw [hfields'.1, hwbI], by rw [hfields'.2.1, hweI],
                          by rw [hfields'.2.2.1, hppI], by rw [hfields'.2.2.2.1, hpeI],
                          by rw [hfields'.2.2.2.2.1, hhpI],
                          by rw [hfields'.2.2.2.2.2.1, hheI],
                          by rw [hfields'.2.2.2.2.2.2.1, hnopsI],
                          by rw [hfields'.2.2.2.2.2.2.2.1, hvmI],
                          by rw [hfields'.2.2.2.2.2.2.2.2, hfuelI], hex', hm'⟩
                    · ftactic =>
                        exact cec_run_hybrid_collapse_exit (by rw [hfields'.1, hwbI])
                          (by rw [hfields'.2.1, hweI]) (by rw [hfields'.2.2.1, hppI])
                          (by rw [hfields'.2.2.2.2.1, hhpI]) hex' hm' cecReject64
                          (Or.inr (Or.inr rfl)) (fun h => by cases h) (fun h => by cases h) hQ
              · ftactic =>
                  exact cec_run_hybrid_collapse_exit hwbI hweI hppI hhpI hexI hmI cecReject64
                    (Or.inr (Or.inr rfl)) (fun h => by cases h) (fun h => by cases h) hQ
              · ftactic =>
                  have hcfNz : sI.cex_found ≠ 0#32 := by assumption
                  exact cec_run_hybrid_collapse_exit hwbI hweI hppI hhpI hexI hmI cecSat64
                    (Or.inr (Or.inl rfl)) (fun h => by cases h)
                    (fun _ => hexI.2.2.2.2.2.2.1 hcfNz) hQ
              · ftactic =>
                  have hooNz : sI.out_ok ≠ 0#32 := by assumption
                  exact cec_run_hybrid_collapse_exit hwbI hweI hppI hhpI hexI hmI cecAccept64
                    (Or.inl rfl) (fun _ => hexI.2.2.2.2.2.1 hooNz) (fun h => by cases h) hQ
              · ftactic =>
                  exact cec_run_hybrid_collapse_exit hwbI hweI hppI hhpI hexI hmI cecReject64
                    (Or.inr (Or.inr rfl)) (fun h => by cases h) (fun h => by cases h) hQ)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
