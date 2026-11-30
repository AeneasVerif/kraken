/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_bytes_hybrid
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_run_ctx_hybrid
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_ctx
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP Proof of `cec_check_bytes_hybrid` (`Proofs.ArtBridge.cec_check_bytes_hybrid`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common

/-- WP soundness proof for `cec_check_bytes_hybrid` against `cecCheckBytesHybridSpec`. -/
public theorem cec_check_bytes_hybrid_wp (Γ : Env)
    (hInit : Γ.Has "cec_init_ctx" cecInitCtxSpec)
    (hRunHyb : Γ.Has "cec_run_ctx_hybrid" cecRunCtxHybridSpec) :
    ∀ xs m Q X, cecCheckBytesHybridSpec xs m Q X →
      Func.wp Γ cec_check_bytes_hybrid_body xs m Q X := by
  rintro ⟨probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ⟨⟩⟩ m Q X
    ⟨d, probBs, hintsBs, workBs, memBase, memCap, R,
      hprobLen, hhintsLen, hworkLen, hm, hQ⟩
  unfold Func.wp cec_check_bytes_hybrid_body
  have hmUnf : (cell64 hdPtr d.work_ptr ⋆ cell64 (hdPtr + 8#64) d.work_cap ⋆
      cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆ cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
      cell64 (hdPtr + 32#64) d.wasm_fuel ⋆ cell64 (hdPtr + 40#64) d.reserved ⋆
      bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆
      region d.ar_work_ptr d.ar_work_cap.toNat ⋆ cecWasmMem vmCtx memBase memCap ⋆ R) m := by
    unfold cecHybDescMem at hm
    framecalc using hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine hQ cecReject64 workBs m hworkLen (Or.inr (Or.inr rfl))
          (fun h => by simp [cecReject64, cecAccept64] at h)
          (fun h => by simp [cecReject64, cecSat64] at h)
          hm
    · ftactic =>
        apply wp_call_of_spec
        apply hInit
        simp only [vals, Arg.val]
        refine ⟨workBs, probBs, hintsBs,
          cecHybDescMem hdPtr d ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ R,
          hworkLen, hprobLen, hhintsLen, by framecalc using hm, ?_⟩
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
              have hm1At : (Eq ((toCecCtx s).toBytes.At ctxAddr) ⋆
                  array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
                  array (t := i32) s.subst b.sub ⋆
                  bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
                  array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
                  array (t := i32) s.node_to_local b.n2l ⋆
                  array (t := i32) s.local_to_node b.l2n ⋆
                  array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
                  bytesMem s.dimacs_buf b.dimBs ⋆
                  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
                  bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆
                  cell64 hdPtr d.work_ptr ⋆ cell64 (hdPtr + 8#64) d.work_cap ⋆
                  cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆ cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
                  cell64 (hdPtr + 32#64) d.wasm_fuel ⋆ cell64 (hdPtr + 40#64) d.reserved ⋆
                  region d.ar_work_ptr d.ar_work_cap.toNat ⋆
                  cecWasmMem vmCtx memBase memCap ⋆ R) m1 := by
                unfold cecFullMem cecArenaMem cecHybDescMem at hm1'
                rw [hwb, ← hctx, cecCtxMem_eq_At] at hm1'
                framecalc using hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  let s1 : CecCtxState := { s with vm_ctx := vmCtx, wasm_fuel := d.wasm_fuel }
                  have hex1 : CecExecInv s1 b probBs hintsBs orig ng outs :=
                    cecExecInv_set_vm_fuel hex vmCtx d.wasm_fuel
                  have hle : s1.work_base.toNat ≤ s1.work_end.toNat := by
                    dsimp only [s1]; rw [hwb, hwe]; omega
                  apply wp_call_of_spec
                  apply hRunHyb
                  simp only [vals, Arg.val]
                  refine ⟨s1, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R,
                    by dsimp only [s1]; rw [hctx, hwb], hex1, hle, ?_, ?_⟩
                  · unfold cecFullMem cecArenaMem cecHybExtraMem cecHybDescMem
                    dsimp only [s1]
                    rw [hwb, ← hctx, cecCtxMem_eq_At]
                    framecalc
                  · rintro res workBs' m2 hwl' hdom hacc hsat hm2'
                    sym =>
                      fsteps
                      ftactic =>
                        refine hQ res workBs' m2
                          (by dsimp only [s1] at hwl'; rw [hwl', hwb, hwe]; omega)
                          hdom (fun h => ⟨⟨orig, outs⟩, hex.2.2.1, hacc h⟩)
                          (fun h => ⟨⟨orig, outs⟩, hex.2.2.1, hsat h⟩) ?_
                        unfold cecHybExtraMem at hm2'
                        dsimp only [s1] at hm2'
                        by_cases hemp : hintsBs.isEmpty
                        · have hnil : hintsBs = [] := List.isEmpty_iff.mp hemp
                          subst hnil
                          rw [← hwb, ← hpp]
                          simp only [bytesMem_nil] at hm2' ⊢
                          framecalc using hm2'
                        · rw [← hwb, ← hpp, ← hhp hemp]
                          framecalc using hm2'

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
