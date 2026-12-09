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
set_option framecalc.canonAddr true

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

private def cbhPreRest (probPtr hintsPtr : BitVec 64) (d : CecHybDescState)
    (probBs hintsBs workBs : List UInt8) (vmCtx memBase memCap : BitVec 64)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆
    region d.ar_work_ptr d.ar_work_cap.toNat ⋆ cecWasmMem vmCtx memBase memCap ⋆ R

private def cbhPostRest (s : CecCtxState) (b : CecBufs) (d : CecHybDescState)
    (probBs hintsBs : List UInt8) (vmCtx memBase memCap : BitVec 64)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
    bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
    array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
    array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
    bytesMem s.dimacs_buf b.dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆
    region d.ar_work_ptr d.ar_work_cap.toNat ⋆ cecWasmMem vmCtx memBase memCap ⋆ R

private theorem cbh_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem cbh_unpack_pre {probPtr hintsPtr vmCtx hdPtr memBase memCap : BitVec 64}
    {d : CecHybDescState} {probBs hintsBs workBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ R) m) :
    (cell64 hdPtr d.work_ptr ⋆ cell64 (hdPtr + 8#64) d.work_cap ⋆
      cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆ cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
      cell64 (hdPtr + 32#64) d.wasm_fuel ⋆ cell64 (hdPtr + 40#64) d.reserved ⋆
      cbhPreRest probPtr hintsPtr d probBs hintsBs workBs vmCtx memBase memCap R) m := by
  unfold cecHybDescMem at hm; unfold cbhPreRest; exact cbh_sep_of_eq hm (by ac_rfl)

private theorem cbh_unpack_post {ctxAddr vmCtx hdPtr memBase memCap : BitVec 64}
    {s : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hctx : ctxAddr = d.work_ptr) (hwb : s.work_base = d.work_ptr)
    (hm : (cecFullMem s b probBs hintsBs ⋆
      (cecHybDescMem hdPtr d ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
        cecWasmMem vmCtx memBase memCap ⋆ R)) m) :
    (Eq ((toCecCtx s).toBytes.At ctxAddr) ⋆
      cell64 hdPtr d.work_ptr ⋆ cell64 (hdPtr + 8#64) d.work_cap ⋆
      cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆ cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
      cell64 (hdPtr + 32#64) d.wasm_fuel ⋆ cell64 (hdPtr + 40#64) d.reserved ⋆
      cbhPostRest s b d probBs hintsBs vmCtx memBase memCap R) m := by
  have h1 : cecCtxMem s.work_base s = Eq ((toCecCtx s).toBytes.At ctxAddr) := by
    rw [cecCtxMem_eq_At, hwb, ← hctx]
  unfold cecFullMem cecArenaMem cecHybDescMem at hm
  rw [h1] at hm
  unfold cbhPostRest; exact cbh_sep_of_eq hm (by ac_rfl)

private theorem cbh_pack_post {ctxAddr vmCtx hdPtr memBase memCap : BitVec 64}
    {s : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hctx : ctxAddr = d.work_ptr) (hwb : s.work_base = d.work_ptr)
    (hm : (Eq ((toCecCtx { s with vm_ctx := vmCtx, wasm_fuel := d.wasm_fuel }).toBytes.At ctxAddr) ⋆
      cell64 hdPtr d.work_ptr ⋆ cell64 (hdPtr + 8#64) d.work_cap ⋆
      cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆ cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
      cell64 (hdPtr + 32#64) d.wasm_fuel ⋆ cell64 (hdPtr + 40#64) d.reserved ⋆
      cbhPostRest s b d probBs hintsBs vmCtx memBase memCap R) m) :
    (cecFullMem { s with vm_ctx := vmCtx, wasm_fuel := d.wasm_fuel } b probBs hintsBs ⋆
      cecHybExtraMem hdPtr d vmCtx memBase memCap ⋆ R) m := by
  have h1 : cecCtxMem s.work_base { s with vm_ctx := vmCtx, wasm_fuel := d.wasm_fuel } =
      Eq ((toCecCtx { s with vm_ctx := vmCtx, wasm_fuel := d.wasm_fuel }).toBytes.At ctxAddr) := by
    rw [cecCtxMem_eq_At, hwb, ← hctx]
  unfold cecFullMem cecArenaMem cecHybExtraMem cecHybDescMem
  unfold cbhPostRest at hm
  dsimp only
  rw [h1]
  exact cbh_sep_of_eq hm (by ac_rfl)

private theorem cbh_work_sub_eq {wb we wp wc : BitVec 64} {n : Nat}
    (h1 : wb = wp) (h2 : we.toNat = wp.toNat + wc.toNat) (h3 : n = we.toNat - wb.toNat) :
    n = wc.toNat := by subst h1; omega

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
  have hmUnf := cbh_unpack_pre hm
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
          hworkLen, hprobLen, hhintsLen, cbh_sep_of_eq hm (by ac_rfl), ?_⟩
        intro ctxAddr m1 hSucc hFail
        sym =>
          fsteps_nogrp
          · ftactic =>
              obtain ⟨workBs', hwl', hm1'⟩ := hFail (by assumption)
              refine hQ cecReject64 workBs' m1 hwl' (Or.inr (Or.inr rfl))
                (fun h => by simp [cecReject64, cecAccept64] at h)
                (fun h => by simp [cecReject64, cecSat64] at h)
                (cbh_sep_of_eq hm1' (by ac_rfl))
          · ftactic =>
              obtain ⟨s, b, orig, ng, outs, hctx, hwb, hwe, hpp, hhp, _, _, hex, hm1'⟩ :=
                hSucc (by assumption)
              have hm1At := cbh_unpack_post hctx hwb hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  let s1 : CecCtxState := { s with vm_ctx := vmCtx, wasm_fuel := d.wasm_fuel }
                  have hex1 : CecExecInv s1 b probBs hintsBs orig ng outs :=
                    cecExecInv_set_vm_fuel hex vmCtx d.wasm_fuel
                  have hle : s1.work_base.toNat ≤ s1.work_end.toNat := by
                    dsimp only [s1]; rw [hwb, hwe]; exact Nat.le_add_right _ _
                  apply wp_call_of_spec
                  apply hRunHyb
                  simp only [vals, Arg.val]
                  refine ⟨s1, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R,
                    by dsimp only [s1]; rw [hctx, hwb], hex1, hle, ?_, ?_⟩
                  · exact cbh_pack_post hctx hwb (by framecalc)
                  · rintro res workBs' m2 hwl' hdom hacc hsat hm2'
                    sym =>
                      fsteps
                      ftactic =>
                        refine hQ res workBs' m2
                          (cbh_work_sub_eq hwb hwe hwl')
                          hdom (fun h => ⟨⟨orig, outs⟩, hex.2.2.1, hacc h⟩)
                          (fun h => ⟨⟨orig, outs⟩, hex.2.2.1, hsat h⟩) ?_
                        unfold cecHybExtraMem at hm2'
                        dsimp only [s1] at hm2'
                        by_cases hemp : hintsBs.isEmpty
                        · have hnil : hintsBs = [] := List.isEmpty_iff.mp hemp
                          subst hnil
                          rw [← hwb, ← hpp]
                          simp only [bytesMem_nil, Std.ExtHashMap.sep_emp] at hm2' ⊢
                          exact cbh_sep_of_eq hm2' (by ac_rfl)
                        · rw [← hwb, ← hpp, ← hhp hemp]
                          exact cbh_sep_of_eq hm2' (by ac_rfl)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
