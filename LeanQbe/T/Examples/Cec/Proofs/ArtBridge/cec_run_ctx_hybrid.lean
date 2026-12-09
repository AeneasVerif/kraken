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
set_option framecalc.canonAddr true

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

private def rchRest (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
    (E R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
    bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
    array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
    array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
    bytesMem s.dimacs_buf b.dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ E ⋆ R

private theorem rch_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem rch_split_ctx {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {E R : Mem 64 → Prop} {m : Mem 64}
    (hcx : cxPtr = s.work_base) (hm : (cecFullMem s b probBs hintsBs ⋆ E ⋆ R) m) :
    (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ rchRest s b probBs hintsBs E R) m := by
  unfold cecFullMem cecArenaMem at hm
  rw [← hcx, cecCtxMem_eq_At] at hm
  unfold rchRest; exact rch_sep_of_eq hm (by ac_rfl)

private theorem rch_op_step {opI nOps : BitVec 32} (h : opI.toNat < nOps.toNat) :
    (opI + 1).toNat = opI.toNat + 1 ∧ (opI + 1).toNat ≤ nOps.toNat ∧
      nOps.toNat - (opI + 1).toNat < nOps.toNat - opI.toNat := by
  have h1 : (opI + 1).toNat = opI.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) nOps.isLt)
  exact ⟨h1, by omega, by omega⟩

/-- WP soundness proof for `cec_run_ctx_hybrid` against `cecRunCtxHybridSpec`. -/
public theorem cec_run_ctx_hybrid_wp (Γ : Env)
    (hRun : Γ.Has "cec_run_ctx" cecRunCtxSpec)
    (hExecHyb : Γ.Has "cec_exec_hint_op_hybrid" cecExecHintOpHybridSpec) :
    ∀ xs m Q X, cecRunCtxHybridSpec xs m Q X → Func.wp Γ cec_run_ctx_hybrid_body xs m Q X := by
  rintro ⟨cxPtr, hdPtr, ⟨⟩⟩ m Q X
    ⟨s, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R, hcx, hex, hle, hm, hQ⟩
  unfold Func.wp cec_run_ctx_hybrid_body
  have hmLoad := rch_split_ctx hcx hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec
        apply hRun
        simp only [vals, Arg.val]
        refine ⟨s, b, probBs, hintsBs, orig, ng, outs,
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R,
          hcx, hex, hle, rch_sep_of_eq hm (by ac_rfl), ?_⟩
        intro res workBs' m1 hwl hdom hacc hsat hm1
        sym =>
          fsteps
          ftactic =>
            exact hQ res workBs' m1 hwl hdom hacc hsat (rch_sep_of_eq hm1 (by ac_rfl))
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
            have hmILoad := rch_split_ctx (hcx.trans hwbI.symm) hmI
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hiLt : opI.toNat < s.n_ops.toNat := hnopsI ▸ ‹opI.toNat < sI.n_ops.toNat›
                  apply wp_call_of_spec
                  apply hExecHyb
                  simp only [vals, Arg.val]
                  refine ⟨sI, bI, d, probBs, hintsBs, orig, ngI, outs, memBase, memCap, R,
                    by rw [hcx, hwbI], hexI, hnEmp, by rw [hvmI]; exact hmI, ?_⟩
                  intro ok s' b' ng' m' hex' hfields' hm'
                  rw [hvmI] at hm'
                  have ⟨_, hi1Le, hiDec⟩ := rch_op_step hiLt
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hiDec
                    · ftactic =>
                        exact ⟨s', b', ng', hi1Le,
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
