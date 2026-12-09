/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_exec_hint_op_hybrid
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_equiv_art_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_equiv_art_cut_aux
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_re_strash
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_exec_hint_op
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP Proof of `cec_exec_hint_op_hybrid` (`Proofs.ArtBridge.cec_exec_hint_op_hybrid`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

private def cecFullNonHints (s : CecCtxState) (b : CecBufs) (probBs : List UInt8)
    (E R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
    bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
    array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
    array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
    bytesMem s.dimacs_buf b.dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    bytesMem s.prob_ptr probBs ⋆ E ⋆ R

private def cecFullNonCtx (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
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

private theorem ehh_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem cecFullMem_split_ctx {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {E R : Mem 64 → Prop} {m : Mem 64}
    (hcx : cxPtr = s.work_base) (hm : (cecFullMem s b probBs hintsBs ⋆ E ⋆ R) m) :
    (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ cecFullNonCtx s b probBs hintsBs E R) m := by
  unfold cecFullMem cecArenaMem at hm
  rw [← hcx, cecCtxMem_eq_At] at hm
  unfold cecFullNonCtx
  exact ehh_sep_of_eq hm (by ac_rfl)

private theorem cecFullMem_join_ctx_eq {cxPtr : BitVec 64} {s s' : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {E R : Mem 64 → Prop} {m : Mem 64}
    (hcx : cxPtr = s.work_base)
    (hs : s' = { s with hints_pos := s'.hints_pos, vm_ctx := s'.vm_ctx,
                        wasm_fuel := s'.wasm_fuel })
    (hm : (Eq ((toCecCtx s').toBytes.At cxPtr) ⋆ cecFullNonCtx s b probBs hintsBs E R) m) :
    (cecFullMem s' b probBs hintsBs ⋆ E ⋆ R) m := by
  unfold cecFullMem cecArenaMem
  unfold cecFullNonCtx at hm
  rw [hs, ← hcx] at hm ⊢
  rw [cecCtxMem_eq_At]
  exact ehh_sep_of_eq hm (by ac_rfl)

private theorem hyb_s_eq_s2_upd {s s2 : CecCtxState}
    (hs20 : { s with hints_pos := s2.hints_pos } = s2) :
    s = { s2 with hints_pos := s.hints_pos, vm_ctx := s.vm_ctx, wasm_fuel := s.wasm_fuel } := by
  rw [← hs20]

private theorem hyb_fields_of_eq {s s' : CecCtxState}
    (hs : s' = { s with hints_pos := s'.hints_pos }) :
    s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
    s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
    s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
    s'.n_ops = s.n_ops ∧ s'.vm_ctx = s.vm_ctx ∧ s'.wasm_fuel = s.wasm_fuel := by
  rw [hs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hyb_fields_trans {s s2 s3 : CecCtxState}
    (hs20 : { s with hints_pos := s2.hints_pos } = s2)
    (hs3 : s3.work_base = s2.work_base ∧ s3.work_end = s2.work_end ∧
      s3.prob_ptr = s2.prob_ptr ∧ s3.prob_end = s2.prob_end ∧
      s3.hints_ptr = s2.hints_ptr ∧ s3.hints_end = s2.hints_end ∧
      s3.n_ops = s2.n_ops ∧ s3.vm_ctx = s2.vm_ctx ∧ s3.wasm_fuel = s2.wasm_fuel) :
    s3.work_base = s.work_base ∧ s3.work_end = s.work_end ∧
    s3.prob_ptr = s.prob_ptr ∧ s3.prob_end = s.prob_end ∧
    s3.hints_ptr = s.hints_ptr ∧ s3.hints_end = s.hints_end ∧
    s3.n_ops = s.n_ops ∧ s3.vm_ctx = s.vm_ctx ∧ s3.wasm_fuel = s.wasm_fuel := by
  rw [← hs20] at hs3; exact hs3

private theorem wp_hint_u32_exec_hyb {Γ : Env}
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {E R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (K : Tup Val [.bool, i32] → Expr Val Cont [.bool])
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ E ⋆ R) m)
    (hFail : (cecFullMem s b probBs hintsBs ⋆ E ⋆ R) m →
      wp Γ Q X (K (false, 0#32, ())) m)
    (hOk : ∀ v s' m',
      { s with hints_pos := s'.hints_pos } = s' →
      CecExecInv s' b probBs hintsBs orig ng outs →
      (cecFullMem s' b probBs hintsBs ⋆ E ⋆ R) m' →
      wp Γ Q X (K (true, v, ())) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_hint_u32" (Arg.var cxPtr, ()) K) m := by
  have hhints := hex.2.2.2.2.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  apply wp_call_of_spec
  apply hHint
  simp only [vals, Arg.val]
  refine ⟨s, hintsBs, cecFullNonHints s b probBs E R, hhints.1, hhints.2.2, ?_, ?_⟩
  · unfold cecFullMem at hm
    rw [cecArenaMem_eq_initTables, ← hcx] at hm
    unfold cecFullNonHints
    exact ehh_sep_of_eq hm (by ac_rfl)
  · by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
        4 ≤ s.hints_end.toNat - s.hints_pos.toNat
    · simp only [hrem]
      intro m' hm'
      let s' : CecCtxState := { s with hints_pos := s.hints_pos + 4#64 }
      have hstr' : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs :=
        streamReadable_advance hhints hrem.2
      have hex' := cecExecInv_after_hintsPos hex rfl (fun _ => hstr')
      have hmFull' : (cecFullMem s' b probBs hintsBs ⋆ E ⋆ R) m' := by
        unfold cecFullMem
        rw [cecArenaMem_eq_initTables]
        unfold cecFullNonHints at hm'
        have hw' : s'.work_base = cxPtr := hcx.symm
        rw [hw']
        exact ehh_sep_of_eq hm' (by ac_rfl)
      exact hOk _ s' m' rfl hex' hmFull'
    · simp only [hrem, ↓reduceIte]
      exact hFail hm

/-- WP soundness proof for `cec_exec_hint_op_hybrid` against `cecExecHintOpHybridSpec`. -/
public theorem cec_exec_hint_op_hybrid_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    (hArtCut : Γ.Has "cec_check_equiv_art_cut" cecCheckEquivArtCutSpec)
    (hReStrash : Γ.Has "cec_re_strash" cecReStrashSpec)
    (hArtCutAux : Γ.Has "cec_check_equiv_art_cut_aux" cecCheckEquivArtCutAuxSpec)
    (hExec : Γ.Has "cec_exec_hint_op" cecExecHintOpSpec) :
    ∀ xs m Q X, cecExecHintOpHybridSpec xs m Q X →
      Func.wp Γ cec_exec_hint_op_hybrid_body xs m Q X := by
  rintro ⟨cxPtr, hdPtr, ⟨⟩⟩ m Q X
    ⟨s, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R, hcx, hex, hne, hm, hQ⟩
  unfold Func.wp cec_exec_hint_op_hybrid_body
  have hmAt := cecFullMem_split_ctx hcx hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ false s b ng m hex ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
    · ftactic =>
        exact hQ false s b ng m hex ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
    · ftactic =>
        refine wp_hint_u32_exec_hyb hHint _ hcx hne hex hm
          (fun hmF => by
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hQ false s b ng m hex ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hmF)
          (fun tag s1 m1 hs1 hex1 hm1 => by
            sym =>
              fsteps_nogrp
              ftactic =>
                have hcx1 : cxPtr = s1.work_base := by rw [← hs1]; exact hcx
                refine wp_hint_u32_exec_hyb hHint _ hcx1 hne hex1 hm1
                  (fun hmF1 => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hQ false s1 b ng m1 hex1 (hyb_fields_of_eq hs1.symm) hmF1)
                  (fun opLen s2 m2 hs2 hex2 hm2 => by
                    have hs20 : { s with hints_pos := s2.hints_pos } = s2 := by
                      rw [← hs2, ← hs1]
                    have hcx2 : cxPtr = s2.work_base := by rw [← hs20]; exact hcx
                    have hvm2 : s2.vm_ctx = s.vm_ctx := by rw [← hs20]
                    have hfuel2 : s2.wasm_fuel = s.wasm_fuel := by rw [← hs20]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          apply wp_call_of_spec
                          apply hArtCut
                          simp only [vals, Arg.val]
                          refine ⟨s2, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R,
                            hcx2, hex2, hne, by rw [hvm2]; exact hm2, ?_⟩
                          intro ok s3 b3 m3 hex3 hs3 hm3
                          have hs30 : s3 = { s with hints_pos := s3.hints_pos } := by
                            rw [hs3, ← hs20]
                          rw [hvm2] at hm3
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ ok s3 b3 ng m3 hex3 (hyb_fields_of_eq hs30) hm3
                      · ftactic =>
                          apply wp_call_of_spec
                          apply hReStrash
                          simp only [vals, Arg.val]
                          refine ⟨s2, b, probBs, hintsBs, orig, ng, outs,
                            cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R,
                            hcx2, hex2, hne, ?_, ?_⟩
                          · rw [hvm2] at *; exact ehh_sep_of_eq hm2 (by ac_rfl)
                          · intro ok s3 b3 ng3 m3 hex3 hs3 hm3
                            sym =>
                              fsteps
                              ftactic =>
                                exact hQ ok s3 b3 ng3 m3 hex3 (hyb_fields_trans hs20 hs3)
                                  (ehh_sep_of_eq hm3 (by ac_rfl))
                      · ftactic =>
                          apply wp_call_of_spec
                          apply hArtCutAux
                          simp only [vals, Arg.val]
                          refine ⟨s2, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R,
                            hcx2, hex2, hne, by rw [hvm2]; exact hm2, ?_⟩
                          intro ok s3 b3 m3 hex3 hs3 hm3
                          have hs30 : s3 = { s with hints_pos := s3.hints_pos } := by
                            rw [hs3, ← hs20]
                          rw [hvm2] at hm3
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ ok s3 b3 ng m3 hex3 (hyb_fields_of_eq hs30) hm3
                      · ftactic =>
                          have hm2At := cecFullMem_split_ctx hcx2 hm2
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hsRest : { s2 with hints_pos := s.hints_pos } = s := by
                                rw [← hs20]
                              have hs2Eq := hyb_s_eq_s2_upd hs20
                              apply wp_call_of_spec
                              apply hExec
                              simp only [vals, Arg.val]
                              refine ⟨s, b, probBs, hintsBs, orig, ng, outs,
                                cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R,
                                hcx, hex, hne, ?_, ?_⟩
                              · simpa only [sep_assoc] using
                                  (cecFullMem_join_ctx_eq hcx2 hs2Eq
                                    (by rw [← hsRest]; framecalc))
                              · intro ok s3 b3 ng3 m3 hex3 hfields3 hm3
                                have hcx3 : cxPtr = s3.work_base := by rw [hfields3.1, ← hcx]
                                have hm3At := cecFullMem_split_ctx hcx3
                                  (by simpa only [← sep_assoc] using hm3)
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    let s4 : CecCtxState :=
                                      { s3 with vm_ctx := s.vm_ctx, wasm_fuel := s.wasm_fuel }
                                    have hex4 : CecExecInv s4 b3 probBs hintsBs orig ng3 outs :=
                                      cecExecInv_set_vm_fuel hex3 s.vm_ctx s.wasm_fuel
                                    refine hQ ok s4 b3 ng3 _ hex4
                                      ⟨hfields3.1, hfields3.2.1, hfields3.2.2.1, hfields3.2.2.2.1,
                                       hfields3.2.2.2.2.1, hfields3.2.2.2.2.2.1,
                                       hfields3.2.2.2.2.2.2, rfl, rfl⟩ ?_
                                    exact cecFullMem_join_ctx_eq hcx3 (s' := s4) rfl
                                      (by dsimp only [s4]; framecalc)))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
