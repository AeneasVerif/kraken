/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_re_strash
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_mk_and
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.StrashLemmas
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Model.Strash
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP Proof of `cec_re_strash` (`Proofs.ArtBridge.cec_re_strash`)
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
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.AigStrash
open LeanQbe.T.Examples.Cec.Proofs.Driver

private theorem rs_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem rs_bv32_add1_lt {i n : BitVec 32} (h : i.toNat < n.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem rs_sub_succ_lt {i n : Nat} (h : i < n) : n - (i + 1) < n - i := by omega

private theorem rs_div2_lt_sub {d g cur origLen subLen : Nat}
    (h1 : d < g) (h2 : g < cur) (h3 : cur ≤ origLen) (h4 : subLen = origLen) :
    d < subLen := by omega

private theorem rs_fit4 {n : Nat} (h : n < 2 ^ 32) : 4 * n ≤ 2 ^ 64 := by omega

private theorem rs_fit8 {n : Nat} (h : n < cecMaxNodesNat) : 8 * n ≤ 2 ^ 64 := by
  unfold cecMaxNodesNat at h; omega

private theorem rs_2mul_lt {c origLen : Nat} (h1 : c ≤ origLen) (h2 : origLen < cecMaxNodesNat) :
    2 * c < 2 ^ 32 := by unfold cecMaxNodesNat at h2; omega

private theorem rs_2g_lt {g c origLen : Nat} (h1 : g < c) (h2 : c ≤ origLen)
    (h3 : origLen < cecMaxNodesNat) : 2 * g < 2 ^ 32 := by
  unfold cecMaxNodesNat at h3; omega

private theorem rs_u32_lsr1_lt {x : UInt32} {g cur : Nat} (h1 : x.toNat / 2 < g) (h2 : g < cur) :
    (x >>> 1).toNat < cur := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

private theorem rs_lt_of_not_le {a b : BitVec 32} (h : ¬ b.toNat ≤ a.toNat) :
    a.toNat < b.toNat := Nat.lt_of_not_le h

private def rsNonSub (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
    bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
    array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
    array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
    bytesMem s.dimacs_buf b.dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R

private theorem wp_hint_u32_re_strash {Γ : Env}
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (K : Tup Val [.bool, i32] → Expr Val Cont [.bool])
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (hFail : (cecFullMem s b probBs hintsBs ⋆ R) m →
      wp Γ Q X (K (false, 0#32, ())) m)
    (hOk : ∀ v s' m',
      { s with hints_pos := s'.hints_pos } = s' →
      CecExecInv s' b probBs hintsBs orig ng outs →
      (cecFullMem s' b probBs hintsBs ⋆ R) m' →
      wp Γ Q X (K (true, v, ())) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_hint_u32" (Arg.var cxPtr, ()) K) m := by
  have hhints := hex.2.2.2.2.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  apply wp_call_of_spec
  apply hHint
  simp only [vals, Arg.val]
  refine ⟨s, hintsBs,
    array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
      array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
      array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
      bytesMem s.dimacs_buf b.dimBs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      bytesMem s.prob_ptr probBs ⋆ R,
    hhints.1, hhints.2.2, ?_, ?_⟩
  · unfold cecFullMem at hm
    rw [cecArenaMem_eq_initTables, ← hcx] at hm
    exact rs_sep_of_eq hm (by ac_rfl)
  · by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
        4 ≤ s.hints_end.toNat - s.hints_pos.toNat
    · simp only [hrem]
      intro m' hm'
      let s' : CecCtxState := { s with hints_pos := s.hints_pos + 4#64 }
      have hstr' : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs :=
        streamReadable_advance hhints hrem.2
      have hex' := cecExecInv_after_hintsPos hex rfl (fun _ => hstr')
      have hmFull' : (cecFullMem s' b probBs hintsBs ⋆ R) m' := by
        have hctx : cecCtxMem s'.work_base s' = cecCtxMem cxPtr s' := by rw [← hcx]
        unfold cecFullMem
        rw [cecArenaMem_eq_initTables, hctx]
        exact rs_sep_of_eq hm' (by dsimp only [s']; ac_rfl)
      exact hOk _ s' m' rfl hex' hmFull'
    · simp only [hrem, ↓reduceIte]
      exact hFail hm

private theorem cecExecInv_after_mkAnd {s s' : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng ng' : Aig} {outs : List (UInt32 × UInt32)}
    {newW' : List (BitVec 64)} {ht' : List (BitVec 32)}
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hStr : StrashInv s' newW' ht' ng')
    (hPres : StrashHdrPreserved s s')
    (hExt : NgExtends ng ng') :
    CecExecInv s' { b with newW := newW', ht := ht' } probBs hintsBs orig ng' outs := by
  rcases hex with ⟨⟨hlay, horig, _, _, hsub, hout, hn2l⟩, hok, hrest⟩
  have heq := hPres.1.symm
  have hol : s'.orig_len = s.orig_len := by rw [heq]
  have hpi : s'.n_pi = s.n_pi := by rw [heq]
  have hcur : s'.cur = s.cur := by rw [heq]
  have hlay' : CecLayoutInv s' { b with newW := newW', ht := ht' } := by
    have hL := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hnw : newW'.length = s.new_cap.toNat := by
      have h := hStr.1.2.2.2.2.2.1; rw [heq] at h; exact h
    have hht : ht'.length = s.ht_cap.toNat := by
      have h := hStr.2.1; rw [heq] at h; exact h
    rw [heq]; unfold CecLayoutInv at hlay ⊢; dsimp only
    rw [hnw.trans hL.2.1.symm, hht.trans hL.2.2.2.1.symm]
    exact hlay
  refine ⟨⟨hlay', by rw [heq]; exact horig, hStr.1, hStr.2,
    substInv_of_newLen_le hsub hol hpi hcur hPres.2,
    by rw [heq]; exact hout, by rw [heq]; exact hn2l⟩,
    by rw [hcur]; exact substOk_of_ngExtends hok hExt hStr.1.1, ?_⟩
  rw [heq]; exact hrest

private theorem cecExecInv_set_sub {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {sub' : List (BitVec 32)}
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hSub : SubstInv s sub')
    (hOk : SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s.cur.toNat) :
    CecExecInv s { b with sub := sub' } probBs hintsBs orig ng outs := by
  rcases hex with ⟨⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩, _, hrest⟩
  have hlay' : CecLayoutInv s { b with sub := sub' } := by
    unfold CecLayoutInv at hlay ⊢; dsimp only
    rw [hSub.1.trans hsub.1.symm]
    exact hlay
  exact ⟨⟨hlay', horig, hnew, hht, hSub, hout, hn2l⟩, hOk, hrest⟩

private theorem evalNode_eq_and_gate {orig : Aig} (hwf : orig.Wf) {g : Nat}
    {gate : UInt32 × UInt32} (hpi : orig.A < g) (h2 : 2 * g < 2 ^ 32)
    (hgate : orig.nodes[g - (orig.A + 1)]? = some gate) (ρ : Nat → Bool) :
    (orig.evalLit ρ gate.1 && orig.evalLit ρ gate.2) =
      orig.evalLit ρ (UInt32.ofNat (2 * g)) := by
  have hgLt : g - (orig.A + 1) < orig.nodes.size := by
    cases h : orig.nodes[g - (orig.A + 1)]? with
    | none => simp [h] at hgate
    | some _ => exact (Array.getElem?_eq_some_iff.mp h).1
  have hgGet : orig.nodes[g - (orig.A + 1)] = gate :=
    Option.some.inj (by rw [← Array.getElem?_eq_getElem hgLt]; exact hgate)
  have hgEq : orig.A + 1 + (g - (orig.A + 1)) = g := by omega
  have hev : orig.evalNode ρ g = (orig.evalLit ρ gate.1 && orig.evalLit ρ gate.2) := by
    have h0 := Aig.evalNode_gate hwf ρ hgLt
    rw [hgEq, hgGet] at h0
    exact h0
  have hlit : orig.evalLit ρ (UInt32.ofNat (2 * g)) = orig.evalNode ρ g :=
    evalNode_ofNat2_eq h2
  rw [hlit, hev]

/-- WP soundness proof for `cec_re_strash` against `cecReStrashSpec`. -/
public theorem cec_re_strash_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    (hSubst : Γ.Has "cec_subst_lit" cecSubstLitSpec)
    (hMkAnd : Γ.Has "cec_mk_and" cecMkAndSpec) :
    ∀ xs m Q X, cecReStrashSpec xs m Q X → Func.wp Γ cec_re_strash_body xs m Q X := by
  rintro ⟨cxPtr, opLen, ⟨⟩⟩ m Q X ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hex, hne, hm, hQ⟩
  unfold Func.wp cec_re_strash_body
  have hPres0 : s.work_base = s.work_base ∧ s.work_end = s.work_end ∧
      s.prob_ptr = s.prob_ptr ∧ s.prob_end = s.prob_end ∧
      s.hints_ptr = s.hints_ptr ∧ s.hints_end = s.hints_end ∧
      s.n_ops = s.n_ops ∧ s.vm_ctx = s.vm_ctx ∧ s.wasm_fuel = s.wasm_fuel :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ false s b ng m hex hPres0 hm
    · ftactic => exact hQ false s b ng m hex hPres0 hm
    · ftactic =>
        refine wp_hint_u32_re_strash hHint _ hcx hne hex hm
          (fun hmF => by
            sym =>
              fsteps_nogrp
              ftactic => exact hQ false s b ng m hex hPres0 hmF)
          (fun nNodes s1 m1 hs1 hex1 hm1 => by
            have hcx1 : cxPtr = s1.work_base := by rw [← hs1]; exact hcx
            have hPres1 : s1.work_base = s.work_base ∧ s1.work_end = s.work_end ∧
                s1.prob_ptr = s.prob_ptr ∧ s1.prob_end = s.prob_end ∧
                s1.hints_ptr = s.hints_ptr ∧ s1.hints_end = s.hints_end ∧
                s1.n_ops = s.n_ops ∧ s1.vm_ctx = s.vm_ctx ∧ s1.wasm_fuel = s.wasm_fuel := by
              rw [← hs1]; exact hPres0
            have hm1At := hm1
            unfold cecFullMem cecArenaMem at hm1At
            rw [← hcx1, cecCtxMem_eq_At] at hm1At
            sym =>
              fsteps_nogrp
              · ftactic => exact hQ false s1 b ng m1 hex1 hPres1 hm1
              · tactic =>
                  refine wp_loop_inv (ts := [.bool, i32, i32])
                    (fun (_ok, i, _g, ()) ml => ∃ (sL : CecCtxState) (bL : CecBufs) (ngL : Aig),
                      i.toNat ≤ nNodes.toNat ∧
                      sL = { s1 with hints_pos := sL.hints_pos, new_len := sL.new_len } ∧
                      CecExecInv sL bL probBs hintsBs orig ngL outs ∧
                      (cecFullMem sL bL probBs hintsBs ⋆ R) ml)
                    (fun (_ok, i, _g, ()) _ => nNodes.toNat - i.toNat)
                    (fun J hJ => by
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨s1, b, ng, Nat.zero_le _, rfl, hex1, ?_⟩
                          exact hm1)
                    (fun J (_ok, i, _g, ()) ml ⟨sL, bL, ngL, hiLe, hsL, hexL, hmL⟩ ih => by
                      sym =>
                        fsteps
                        · tactic =>
                            have hiLt : i.toNat < nNodes.toNat := ‹i.toNat < nNodes.toNat›
                            have hcxL : cxPtr = sL.work_base := by rw [hsL]; exact hcx1
                            refine wp_hint_u32_re_strash hHint _ hcxL hne hexL hmL
                              (fun hmF => by
                                sym =>
                                  fsteps
                                  tactic =>
                                    have hPresL : sL.work_base = s.work_base ∧
                                        sL.work_end = s.work_end ∧
                                        sL.prob_ptr = s.prob_ptr ∧ sL.prob_end = s.prob_end ∧
                                        sL.hints_ptr = s.hints_ptr ∧ sL.hints_end = s.hints_end ∧
                                        sL.n_ops = s.n_ops ∧ sL.vm_ctx = s.vm_ctx ∧
                                        sL.wasm_fuel = s.wasm_fuel := by
                                      rw [hsL]; exact hPres1
                                    exact hQ false sL bL ngL ml hexL hPresL hmF)
                              (fun g s2 m2 hs2 hex2 hm2 => by
                                have hs2L : s2 = { s1 with
                                    hints_pos := s2.hints_pos,
                                    new_len := s2.new_len } := by
                                  rw [← hs2, hsL]
                                have hcx2 : cxPtr = s2.work_base := by rw [hs2L]; exact hcx1
                                have hPres2 : s2.work_base = s.work_base ∧
                                    s2.work_end = s.work_end ∧
                                    s2.prob_ptr = s.prob_ptr ∧ s2.prob_end = s.prob_end ∧
                                    s2.hints_ptr = s.hints_ptr ∧ s2.hints_end = s.hints_end ∧
                                    s2.n_ops = s.n_ops ∧ s2.vm_ctx = s.vm_ctx ∧
                                    s2.wasm_fuel = s.wasm_fuel := by
                                  rw [hs2L]; exact hPres1
                                have hm2At := hm2
                                unfold cecFullMem cecArenaMem at hm2At
                                rw [← hcx2, cecCtxMem_eq_At] at hm2At
                                sym =>
                                  fsteps
                                  · tactic => exact hQ false s2 bL ngL m2 hex2 hPres2 hm2
                                  · tactic => exact hQ false s2 bL ngL m2 hex2 hPres2 hm2
                                  · tactic =>
                                      have hOrig := hex2.1.2.1
                                      have hSubInv := hex2.1.2.2.2.2.1
                                      have hOk2 := hex2.2.1
                                      have hgPi : s2.n_pi.toNat < g.toNat := rs_lt_of_not_le ‹_›
                                      have hgCur : g.toNat < s2.cur.toNat := rs_lt_of_not_le ‹_›
                                      have hOrigLen : bL.origW.length = s2.orig_len.toNat :=
                                        hOrig.2.2.2.2.1
                                      have hSubLen : bL.sub.length = s2.orig_len.toNat :=
                                        hSubInv.1
                                      have hCurOrig : s2.cur.toNat ≤ s2.orig_len.toNat :=
                                        hSubInv.2.2.1
                                      have hPiEq : orig.A = s2.n_pi.toNat := hOrig.2.1.symm
                                      have hOrigSize :
                                          s2.orig_len.toNat = orig.A + 1 + orig.nodes.size :=
                                        hOrig.2.2.1
                                      have ⟨gate, hGate, hWord, hB1, hB2⟩ :=
                                        hOrig.2.2.2.2.2 g.toNat
                                          (hPiEq.symm ▸ Nat.succ_le_of_lt hgPi)
                                          (Nat.lt_of_lt_of_le hgCur hCurOrig)
                                      have hgOrigW : g.toNat < bL.origW.length :=
                                        hOrigLen.symm ▸ Nat.lt_of_lt_of_le hgCur hCurOrig
                                      have hOrigAt :
                                          bL.origW[g.toNat] = encodeGate64 gate.fst gate.snd := by
                                        have hGet := hWord
                                        rw [List.getElem?_eq_getElem hgOrigW,
                                          Option.some.injEq] at hGet
                                        exact hGet
                                      have hDecLo :
                                          BitVec.setWidth 32
                                            (bL.origW[g.toNat] &&& 4294967295#64) =
                                            gate.fst.toBitVec := by
                                        rw [hOrigAt]
                                        exact decodeLo_encodeGate64 gate.fst gate.snd
                                      have hDecHi :
                                          BitVec.setWidth 32
                                            (bL.origW[g.toNat] >>> (32 : Nat)) =
                                            gate.snd.toBitVec := by
                                        rw [hOrigAt]
                                        exact decodeHi_encodeGate64 gate.fst gate.snd
                                      have hIdx1 :
                                          (gate.fst.toBitVec >>> 1).toNat < bL.sub.length := by
                                        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                                        exact rs_div2_lt_sub hB1 hgCur hCurOrig hSubLen
                                      have hIdx2 :
                                          (gate.snd.toBitVec >>> 1).toNat < bL.sub.length := by
                                        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                                        exact rs_div2_lt_sub hB2 hgCur hCurOrig hSubLen
                                      have hW1 : bL.sub[(gate.fst.toBitVec >>> 1).toNat]? =
                                          some bL.sub[(gate.fst.toBitVec >>> 1).toNat] :=
                                        List.getElem?_eq_getElem hIdx1
                                      have hW2 : bL.sub[(gate.snd.toBitVec >>> 1).toNat]? =
                                          some bL.sub[(gate.snd.toBitVec >>> 1).toNat] :=
                                        List.getElem?_eq_getElem hIdx2
                                      have hsubFit : 4 * bL.sub.length ≤ 2 ^ 64 :=
                                        hSubLen.symm ▸ rs_fit4 s2.orig_len.isLt
                                      have horigFit : 8 * bL.origW.length ≤ 2 ^ 64 :=
                                        hOrigLen.symm ▸ rs_fit8 hOrig.2.2.2.1
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            have hsub12 : s2.subst = s1.subst := by rw [hs2L]
                                            dsimp only
                                            rw [show (4294967295 : BitVec 64) = 4294967295#64
                                              from rfl, hDecLo]
                                            clear hm2
                                            rw [hsub12] at hm2At
                                            fcall hSubst
                                            · have hdec :
                                                  (bL.origW[g.toNat] >>> OfNat.ofNat 32) =
                                                    (bL.origW[g.toNat] >>> (32 : Nat)) := rfl
                                              rw [hdec, hDecHi]
                                              fcall hSubst
                                              · rw [← hsub12] at hm2At
                                                apply wp_call_of_spec; apply hMkAnd
                                                dsimp only [vals, Arg.val]
                                                refine ⟨s2, bL.newW, bL.ht, ngL,
                                                  array64 s2.orig_aig bL.origW ⋆
                                                    array (t := i32) s2.subst bL.sub ⋆
                                                    bytesMem (s2.subst + BitVec.ofNat 64
                                                      (4 * s2.orig_len.toNat)) bL.subPad ⋆
                                                    array64 s2.out_pairs bL.outW ⋆
                                                    array (t := i32) s2.node_to_local bL.n2l ⋆
                                                    array (t := i32) s2.local_to_node bL.l2n ⋆
                                                    array (t := i32) s2.cone_buf bL.cone ⋆
                                                    array (t := i32) s2.lits_buf bL.lits ⋆
                                                    bytesMem s2.dimacs_buf bL.dimBs ⋆
                                                    cecSubWorkMem s2.sub_work
                                                      (s2.work_end.toNat - s2.sub_work.toNat)
                                                      (s2.kitten_ok != 0#32) s2.kissat_hdr
                                                      s2.kitten_max_v.toNat ⋆
                                                    bytesMem s2.prob_ptr probBs ⋆
                                                    bytesMem s2.hints_ptr hintsBs ⋆ R,
                                                  ⟨hex2.1.2.2.1, hex2.1.2.2.2.1⟩, ?_, ?_⟩
                                                · rw [strashStateMem, cecCtxMem_eq_At]
                                                  exact rs_sep_of_eq hm2At (by ac_rfl)
                                                · intro out3 s3 newW3 ht3 ng3 m3 hStr3 hPres3 hExt3
                                                    hm3 hPost3
                                                  have hs3L : s3 = { s1 with
                                                      hints_pos := s3.hints_pos,
                                                      new_len := s3.new_len } := by
                                                    have h3 := hPres3.1.symm
                                                    rw [h3, hs2L]
                                                  have hcx3 : cxPtr = s3.work_base := by
                                                    rw [hs3L]; exact hcx1
                                                  have hPres3_0 : s3.work_base = s.work_base ∧
                                                      s3.work_end = s.work_end ∧
                                                      s3.prob_ptr = s.prob_ptr ∧
                                                      s3.prob_end = s.prob_end ∧
                                                      s3.hints_ptr = s.hints_ptr ∧
                                                      s3.hints_end = s.hints_end ∧
                                                      s3.n_ops = s.n_ops ∧
                                                      s3.vm_ctx = s.vm_ctx ∧
                                                      s3.wasm_fuel = s.wasm_fuel := by
                                                    rw [hs3L]; exact hPres1
                                                  have hex3 := cecExecInv_after_mkAnd hex2
                                                    hStr3 hPres3 hExt3
                                                  have hm3Full : (cecFullMem s3
                                                      { bL with newW := newW3, ht := ht3 }
                                                      probBs hintsBs ⋆ R) m3 := by
                                                    unfold cecFullMem
                                                    rw [cecArenaMem_eq_initTables]
                                                    rw [strashStateMem] at hm3
                                                    dsimp only at hm3 ⊢
                                                    rw [← hPres3.1] at hm3 ⊢
                                                    dsimp only at hm3 ⊢
                                                    have hctx2 :
                                                        cecCtxMem cxPtr
                                                          { s2 with new_len := s3.new_len } =
                                                        cecCtxMem s2.work_base
                                                          { s2 with new_len := s3.new_len } := by
                                                      rw [hcx2]
                                                    rw [hctx2] at hm3
                                                    exact rs_sep_of_eq hm3 (by ac_rfl)
                                                  have hm3At : (Eq ((toCecCtx s3).At cxPtr) ⋆
                                                      array (t := i32) s3.subst bL.sub ⋆
                                                      rsNonSub s3
                                                        { bL with newW := newW3, ht := ht3 }
                                                        probBs hintsBs R) m3 := by
                                                    have htmp := hm3Full
                                                    unfold cecFullMem cecArenaMem at htmp
                                                    rw [← hcx3, cecCtxMem_eq_At] at htmp
                                                    unfold rsNonSub
                                                    exact rs_sep_of_eq htmp (by ac_rfl)
                                                  sym =>
                                                    fsteps
                                                    · tactic =>
                                                        exact hQ false s3
                                                          { bL with newW := newW3, ht := ht3 }
                                                          ng3 m3 hex3 hPres3_0 hm3Full
                                                    · tactic =>
                                                        rw [rs_bv32_add1_lt hiLt]
                                                        exact rs_sub_succ_lt hiLt
                                                    · tactic =>
                                                        have hNe : out3 ≠ cecNone32 := by
                                                          simpa [cecNone32] using hc
                                                        have hP3 := hPost3 hNe
                                                        have hOutLt := lt_newLen_of_mkAndPost
                                                          hStr3 hP3 hNe
                                                        have hPi3 : s3.n_pi.toNat < g.toNat := by
                                                          rw [← hPres3.1]; exact hgPi
                                                        have hCur3 : g.toNat < s3.cur.toNat := by
                                                          rw [← hPres3.1]; exact hgCur
                                                        have hOutDiv : out3.toNat / 2 <
                                                            s3.new_len.toNat := by
                                                          simpa [BitVec.toNat_ushiftRight,
                                                            Nat.shiftRight_eq_div_pow] using hOutLt
                                                        have hSub3 := substInv_set_target_same
                                                          hex3.1.2.2.2.2.1 hPi3 hCur3 hOutDiv
                                                        have hOk3 : SubstOk orig ng3
                                                            ((bL.sub.set g.toNat out3).map
                                                              UInt32.ofBitVec).toArray
                                                            s3.cur.toNat := by
                                                          have hLhsEq := substLit_getElem bL.sub
                                                            gate.fst hW1
                                                          have hRhsEq := substLit_getElem bL.sub
                                                            gate.snd hW2
                                                          have hMkOk := mkAndPost_ok hP3 hNe
                                                          have hCurLe3 :
                                                              s3.cur.toNat ≤ s3.orig_len.toNat := by
                                                            rw [← hPres3.1]; exact hCurOrig
                                                          have hOrigEq3 :
                                                              s3.orig_len = s2.orig_len := by
                                                            rw [← hPres3.1]
                                                          have h2Cur :
                                                              2 * s2.cur.toNat < 2 ^ 32 :=
                                                            rs_2mul_lt hCurOrig hOrig.2.2.2.1
                                                          refine substOk_set_target_eval
                                                            hStr3.1.2.2.1
                                                            (by rw [hSubLen, hOrigEq3])
                                                            hCurLe3 hex3.2.1 hCur3 hOutDiv ?_
                                                          · intro ρ
                                                            rw [hMkOk.2 ρ]
                                                            have hev1 : ngL.evalLit ρ { toBitVec :=
                                                                bL.sub[(gate.fst.toBitVec >>>
                                                                  1).toNat] ^^^
                                                                (gate.fst.toBitVec &&& 1#32) } =
                                                                orig.evalLit ρ gate.fst := by
                                                              rw [hLhsEq]
                                                              exact substLit_eval hOk2 gate.fst
                                                                (rs_u32_lsr1_lt hB1 hgCur) h2Cur ρ
                                                            have hev2 : ngL.evalLit ρ { toBitVec :=
                                                                bL.sub[(gate.snd.toBitVec >>>
                                                                  1).toNat] ^^^
                                                                (gate.snd.toBitVec &&& 1#32) } =
                                                                orig.evalLit ρ gate.snd := by
                                                              rw [hRhsEq]
                                                              exact substLit_eval hOk2 gate.snd
                                                                (rs_u32_lsr1_lt hB2 hgCur) h2Cur ρ
                                                            rw [hev1, hev2]
                                                            exact evalNode_eq_and_gate hOrig.1
                                                              (by rw [hPiEq]; exact hgPi)
                                                              (rs_2g_lt hgCur hCurOrig
                                                                hOrig.2.2.2.1) hGate ρ
                                                        have hex4 := cecExecInv_set_sub hex3
                                                          hSub3 hOk3
                                                        have hi1 : (i + 1).toNat =
                                                            i.toNat + 1 := rs_bv32_add1_lt hiLt
                                                        refine ⟨s3, { bL with
                                                            newW := newW3, ht := ht3,
                                                            sub := bL.sub.set g.toNat out3 },
                                                          ng3, hi1 ▸ Nat.succ_le_of_lt hiLt,
                                                          hs3L, hex4, ?_⟩
                                                        unfold cecFullMem cecArenaMem
                                                        rw [← hcx3, cecCtxMem_eq_At]
                                                        refine rs_sep_of_eq (by
                                                          show (Eq ((toCecCtx s3).At cxPtr) ⋆
                                                            array (t := i32) s3.subst
                                                              (bL.sub.set g.toNat out3) ⋆
                                                            rsNonSub s3
                                                              { bL with newW := newW3, ht := ht3 }
                                                              probBs hintsBs R) _
                                                          framecalc) (by unfold rsNonSub; ac_rfl))
                        · tactic =>
                            exact hQ true sL bL ngL ml hexL
                              (by rw [hsL]; exact hPres1) hmL))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
