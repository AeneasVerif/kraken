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
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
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

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.ProofKit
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
    framecalc using hm
  · by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
        4 ≤ s.hints_end.toNat - s.hints_pos.toNat
    · simp only [hrem]
      intro m' hm'
      let s' : CecCtxState := { s with hints_pos := s.hints_pos + 4#64 }
      have hstr' : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs :=
        streamReadable_advance hhints hrem.2
      have hex' := cecExecInv_after_hintsPos hex rfl (fun _ => hstr')
      have hmFull' : (cecFullMem s' b probBs hintsBs ⋆ R) m' := by
        unfold cecFullMem
        rw [cecArenaMem_eq_initTables]
        have hw' : s'.work_base = cxPtr := hcx.symm
        rw [hw']
        framecalc using hm'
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
  rcases hex with ⟨⟨hlay, horig, _, _, hsub, hout, hn2l⟩, hok, hparse, hpend, hhints,
    houtS, hcexS, hleCap⟩
  have heq := hPres.1.symm
  have hw := congrArg CecCtxState.work_base heq
  have hwe := congrArg CecCtxState.work_end heq
  have hol := congrArg CecCtxState.orig_len heq
  have hnc := congrArg CecCtxState.new_cap heq
  have hhc := congrArg CecCtxState.ht_cap heq
  have hdc := congrArg CecCtxState.dimacs_cap heq
  have hno := congrArg CecCtxState.n_out heq
  have hoa := congrArg CecCtxState.orig_aig heq
  have hna := congrArg CecCtxState.new_aig heq
  have hsu := congrArg CecCtxState.subst heq
  have hh := congrArg CecCtxState.ht heq
  have hou := congrArg CecCtxState.out_pairs heq
  have hn2 := congrArg CecCtxState.node_to_local heq
  have hl2 := congrArg CecCtxState.local_to_node heq
  have hcb := congrArg CecCtxState.cone_buf heq
  have hlb := congrArg CecCtxState.lits_buf heq
  have hdb := congrArg CecCtxState.dimacs_buf heq
  have hsw := congrArg CecCtxState.sub_work heq
  have hpi : s'.n_pi = s.n_pi := by simpa using congrArg CecCtxState.n_pi heq
  have hcur : s'.cur = s.cur := by simpa using congrArg CecCtxState.cur heq
  have hpp : s'.prob_ptr = s.prob_ptr := by rw [heq]
  have hpe : s'.prob_end = s.prob_end := by rw [heq]
  have hhp : s'.hints_ptr = s.hints_ptr := by rw [heq]
  have hpos : s'.hints_pos = s.hints_pos := by rw [heq]
  have hhe : s'.hints_end = s.hints_end := by rw [heq]
  have hoo : s'.out_ok = s.out_ok := by simpa using congrArg CecCtxState.out_ok heq
  have hcf : s'.cex_found = s.cex_found := by simpa using congrArg CecCtxState.cex_found heq
  have hlayC := hlay
  rcases hlayC with ⟨_, _, _, _, hspL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hOrigL, _, hSubL, _, hOutL, hN2lL, hL2nL, hConeL, hLitsL, hDimL⟩
  refine ⟨⟨?_, ?_, hStr.1, hStr.2, ?_, ?_, ?_⟩, ?_, hparse, ?_, ?_, ?_, ?_, ?_⟩
  · exact cecLayoutInv_of_eq hlay hw hwe hol hnc hhc hdc hno hoa hna hsu hh hou hn2 hl2 hcb hlb
      hdb hsw (by rw [hol]; exact hOrigL) hStr.1.2.2.2.2.2.1
      (by rw [hol]; exact hSubL) (by rw [hol]; exact hspL)
      hStr.2.1 (by rw [hno]; exact hOutL)
      (by rw [hnc]; exact hN2lL) (by rw [hnc]; exact hL2nL)
      (by rw [hnc]; exact hConeL) hLitsL (by rw [hdc]; exact hDimL)
  · rcases horig with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, by rw [hpi]; exact h2, by rw [hol]; exact h3, by rw [hol]; exact h4,
      by rw [hol]; exact h5, fun i hi1 hi2 => by rw [hol] at hi2; exact h6 i hi1 hi2⟩
  · exact substInv_of_newLen_le hsub hol hpi hcur hPres.2
  · rcases hout with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [hno]; exact h1, by rw [hno]; exact h2, by rw [hno]; exact h3,
      by rw [hno]; exact h4, fun j hj => by
        rw [hno] at hj
        obtain ⟨p, hp1, hp2, hp3, hp4⟩ := h5 j hj
        exact ⟨p, hp1, hp2, by rw [hol]; exact hp3, by rw [hol]; exact hp4⟩⟩
  · rw [hnc]; exact hn2l
  · rw [hcur]
    exact substOk_of_ngExtends hok hExt hStr.1.1
  · rw [hpp, hpe]; exact hpend
  · rw [hhp, hpos, hhe]; exact hhints
  · rw [hoo]; exact houtS
  · rw [hcf]; exact hcexS
  · rw [hol, hnc]; exact hleCap

private theorem cecExecInv_set_sub {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {sub' : List (BitVec 32)}
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hSub : SubstInv s sub')
    (hOk : SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s.cur.toNat) :
    CecExecInv s { b with sub := sub' } probBs hintsBs orig ng outs := by
  rcases hex with ⟨⟨hlay, horig, hnew, hht, _, hout, hn2l⟩, _, hparse, hpend, hhints,
    houtS, hcexS, hleCap⟩
  have hlayC := hlay
  rcases hlayC with ⟨_, _, _, _, hspL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hOrigL, hNewL, _, hHtL, hOutL, hN2lL, hL2nL, hConeL, hLitsL, hDimL⟩
  refine ⟨⟨?_, horig, hnew, hht, hSub, hout, hn2l⟩, hOk, hparse, hpend, hhints,
    houtS, hcexS, hleCap⟩
  exact cecLayoutInv_of_eq hlay rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl hOrigL hNewL hSub.1 hspL hHtL hOutL hN2lL hL2nL hConeL hLitsL hDimL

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
                            have hiLt : i.toNat < nNodes.toNat := by bv_omega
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
                                      have hgPi : s2.n_pi.toNat < g.toNat := by bv_omega
                                      have hgCur : g.toNat < s2.cur.toNat := by bv_omega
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
                                        hOrig.2.2.2.2.2 g.toNat (by omega) (by omega)
                                      have hgOrigW : g.toNat < bL.origW.length := by omega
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
                                        change gate.fst.toNat / 2 < bL.sub.length
                                        omega
                                      have hIdx2 :
                                          (gate.snd.toBitVec >>> 1).toNat < bL.sub.length := by
                                        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                                        change gate.snd.toNat / 2 < bL.sub.length
                                        omega
                                      have hW1 : bL.sub[(gate.fst.toBitVec >>> 1).toNat]? =
                                          some bL.sub[(gate.fst.toBitVec >>> 1).toNat] :=
                                        List.getElem?_eq_getElem hIdx1
                                      have hW2 : bL.sub[(gate.snd.toBitVec >>> 1).toNat]? =
                                          some bL.sub[(gate.snd.toBitVec >>> 1).toNat] :=
                                        List.getElem?_eq_getElem hIdx2
                                      have hsubFit : 4 * bL.sub.length ≤ 2 ^ 64 := by
                                        have := s2.orig_len.isLt; omega
                                      have horigFit : 8 * bL.origW.length ≤ 2 ^ 64 := by
                                        have := hOrig.2.2.2.1; unfold cecMaxNodesNat at *; omega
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
                                                c0_call hMkAnd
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
                                                  framecalc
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
                                                    have h1 : s3.orig_aig = s2.orig_aig := by
                                                      rw [← hPres3.1]
                                                    have h2 : s3.subst = s2.subst := by
                                                      rw [← hPres3.1]
                                                    have h3 : s3.orig_len = s2.orig_len := by
                                                      rw [← hPres3.1]
                                                    have h4 : s3.out_pairs = s2.out_pairs := by
                                                      rw [← hPres3.1]
                                                    have h5 : s3.node_to_local =
                                                        s2.node_to_local := by
                                                      rw [← hPres3.1]
                                                    have h6 : s3.local_to_node =
                                                        s2.local_to_node := by
                                                      rw [← hPres3.1]
                                                    have h7 : s3.cone_buf = s2.cone_buf := by
                                                      rw [← hPres3.1]
                                                    have h8 : s3.lits_buf = s2.lits_buf := by
                                                      rw [← hPres3.1]
                                                    have h9 : s3.dimacs_buf = s2.dimacs_buf := by
                                                      rw [← hPres3.1]
                                                    have h10 : s3.sub_work = s2.sub_work := by
                                                      rw [← hPres3.1]
                                                    have h11 : s3.work_end = s2.work_end := by
                                                      rw [← hPres3.1]
                                                    have h12 : s3.kitten_ok = s2.kitten_ok := by
                                                      rw [← hPres3.1]
                                                    have h13 : s3.kissat_hdr = s2.kissat_hdr := by
                                                      rw [← hPres3.1]
                                                    have h14 : s3.kitten_max_v =
                                                        s2.kitten_max_v := by
                                                      rw [← hPres3.1]
                                                    have h15 : s3.prob_ptr = s2.prob_ptr := by
                                                      rw [← hPres3.1]
                                                    have h16 : s3.hints_ptr = s2.hints_ptr := by
                                                      rw [← hPres3.1]
                                                    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
                                                      h11, h12, h13, h14, h15, h16]
                                                    framecalc using hm3
                                                  have hm3At := hm3Full
                                                  unfold cecFullMem cecArenaMem at hm3At
                                                  rw [← hcx3, cecCtxMem_eq_At] at hm3At
                                                  sym =>
                                                    fsteps
                                                    · tactic =>
                                                        exact hQ false s3
                                                          { bL with newW := newW3, ht := ht3 }
                                                          ng3 m3 hex3 hPres3_0 hm3Full
                                                    · tactic => bv_omega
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
                                                          have hCurOrigN : s2.cur.toNat ≤
                                                              orig.A + 1 + orig.nodes.size := by
                                                            rw [← hOrigSize]; exact hCurOrig
                                                          have hMaxOrig :
                                                              orig.A + 1 + orig.nodes.size <
                                                                cecMaxNodesNat := by
                                                            rw [← hOrigSize]; exact hOrig.2.2.2.1
                                                          have hCeil :
                                                              cecMaxNodesNat < 2 ^ 30 := by
                                                            decide
                                                          have h2Cur :
                                                              2 * s2.cur.toNat < 2 ^ 32 := by
                                                            omega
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
                                                                (by
                                                                  rw [UInt32.toNat_shiftRight,
                                                                    show (1 : UInt32).toNat = 1
                                                                      from rfl,
                                                                    show 1 % 32 = 1 from rfl,
                                                                    Nat.shiftRight_eq_div_pow,
                                                                    Nat.pow_one]
                                                                  omega)
                                                                h2Cur ρ
                                                            have hev2 : ngL.evalLit ρ { toBitVec :=
                                                                bL.sub[(gate.snd.toBitVec >>>
                                                                  1).toNat] ^^^
                                                                (gate.snd.toBitVec &&& 1#32) } =
                                                                orig.evalLit ρ gate.snd := by
                                                              rw [hRhsEq]
                                                              exact substLit_eval hOk2 gate.snd
                                                                (by
                                                                  rw [UInt32.toNat_shiftRight,
                                                                    show (1 : UInt32).toNat = 1
                                                                      from rfl,
                                                                    show 1 % 32 = 1 from rfl,
                                                                    Nat.shiftRight_eq_div_pow,
                                                                    Nat.pow_one]
                                                                  omega)
                                                                h2Cur ρ
                                                            rw [hev1, hev2]
                                                            exact evalNode_eq_and_gate hOrig.1
                                                              (by rw [hPiEq]; exact hgPi)
                                                              (by omega) hGate ρ
                                                        have hex4 := cecExecInv_set_sub hex3
                                                          hSub3 hOk3
                                                        have hi1 : (i + 1).toNat =
                                                            i.toNat + 1 := by bv_omega
                                                        refine ⟨s3, { bL with
                                                            newW := newW3, ht := ht3,
                                                            sub := bL.sub.set g.toNat out3 },
                                                          ng3, by rw [hi1]; omega, hs3L, hex4, ?_⟩
                                                        unfold cecFullMem cecArenaMem
                                                        rw [← hcx3, cecCtxMem_eq_At]
                                                        framecalc)
                        · tactic =>
                            exact hQ true sL bL ngL ml hexL
                              (by rw [hsL]; exact hPres1) hmL))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
