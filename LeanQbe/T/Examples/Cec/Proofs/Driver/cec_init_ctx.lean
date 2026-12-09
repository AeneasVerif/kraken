/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_ctx
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_problem
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_init_kitten
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_init_ctx` (`Proofs.Driver.cec_init_ctx`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref

private theorem ic_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem bv64_add_no_ov {a b : BitVec 64} (h : ¬ (a + b).toNat < a.toNat) :
    a.toNat + b.toNat < 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_add] at h
  omega

private theorem wp_hint_u32_init {Γ : Env}
    (hHint : ∀ xs m Q X, cecHintU32Spec xs m Q X →
      Γ "cec_hint_u32" [i64] [.bool, i32] xs m Q X)
    {workPtr : BitVec 64} {s : CecCtxState} {tailBs probBs hintsBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (K : Tup Val [.bool, i32] → Expr Val Cont [i64])
    (_hwb : s.work_base = workPtr)
    (hstr : StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs)
    (hm : (cecCtxMem workPtr s ⋆
      bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m)
    (hFail : (cecCtxMem workPtr s ⋆
      bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m →
      wp Γ Q X (K (false, 0#32, ())) m)
    (hOk : ∀ v m',
      let s' := { s with hints_pos := s.hints_pos + 4#64 }
      StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
      (cecCtxMem workPtr s' ⋆
        bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
        bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
      wp Γ Q X (K (true, v, ())) m') :
    wp Γ Q X
      (Expr.call (rs := [i64]) (as := [i64]) (bs := [.bool, i32])
        "cec_hint_u32" (Arg.var workPtr, ()) K) m := by
  apply wp_call_of_spec
  apply hHint
  simp only [vals, Arg.val]
  refine ⟨s, hintsBs,
    bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem s.prob_ptr probBs ⋆ R,
    hstr.1, hstr.2.2, ?_, ?_⟩
  · exact ic_sep_of_eq hm (by ac_rfl)
  · by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
        4 ≤ s.hints_end.toNat - s.hints_pos.toNat
    · simp only [hrem]
      intro m' hm'
      have hp4Lt : s.hints_pos.toNat + 4 < 2 ^ 64 := by have := s.hints_end.isLt; omega
      have hadd : (s.hints_pos + 4#64).toNat = s.hints_pos.toNat + 4 := by
        rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt hp4Lt]
      have hstr' : StreamReadable s.hints_ptr (s.hints_pos + 4#64) s.hints_end hintsBs :=
        ⟨by rw [hadd]; have := hstr.1; omega, by rw [hadd]; omega, hstr.2.2⟩
      exact hOk _ m' hstr' (ic_sep_of_eq hm' (by ac_rfl))
    · simp only [hrem, ↓reduceIte]
      exact hFail hm

private theorem wp_init_ctx_js {Γ : Env}
    (hParse : ∀ xs m Q X, cecParseProblemSpec xs m Q X →
      Γ "cec_parse_problem" [i64] [.bool] xs m Q X)
    (hKitten : ∀ xs m Q X, cecInitKittenSpec xs m Q X →
      Γ "cec_init_kitten" [i64] [.bool] xs m Q X)
    {workPtr workCap probPtr probLen hintsPtr : BitVec 64}
    {workBs tailBs probBs hintsBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ctxAddr : BitVec 64) m',
      (ctxAddr ≠ 0#64 →
        ∃ (s : CecCtxState) (b : CecBufs) (orig ng : Aig) (outs : List (UInt32 × UInt32)),
          ctxAddr = workPtr ∧ s.work_base = workPtr ∧
          s.work_end.toNat = workPtr.toNat + workCap.toNat ∧
          s.prob_ptr = probPtr ∧ (¬ hintsBs.isEmpty → s.hints_ptr = hintsPtr) ∧
          s.out_ok = 0#32 ∧ s.cex_found = 0#32 ∧
          CecExecInv s b probBs hintsBs orig ng outs ∧
          (cecFullMem s b probBs hintsBs ⋆ R) m') →
      (ctxAddr = 0#64 →
        ∃ workBs' : List UInt8, workBs'.length = workCap.toNat ∧
          (bytesMem workPtr workBs' ⋆ bytesMem probPtr probBs ⋆
            bytesMem hintsPtr hintsBs ⋆ R) m') →
      Q (ctxAddr, ()) m')
    (sJ : CecCtxState)
    (hwpNe : workPtr ≠ 0#64) (hwb8 : workPtr.toNat % 8 = 0)
    (hwl : workBs.length = workCap.toNat) (hcap240 : 240 ≤ workCap.toNat)
    (hwNoOv : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hpNoOv : probPtr.toNat + probLen.toNat < 2 ^ 64)
    (hpl : probBs.length = probLen.toNat)
    (htailLen : tailBs.length = workCap.toNat - 240)
    (hwb : sJ.work_base = workPtr) (hwe : sJ.work_end = workPtr + workCap)
    (hpp : sJ.prob_ptr = probPtr) (hpos : sJ.pos_ptr = probPtr)
    (hpe : sJ.prob_end = probPtr + probLen) (hk0 : sJ.kitten_ok = 0#32)
    (hhints : if hintsBs.isEmpty then sJ.hints_ptr = 0#64 ∧ sJ.hints_end = 0#64
              else sJ.hints_ptr = hintsPtr ∧
                StreamReadable sJ.hints_ptr sJ.hints_pos sJ.hints_end hintsBs)
    (hm : (cecCtxMem workPtr sJ ⋆
      bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
      bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) m) :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [.bool]) "cec_parse_problem" (Arg.var workPtr, ())
        fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.call (as := [i64]) (bs := [.bool]) "cec_init_kitten" (Arg.var workPtr, ())
              fun _ => Expr.ret (Arg.var workPtr, ()))
            (Expr.ret (Arg.imm (t := i64) 0#64, ())) ) m := by
  have hwendNat : sJ.work_end.toNat = workPtr.toNat + workCap.toNat := by
    rw [hwe, BitVec.toNat_add, Nat.mod_eq_of_lt hwNoOv]
  have htailFit : sJ.work_base.toNat + cecCtxBytesNat + tailBs.length = sJ.work_end.toNat := by
    rw [hwb, hwendNat, htailLen]; unfold cecCtxBytesNat; omega
  have hpendNat : sJ.prob_end.toNat = sJ.prob_ptr.toNat + probBs.length := by
    rw [hpe, hpp, hpl, BitVec.toNat_add, Nat.mod_eq_of_lt hpNoOv]
  have hstrP : StreamReadable sJ.prob_ptr sJ.pos_ptr sJ.prob_end probBs := by
    refine ⟨by rw [hpp, hpos]; exact Nat.le_refl _, ?_, hpendNat⟩
    have := sJ.prob_end.isLt; rw [hpos, hpendNat, hpp]; omega
  have hwb8' : sJ.work_base.toNat % 8 = 0 := by rw [hwb]; exact hwb8
  have hpPos : sJ.pos_ptr = sJ.prob_ptr := by rw [hpos, hpp]
  have hhintsEq : bytesMem sJ.hints_ptr hintsBs = bytesMem hintsPtr hintsBs := by
    by_cases hemp : hintsBs.isEmpty
    · simp only [hemp, ↓reduceIte] at hhints
      have hnil : hintsBs = [] := List.isEmpty_iff.mp hemp
      subst hnil; simp only [bytesMem_nil]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hhints
      rw [hhints.1]
  apply wp_call_of_spec
  apply hParse
  simp only [vals, Arg.val]
  refine ⟨sJ, tailBs, probBs, bytesMem hintsPtr hintsBs ⋆ R,
    hwb.symm, hwb8', htailFit, hstrP, hpPos, hk0, ?_, ?_⟩
  · rw [hpp]; exact ic_sep_of_eq hm (by ac_rfl)
  · intro okP sP b mP hTrueP hFalseP
    by_cases hokP : okP
    · subst hokP
      obtain ⟨hsP, orig, ng, outs, hmodP, hsokP, hparseP, hleCapP, hmP⟩ := hTrueP rfl
      sym =>
        fsteps
        ftactic =>
          have hlayP := hmodP.1
          have hdimFitP := cecLayoutInv_dimacs_fit hlayP
          have hL17 := hlayP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hswLt := hL17.1
          have hdimLo := hL17.2.1
          have hDimL := hL17.2.2.2.2.2.2.2.2.2.2.2.2
          have hsPwb : sP.work_base = workPtr := by rw [hsP, hwb]
          have hsPwe : sP.work_end = workPtr + workCap := by rw [hsP, hwe]
          have hsPpp : sP.prob_ptr = probPtr := by rw [hsP, hpp]
          have hsPpe : sP.prob_end = probPtr + probLen := by rw [hsP, hpe]
          have hsPhk : sP.kitten_ok = 0#32 := by rw [hsP, hk0]
          have hsPhints : if hintsBs.isEmpty then sP.hints_ptr = 0#64 ∧ sP.hints_end = 0#64
              else sP.hints_ptr = hintsPtr ∧
                StreamReadable sP.hints_ptr sP.hints_pos sP.hints_end hintsBs := by
            by_cases hemp : hintsBs.isEmpty
            · simp only [hemp, ↓reduceIte] at hhints ⊢; rw [hsP]; exact hhints
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hhints ⊢; rw [hsP]; exact hhints
          apply wp_call_of_spec
          apply hKitten
          simp only [vals, Arg.val]
          refine ⟨sP, b.dimBs,
            array64 sP.orig_aig b.origW ⋆ array64 sP.new_aig b.newW ⋆
              array (t := i32) sP.subst b.sub ⋆
              bytesMem (sP.subst + BitVec.ofNat 64 (4 * sP.orig_len.toNat)) b.subPad ⋆
              array (t := i32) sP.ht b.ht ⋆ array64 sP.out_pairs b.outW ⋆
              array (t := i32) sP.node_to_local b.n2l ⋆
              array (t := i32) sP.local_to_node b.l2n ⋆
              array (t := i32) sP.cone_buf b.cone ⋆ array (t := i32) sP.lits_buf b.lits ⋆
              bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R,
            hdimLo, hdimFitP, hDimL, by omega, hsPhk, ?_, ?_⟩
          · rw [cecArenaMem_to_initKitten, cecSubWorkMem, hsPhk] at hmP
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hmP
            rw [hpp] at hmP
            rw [← hsPwb]
            exact ic_sep_of_eq hmP (by ac_rfl)
          · intro okK sK dimBsK mK hsK hDimK hmK _ _
            let bK : CecBufs := { b with dimBs := dimBsK }
            have hsKwb : sK.work_base = workPtr := by rw [hsK, hsPwb]
            have hsKwe : sK.work_end = workPtr + workCap := by rw [hsK, hsPwe]
            have hsKpp : sK.prob_ptr = probPtr := by rw [hsK, hsPpp]
            have hsKpe : sK.prob_end = probPtr + probLen := by rw [hsK, hsPpe]
            have hsKoo : sK.out_ok = 0#32 := by rw [hsK, hsP]
            have hsKcf : sK.cex_found = 0#32 := by rw [hsK, hsP]
            have hmodK : CecModelInv sK bK orig ng outs :=
              cecModelInv_of_kitten hmodP hDimK hsK
            have hsokK : SubstOk orig ng (bK.sub.map UInt32.ofBitVec).toArray sK.cur.toNat := by
              rw [hsK]; exact hsokP
            have hpendK : sK.prob_ptr.toNat + probBs.length = sK.prob_end.toNat := by
              rw [hsKpp, hsKpe, ← hpe, ← hpp]; exact hpendNat.symm
            have hhintsK : if hintsBs.isEmpty then sK.hints_ptr = 0#64 ∧ sK.hints_end = 0#64
                else StreamReadable sK.hints_ptr sK.hints_pos sK.hints_end hintsBs := by
              by_cases hemp : hintsBs.isEmpty
              · simp only [hemp, ↓reduceIte] at hsPhints ⊢; rw [hsK]; exact hsPhints
              · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hsPhints ⊢
                rw [hsK]; exact hsPhints.2
            have hhpK : ¬ hintsBs.isEmpty → sK.hints_ptr = hintsPtr := by
              intro hne
              have hemp : hintsBs.isEmpty = false := Bool.eq_false_iff.mpr hne
              simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hsPhints
              rw [hsK]; exact hsPhints.1
            have hexK : CecExecInv sK bK probBs hintsBs orig ng outs :=
              ⟨hmodK, hsokK, hparseP, hpendK, hhintsK,
                fun h => False.elim (h hsKoo), fun h => False.elim (h hsKcf),
                (by rw [hsK]; exact hleCapP)⟩
            have hmFullK : (cecFullMem sK bK probBs hintsBs ⋆ R) mK := by
              have hhpMem : bytesMem sK.hints_ptr hintsBs = bytesMem hintsPtr hintsBs := by
                by_cases hemp : hintsBs.isEmpty
                · have hnil : hintsBs = [] := List.isEmpty_iff.mp hemp
                  subst hnil; simp only [bytesMem_nil]
                · rw [hhpK hemp]
              unfold cecFullMem
              rw [cecArenaMem_to_initKitten, hsKpp, hhpMem]
              dsimp only [bK]
              rw [hsK] at hmK ⊢
              dsimp only at hmK ⊢
              rw [← hsPwb] at hmK
              exact ic_sep_of_eq hmK (by ac_rfl)
            sym =>
              fsteps
              · ftactic =>
                  intro _
                  refine ⟨sK, bK, orig, ng, outs, rfl, hsKwb, ?_,
                    hsKpp, hhpK, hsKoo, hsKcf, hexK, hmFullK⟩
                  rw [hsKwe, BitVec.toNat_add, Nat.mod_eq_of_lt hwNoOv]
              · ftactic => exact fun h => False.elim (hwpNe h)
    · have hfalse : okP = false := Bool.eq_false_iff.mpr hokP
      subst hfalse
      obtain ⟨h1, h2, h3, h4, h5, h6, rawW, hrl, hrm⟩ := hFalseP rfl
      sym =>
        fsteps
        · ftactic => exact fun h => False.elim (h rfl)
        · ftactic =>
            intro _
            rw [hwb, hwendNat] at hrl
            rw [hwb, hpp] at hrm
            exact ⟨rawW, by omega, ic_sep_of_eq hrm (by ac_rfl)⟩

/-- WP soundness proof for `cec_init_ctx`. -/
public theorem cec_init_ctx_wp (Γ : Env)
    (hHint : ∀ xs m Q X, cecHintU32Spec xs m Q X →
      Γ "cec_hint_u32" [i64] [.bool, i32] xs m Q X)
    (hParse : ∀ xs m Q X, cecParseProblemSpec xs m Q X →
      Γ "cec_parse_problem" [i64] [.bool] xs m Q X)
    (hKitten : ∀ xs m Q X, cecInitKittenSpec xs m Q X →
      Γ "cec_init_kitten" [i64] [.bool] xs m Q X) :
    ∀ xs m Q X, cecInitCtxSpec xs m Q X →
      Func.wp Γ cec_init_ctx_body xs m Q X := by
  rintro ⟨workPtr, workCap, probPtr, probLen, hintsPtr, hintsLen, ⟨⟩⟩ m Q X
    ⟨workBs, probBs, hintsBs, R, hwl, hpl, hhl, hm, hQ⟩
  have hfail0 : (bytesMem workPtr workBs ⋆ bytesMem probPtr probBs ⋆
      bytesMem hintsPtr hintsBs ⋆ R) m → Q (0#64, ()) m := by
    intro hm0
    exact hQ 0#64 m (fun h => by cases h rfl) (fun _ => ⟨workBs, hwl, hm0⟩)
  sym =>
    fsteps_nogrp
    · ftactic => exact hfail0 hm
    · ftactic => exact hfail0 hm
    · ftactic => exact hfail0 hm
    · ftactic => exact hfail0 hm
    · ftactic => exact hfail0 hm
    · ftactic => exact hfail0 hm
    · ftactic =>
        have hwpNe : workPtr ≠ 0#64 := by assumption
        have hcap240 : 240 ≤ workCap.toNat := by
          have hnot : ¬ workCap.toNat < (240#64 : BitVec 64).toNat := by assumption
          exact Nat.le_of_not_lt hnot
        have hwp8 : workPtr.toNat % 8 = 0 := by
          have hnot : workPtr &&& 7#64 = 0#64 := by assumption
          have h1 := congrArg BitVec.toNat hnot
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h1
          rw [show 7 % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h1
          exact h1
        have hwNoOv : workPtr.toNat + workCap.toNat < 2 ^ 64 := bv64_add_no_ov (by assumption)
        have hpNoOv : probPtr.toNat + probLen.toNat < 2 ^ 64 := bv64_add_no_ov (by assumption)
        let hdrBs := workBs.take 240
        let tailBs := workBs.drop 240
        have htakeLen : hdrBs.length = 240 := List.length_take_of_le (by omega)
        have htailLen : tailBs.length = workCap.toNat - 240 := by
          simp [tailBs, hwl]
        have hcap : cecCtxBytesNat + tailBs.length =
            (workPtr + workCap).toNat - workPtr.toNat := by
          unfold cecCtxBytesNat
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwNoOv]
          omega
        have hmSplit : (bytesMem workPtr hdrBs ⋆
            bytesMem (workPtr + BitVec.ofNat 64 240) tailBs ⋆
            bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) m := by
          have hsp := bytesMem_append workPtr hdrBs tailBs
          rw [htakeLen, List.take_append_drop 240 workBs] at hsp
          rw [hsp] at hm
          exact ic_sep_of_eq hm (by ac_rfl)
        obtain ⟨s0, hmS0⟩ : ∃ s0 : CecCtxState,
            (cecCtxMem workPtr s0 ⋆
              (bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
                bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R)) m :=
          bytesMem_to_cecCtxMem_frame htakeLen (ic_sep_of_eq hmSplit (by ac_rfl))
        let s1 : CecCtxState := { s0 with
          work_base := workPtr, work_end := workPtr + workCap,
          prob_ptr := probPtr, pos_ptr := probPtr, prob_end := probPtr + probLen,
          vm_ctx := 0#64, wasm_fuel := 0#64, sat_fuel := 100000000#64,
          kitten_ok := 0#32, kitten_max_v := 0#32 }
        let hfailCtx : ∀ (sC : CecCtxState) m',
            sC.work_base = workPtr → sC.work_end = workPtr + workCap →
            (cecCtxMem workPtr sC ⋆
              bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
              bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) m' →
            Q (0#64, ()) m' := by
          intro sC m' hwbC hweC hmC
          have hcapC : cecCtxBytesNat + tailBs.length =
              sC.work_end.toNat - sC.work_base.toNat := by
            rw [hwbC, hweC]; exact hcap
          rw [← hwbC] at hmC
          rw [show (cecCtxMem sC.work_base sC ⋆
                bytesMem (sC.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
                bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) =
              (cecCtxMem sC.work_base sC ⋆
                bytesMem (sC.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
                (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R)) by ac_rfl] at hmC
          obtain ⟨rawW, hrl, hrm⟩ := cecCtx_tail_collapse hcapC hmC
          rw [hwbC, hweC, BitVec.toNat_add, Nat.mod_eq_of_lt hwNoOv] at hrl
          rw [hwbC] at hrm
          exact hQ 0#64 m' (fun h => False.elim (h rfl))
            (fun _ => ⟨rawW, by omega, ic_sep_of_eq hrm (by ac_rfl)⟩)
        rw [cecCtxMem_eq_At] at hmS0
        generalize hRtail :
          (bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
            bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) = Rtail at hmS0
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m10 hm10
            have hm1 := hm10
            clear hm10
            simp only [toCecCtx_set_work_base, toCecCtx_set_work_end, toCecCtx_set_prob_ptr,
              toCecCtx_set_pos_ptr, toCecCtx_set_prob_end, toCecCtx_set_vm_ctx,
              toCecCtx_set_wasm_fuel, toCecCtx_set_sat_fuel, toCecCtx_set_kitten_ok,
              toCecCtx_set_kitten_max_v] at hm1
            rw [show { s0 with
                work_base := workPtr, work_end := workPtr + workCap,
                prob_ptr := probPtr, pos_ptr := probPtr, prob_end := probPtr + probLen,
                vm_ctx := 0#64, wasm_fuel := 0#64, sat_fuel := 100000000#64,
                kitten_ok := 0#32, kitten_max_v := 0#32 } = s1 from rfl] at hm1
            rw [show (toCecCtx s1).toBytes.At workPtr = (toCecCtx s1).At workPtr from rfl] at hm1
            rw [← cecCtxMem_eq_At] at hm1
            have hm1Un : (cecCtxMem workPtr s1 ⋆
                bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
                bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) m10 := by
              rw [← hRtail] at hm1; simp only [← Std.ExtHashMap.sep_assoc] at hm1; exact hm1
            let P : Mem 64 → Prop := fun mJ =>
              ∃ sJ : CecCtxState,
                sJ.work_base = workPtr ∧ sJ.work_end = workPtr + workCap ∧
                sJ.prob_ptr = probPtr ∧ sJ.pos_ptr = probPtr ∧
                sJ.prob_end = probPtr + probLen ∧ sJ.kitten_ok = 0#32 ∧
                (if hintsBs.isEmpty then sJ.hints_ptr = 0#64 ∧ sJ.hints_end = 0#64
                 else sJ.hints_ptr = hintsPtr ∧
                   StreamReadable sJ.hints_ptr sJ.hints_pos sJ.hints_end hintsBs) ∧
                (cecCtxMem workPtr sJ ⋆
                  bytesMem (workPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
                  bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) mJ
            apply wp_join0 P
            · intro J mJ ⟨sJ, hwbJ, hweJ, hppJ, hposJ, hpeJ, hkJ, hhintsJ, hmJ⟩
              dsimp only [Blocks.get]
              exact wp_init_ctx_js hParse hKitten hQ sJ hwpNe hwp8 hwl hcap240 hwNoOv hpNoOv hpl
                htailLen hwbJ hweJ hppJ hposJ hpeJ hkJ hhintsJ hmJ
            · intro J hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hhlZero : hintsLen = 0#64 := by assumption
                    have hemp : hintsBs.isEmpty = true := by
                      rw [List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, hhl, hhlZero]
                      rfl
                    let s2a : CecCtxState := { s1 with hints_ptr := 0#64 }
                    let s2b : CecCtxState := { s2a with hints_pos := 0#64 }
                    let s2c : CecCtxState := { s2b with hints_end := 0#64 }
                    let s2  : CecCtxState := { s2c with n_ops := 0#32 }
                    have hm1' := hm1
                    rw [cecCtxMem_eq_At] at hm1'
                    clear hm1 hm1Un
                    sym =>
                      fsteps
                      ftactic =>
                        refine ⟨s2, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                        · simp only [hemp, ↓reduceIte]; exact ⟨rfl, rfl⟩
                        · rename_i hm2s
                          rw [toCecCtx_set_hints_ptr, toCecCtx_set_hints_pos,
                            toCecCtx_set_hints_end, toCecCtx_set_n_ops] at hm2s
                          have hs2eq : { s1 with
                              hints_ptr := 0#64, hints_pos := 0#64,
                              hints_end := 0#64, n_ops := 0#32 } = s2 := by
                            dsimp only [s2, s2c, s2b, s2a]
                          rw [hs2eq,
                            show (toCecCtx s2).toBytes.At workPtr =
                              (toCecCtx s2).At workPtr from rfl,
                            ← cecCtxMem_eq_At, ← hRtail] at hm2s
                          simp only [← Std.ExtHashMap.sep_assoc] at hm2s
                          exact hm2s
                · ftactic => exact hfailCtx s1 _ rfl rfl hm1Un
                · ftactic => exact hfailCtx s1 _ rfl rfl hm1Un
                · ftactic =>
                    have hhlNz : hintsLen ≠ 0#64 := by assumption
                    have hhpNz : hintsPtr ≠ 0#64 := by assumption
                    have hhintsNoOv : hintsPtr.toNat + hintsLen.toNat < 2 ^ 64 :=
                      bv64_add_no_ov (by assumption)
                    have hempFalse : hintsBs.isEmpty = false := by
                      cases hemp : hintsBs.isEmpty with
                      | false => rfl
                      | true =>
                        rw [List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, hhl] at hemp
                        exact False.elim (hhlNz (BitVec.eq_of_toNat_eq hemp))
                    let s2a : CecCtxState := { s1 with hints_ptr := hintsPtr }
                    let s2b : CecCtxState := { s2a with hints_pos := hintsPtr }
                    let s2  : CecCtxState := { s2b with hints_end := hintsPtr + hintsLen }
                    have hm1' := hm1
                    rw [cecCtxMem_eq_At] at hm1'
                    clear hm1 hm1Un
                    sym =>
                      fsteps
                      ftactic =>
                        rename_i hm3s
                        have hm2 := hm3s
                        simp only [toCecCtx_set_hints_ptr, toCecCtx_set_hints_pos,
                          toCecCtx_set_hints_end] at hm2
                        rw [show { s1 with
                            hints_ptr := hintsPtr, hints_pos := hintsPtr,
                            hints_end := hintsPtr + hintsLen } = s2 from by
                          dsimp only [s2, s2b, s2a]] at hm2
                        rw [show (toCecCtx s2).toBytes.At workPtr =
                          (toCecCtx s2).At workPtr from rfl] at hm2
                        rw [← cecCtxMem_eq_At, ← hRtail] at hm2
                        rw [show probPtr = s2.prob_ptr from rfl,
                          show hintsPtr = s2.hints_ptr from rfl] at hm2
                        simp only [← Std.ExtHashMap.sep_assoc] at hm2
                        clear hm3s
                        have hstr2 : StreamReadable s2.hints_ptr s2.hints_pos
                            s2.hints_end hintsBs := by
                          dsimp only [s2, s2b, s2a]
                          refine ⟨Nat.le_refl _, ?_, ?_⟩
                          · rw [BitVec.toNat_add, Nat.mod_eq_of_lt hhintsNoOv]; omega
                          · rw [BitVec.toNat_add, Nat.mod_eq_of_lt hhintsNoOv, hhl]
                        apply wp_hint_u32_init hHint _ rfl hstr2 hm2
                        · intro hmF
                          sym =>
                            fsteps
                            ftactic => exact hfailCtx s2 _ rfl rfl hmF
                        intro v1 m3 s3 hstr3 hm3
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hfailCtx s3 m3 rfl rfl hm3
                          · ftactic =>
                              apply wp_hint_u32_init hHint _ rfl hstr3 hm3
                              · intro hmF
                                sym =>
                                  fsteps
                                  ftactic => exact hfailCtx s3 _ rfl rfl hmF
                              intro v2 m4 s4 hstr4 hm4
                              let s5 : CecCtxState := { s4 with n_ops := v2 }
                              rw [cecCtxMem_eq_At] at hm4
                              simp only [Std.ExtHashMap.sep_assoc] at hm4
                              generalize hR4 :
                                (bytesMem (s3.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
                                  (bytesMem s3.prob_ptr probBs ⋆
                                    (bytesMem s3.hints_ptr hintsBs ⋆ R))) = R4 at hm4
                              sym =>
                                fsteps
                                ftactic =>
                                  refine ⟨s5, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                                  · simp only [hempFalse, Bool.false_eq_true, ↓reduceIte]
                                    exact ⟨rfl, hstr4⟩
                                  · rename_i hm4s
                                    rw [toCecCtx_set_n_ops] at hm4s
                                    rw [show (toCecCtx s5).toBytes.At workPtr =
                                        (toCecCtx s5).At workPtr from rfl, ← cecCtxMem_eq_At,
                                      ← hR4] at hm4s
                                    simp only [← Std.ExtHashMap.sep_assoc] at hm4s
                                    exact hm4s
end LeanQbe.T.Examples.Cec.Proofs.Driver
