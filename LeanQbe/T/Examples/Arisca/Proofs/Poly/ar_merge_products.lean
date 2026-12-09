/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_merge_products
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_sort_combine
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_gallop
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1MergeHelpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyPhases

/-!
# WP Soundness Proof for `ar_merge_products` (`Arisca.Proofs.Poly.ar_merge_products`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk false
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

c0_subexpr! mergeProdHdrExpr from ar_merge_products_body at [callSkip]

c0_subexpr! mergeProdOuterExpr from ar_merge_products_body at
  [callSkip, letSkip, loadSkip, letSkip, loadSkip,
   letSkip 5, loadSkip,
   letSkip 4, loadSkip, letSkip 4, loadSkip, letSkip 4, loadSkip,
   letSkip 4, loadSkip, letSkip 4, loadSkip, letSkip 4, loadSkip,
   letSkip 4, loadSkip,
   letSkip 2, loadSkip, letSkip 3, loadSkip,
   letSkip, loadSkip, letSkip, loadSkip]

c0_subexpr! mergeProdCurLoopExpr from ar_merge_products_body at
  [callSkip, letSkip, loadSkip, letSkip, loadSkip,
   letSkip 5, loadSkip,
   letSkip 4, loadSkip, letSkip 4, loadSkip, letSkip 4, loadSkip,
   letSkip 4, loadSkip, letSkip 4, loadSkip, letSkip 4, loadSkip,
   letSkip 4, loadSkip,
   letSkip 2, loadSkip, letSkip 3, loadSkip,
   letSkip, loadSkip, letSkip, loadSkip,
   entry, body 0, letSkip, jnzT, body 0]

c0_subexpr! mergeProdQStepExpr from ar_merge_products_body at
  [callSkip, letSkip, loadSkip, letSkip, loadSkip,
   letSkip 5, loadSkip,
   letSkip 4, loadSkip, letSkip 4, loadSkip, letSkip 4, loadSkip,
   letSkip 4, loadSkip, letSkip 4, loadSkip, letSkip 4, loadSkip,
   letSkip 4, loadSkip,
   letSkip 2, loadSkip, letSkip 3, loadSkip,
   letSkip, loadSkip, letSkip, loadSkip,
   entry, body 0, letSkip, jnzT, body 0,
   body 0, letSkip, jnzF, letSkip, jnzF, entry]

section
set_option allowUnsafeReducibility true
attribute [semireducible]
  mergeProdHdrExpr mergeProdOuterExpr mergeProdCurLoopExpr mergeProdQStepExpr
end

meta section
private def isHeavyForOmega (ty : Lean.Expr) : Bool :=
  let t := ty.consumeMData
  (t.isForall && t.bindingBody!.hasLooseBVars) ||
  Option.isSome (t.find? fun e =>
    match e with
    | .const nm _ =>
      nm == ``Mem || nm == ``arCtxMem || nm == ``ArCtxState ||
      nm == ``ArCtxLengthsOk || nm == ``array || nm == ``array64 ||
      nm == ``MergeProdInv || nm == ``SigOk || nm == ``MasksOk ||
      nm == ``strictIncBelow || nm == ``LeanQbe.T.wp || nm == ``LeanQbe.T.Func.wp
    | _ => false)
end

local elab "fast_omega" : tactic => open Lean Meta Elab Tactic in withMainContext do
  let mut g1 ← getMainGoal
  let ty ← instantiateMVars (← g1.getType)
  let lctx ← getLCtx
  for d in lctx.decls.toList.reverse do
    if let some d := d then
      if !d.isImplementationDetail then
        if (d.isLet && !ty.containsFVar d.fvarId) ||
            ((← isProp d.type) && isHeavyForOmega d.type) then
          if let some g2 ← observing? (g1.clear d.fvarId) then
            g1 := g2
  Lean.Elab.Tactic.replaceMainGoal [g1]
  evalTactic (← `(tactic| omega))

private theorem bv64_sw_mul4_eq (x : BitVec 32) :
    BitVec.setWidth 64 x * 4 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mul_comm,
    Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem arCtxState_with_tc_pc (s : ArCtxState) {tcV pcV : BitVec 32}
    (htc : s.tc = tcV) (hpc : s.pc = pcV) :
    s = { s with tc := tcV, pc := pcV } := by
  cases s; dsimp only at htc hpc; subst htc hpc; rfl

set_option framecalc.foldPk true in
private theorem merge_prod_load_hdr_wp (Γ : T.Env) {Q : Post []} {X : XPost}
    {cx : BitVec 64} {nb k : BitVec 32} {sSort : ArCtxState} {Rext : Mem 64 → Prop}
    {mS : Mem 64}
    (hs_tc_lt : sSort.tc.toNat < 2) (hs_pc_lt : sSort.pc.toNat < 2)
    (hmS0 : (arCtxMem cx sSort ⋆ Rext) mS)
    (hPost : (arCtxMem cx sSort ⋆ Rext) mS →
      wp Γ Q X (mergeProdOuterExpr cx nb k (sSort.tc ^^^ 1#32)
        (sSort.tm.getD sSort.tc.toNat 0#64) (sSort.ts.getD sSort.tc.toNat 0#64)
        (sSort.tl.getD sSort.tc.toNat 0#64) (sSort.th.getD sSort.tc.toNat 0#64)
        (sSort.tm.getD (sSort.tc ^^^ 1#32).toNat 0#64)
        (sSort.ts.getD (sSort.tc ^^^ 1#32).toNat 0#64)
        (sSort.tl.getD (sSort.tc ^^^ 1#32).toNat 0#64)
        (sSort.th.getD (sSort.tc ^^^ 1#32).toNat 0#64)
        (sSort.pool.getD sSort.pc.toNat 0#64) sSort.bx sSort.tn) mS) :
    wp Γ Q X (mergeProdHdrExpr cx nb k) mS := by
  delta mergeProdHdrExpr
  cut_wp_jnzf_groups 1
  rcases bv32_lt2_cases hs_tc_lt with htcV | htcV <;>
    rcases bv32_lt2_cases hs_pc_lt with hpcV | hpcV <;>
    · have hP := hPost hmS0
      rw [htcV, hpcV] at hP
      rw [arCtxState_with_tc_pc sSort htcV hpcV] at hmS0
      clear hPost
      sym =>
        fsteps_nogrp
        ftactic =>
          apply_kernel_wp_change _
          exact hP

private structure MergeCtx (cx : BitVec 64) (nb k : BitVec 32) (s sSort : ArCtxState)
    (srcPool srcTm dstTm0 qm ixS bx : List (BitVec 32))
    (srcTs srcTl srcTh dstTs0 dstTl0 dstTh0 qs qlS qhS : List (BitVec 64))
    (restM R Rro : Mem 64 → Prop) : Prop where
  htn_le : s.tn.toNat ≤ s.tcap.toNat
  hqn_le : s.qn.toNat ≤ s.qcap.toNat
  htcap30 : s.tcap.toNat < 2 ^ 30
  hqcap32 : s.qcap.toNat + 16 < 2 ^ 32
  hcap_sum : (s.tn.toNat - nb.toNat) + s.qn.toNat ≤ s.tcap.toNat
  hnb_tn : nb.toNat ≤ s.tn.toNat
  hnb_bx : nb.toNat ≤ bx.length
  hinc : strictIncBelow bx nb.toNat s.tn.toNat
  hqm_len : s.qcap.toNat ≤ qm.length
  hqs_len : s.qcap.toNat ≤ qs.length
  hixS_len : s.qcap.toNat ≤ ixS.length
  hMasks : MasksOk s.modW s.mlo s.mhi
  hptop_le : s.ptop.toNat ≤ srcPool.length
  hTmOk : ∀ i < s.tn.toNat, MonoSliceOk srcPool (srcTm.getD i 0#32).toNat s.ptop.toNat ∧
    (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32
  hQmOk : ∀ i < s.qn.toNat, MonoSliceOk srcPool (qm.getD i 0#32).toNat s.ptop.toNat ∧
    (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32
  hTmSorted : ∀ i < s.tn.toNat, MonoSorted srcPool (srcTm.getD i 0#32).toNat
  hQmSorted : ∀ i < s.qn.toNat, MonoSorted srcPool (qm.getD i 0#32).toNat
  hTmSig' : SigOk srcPool srcTm srcTs s.tn.toNat
  hQmSig' : SigOk srcPool qm qs s.qn.toNat
  hk_qn : k.toNat ≤ s.qn.toNat
  hix_lt : ∀ i < k.toNat, (ixS.getD i 0#32).toNat < s.qn.toNat
  hSort_qm : sSort.qm = s.qm
  hSort_qs : sSort.qs = s.qs
  hSort_ql : sSort.ql = s.ql
  hSort_qh : sSort.qh = s.qh
  hSort_nout : sSort.modW = s.modW
  hSort_mlo : sSort.mlo = s.mlo
  hSort_mhi : sSort.mhi = s.mhi
  hdstTm_len : s.tcap.toNat ≤ dstTm0.length
  hdstTs_len : s.tcap.toNat ≤ dstTs0.length
  hdstTl_len : s.tcap.toNat ≤ dstTl0.length
  hdstTh_len : s.tcap.toNat ≤ dstTh0.length
  hsrcTm_len : s.tcap.toNat ≤ srcTm.length
  hsrcTs_len : s.tcap.toNat ≤ srcTs.length
  hsrcTl_len : s.tcap.toNat ≤ srcTl.length
  hsrcTh_len : s.tcap.toNat ≤ srcTh.length
  hqlS_cap : s.qcap.toNat ≤ qlS.length
  hqhS_cap : s.qcap.toNat ≤ qhS.length
  hRro : Rro = arCtxMem cx sSort ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
    array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
    array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
    array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆ array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
    array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql qlS ⋆ array64 s.qh qhS ⋆
    array (t := i32) sSort.ix ixS ⋆ array (t := i32) s.bx bx ⋆ restM ⋆ R

private theorem merge_prod_q_step_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X)
    {cx qmPtr : BitVec 64} {nb k pi a oC curC bpC : BitVec 32} {s sSort : ArCtxState}
    {srcPool srcTm dstTm0 qm ixS bx dTmC : List (BitVec 32)}
    {srcTs srcTl srcTh dstTs0 dstTl0 dstTh0 qs qlS qhS dTsC dTlC dThC : List (BitVec 64)}
    {restM R Rro : Mem 64 → Prop} {Q : Post []} {X : XPost}
    {JN : Cont [i32, i32]} {mC : Mem 64}
    (mc : MergeCtx cx nb k s sSort srcPool srcTm dstTm0 qm ixS bx
      srcTs srcTl srcTh dstTs0 dstTl0 dstTh0 qs qlS qhS restM R Rro)
    (hpi_lt : pi.toNat < k.toNat) (ha_eq : a = ixS.getD pi.toNat 0#32)
    (ha_lt : a.toNat < s.qn.toNat)
    (hqm_ptr : qmPtr = s.pool.getD s.pc.toNat 0#64 +
      BitVec.ofNat 64 (4 * (qm.getD a.toNat 0#32).toNat))
    (hpip1 : (pi + 1#32).toNat = pi.toNat + 1)
    (hdC1 : dTmC.length = dstTm0.length) (hdC2 : dTsC.length = dstTs0.length)
    (hdC3 : dTlC.length = dstTl0.length) (hdC4 : dThC.length = dstTh0.length)
    (hbpC_nb : bpC.toNat ≤ nb.toNat) (hcurC_tn : curC.toNat ≤ s.tn.toNat)
    (hoC_le : oC.toNat ≤ (curC.toNat - bpC.toNat) + pi.toNat)
    (hloC : ∀ p < bpC.toNat, (bx.getD p 0#32).toNat < curC.toNat)
    (hhiC : bpC.toNat < nb.toNat → curC.toNat ≤ (bx.getD bpC.toNat 0#32).toNat)
    (hOkC : ∀ i < oC.toNat, MonoSliceOk srcPool (dTmC.getD i 0#32).toNat s.ptop.toNat ∧
      (srcPool.getD (dTmC.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSortedC : ∀ i < oC.toNat, MonoSorted srcPool (dTmC.getD i 0#32).toNat)
    (hSigC : SigOk srcPool dTmC dTsC oC.toNat)
    (hwordsC : monoTotalWords srcPool dTmC oC.toNat +
        tailWordSum srcPool srcTm curC.toNat s.tn.toNat +
        tailQWordSum srcPool qm ixS pi.toNat k.toNat ≤
      monoTotalWords srcPool srcTm s.tn.toNat + tailQWordSum srcPool qm ixS 0 k.toNat)
    (hSrcTC : ∀ t < oC.toNat,
      (∃ idx < s.tn.toNat, dTmC.getD t 0#32 = srcTm.getD idx 0#32) ∨
      (∃ qidx < s.qn.toNat, dTmC.getD t 0#32 = qm.getD qidx 0#32))
    (hevalC : ∀ σ : Nat → Bool,
      polyEval s.modW σ srcPool dTmC dTlC dThC oC.toNat =
        nonBxRangeSum s.modW σ srcPool srcTm srcTl srcTh bx nb.toNat 0 curC.toNat +
          polyEvalIdxOf s.modW σ srcPool qm qlS qhS ixS 0 pi.toNat)
    (hmC : (array (t := i32) (s.tm.getD (1 - s.tc.toNat) 0#64) dTmC ⋆
      array64 (s.ts.getD (1 - s.tc.toNat) 0#64) dTsC ⋆
      array64 (s.tl.getD (1 - s.tc.toNat) 0#64) dTlC ⋆
      array64 (s.th.getD (1 - s.tc.toNat) 0#64) dThC ⋆ Rro) mC)
    (hJN : ∀ (xs : Tup Val [i32, i32]) (mN : Mem 64),
      MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat nb.toNat k.toNat s.modW s.ptop.toNat
        srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
        (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
        (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
        dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
        (pi + 1#32).toNat xs.2.1.toNat bpC.toNat xs.1.toNat mN → JN xs mN) :
    wp Γ Q X (mergeProdQStepExpr cx nb
      (s.tm.getD s.tc.toNat 0#64) (s.ts.getD s.tc.toNat 0#64)
      (s.tl.getD s.tc.toNat 0#64) (s.th.getD s.tc.toNat 0#64)
      (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
      (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
      (s.pool.getD s.pc.toNat 0#64) s.bx s.tn a curC qmPtr oC curC bpC (JN, ())) mC := by
  rcases mc with ⟨htn_le, hqn_le, htcap30, hqcap32, hcap_sum, hnb_tn, hnb_bx, hinc,
    hqm_len, hqs_len, hixS_len, hMasks, hptop_le, hTmOk, hQmOk, hTmSorted, hQmSorted,
    hTmSig', hQmSig', hk_qn, hix_lt, hSort_qm, hSort_qs, hSort_ql, hSort_qh,
    hSort_nout, hSort_mlo, hSort_mhi, hdstTm_len, hdstTs_len, hdstTl_len, hdstTh_len,
    hsrcTm_len, hsrcTs_len, hsrcTl_len, hsrcTh_len, hqlS_cap, hqhS_cap, hRro⟩
  delta mergeProdQStepExpr
  refine wp_join_group (fun (_ : Tup Val []) mQ => mQ = mC) ?_ ?_
  · rintro JQ ⟨⟩ mQ hmQ
    subst mQ
    have hsubQ :=
      strictIncBelow_cur_sub_bp hinc hbpC_nb hcurC_tn hloC hhiC
    have hoC_lt : oC.toNat < s.tcap.toNat := by fast_omega
    have hoC_p1 : (oC + 1#32).toNat = oC.toNat + 1 :=
      bv32_succ_toNat (Nat.lt_of_le_of_lt hoC_lt (Nat.lt_trans htcap30 (by decide)))
    have ha_qm : a.toNat < qm.length := Nat.lt_of_lt_of_le ha_lt (le_trans hqn_le hqm_len)
    have ha_qs : a.toNat < qs.length := Nat.lt_of_lt_of_le ha_lt (le_trans hqn_le hqs_len)
    have ha_qlS : a.toNat < qlS.length := Nat.lt_of_lt_of_le ha_lt (le_trans hqn_le hqlS_cap)
    have ha_qhS : a.toNat < qhS.length := Nat.lt_of_lt_of_le ha_lt (le_trans hqn_le hqhS_cap)
    have hoC_dm : oC.toNat < dTmC.length := hdC1 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTm_len
    have hoC_ds : oC.toNat < dTsC.length := hdC2 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTs_len
    have hoC_dl : oC.toNat < dTlC.length := hdC3 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTl_len
    have hoC_dh : oC.toNat < dThC.length := hdC4 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTh_len
    rw [hRro, ← hSort_qm, ← hSort_qs, ← hSort_ql, ← hSort_qh]
      at hmC
    sym =>
      fsteps_nogrp
      ftactic =>
        change MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat
          nb.toNat k.toNat s.modW s.ptop.toNat srcPool srcTm qm
          ixS bx srcTl srcTh qlS qhS
          (s.tm.getD (1 - s.tc.toNat) 0#64)
          (s.ts.getD (1 - s.tc.toNat) 0#64)
          (s.tl.getD (1 - s.tc.toNat) 0#64)
          (s.th.getD (1 - s.tc.toNat) 0#64)
          dstTm0.length dstTs0.length dstTl0.length dstTh0.length
          Rro (pi + 1#32).toNat curC.toNat bpC.toNat
          (oC + 1#32).toNat _
        rw [hpip1, hoC_p1]
        refine merge_push_q_step (qs_a := qs.getD a.toNat 0#64)
          (ql_a := qlS.getD a.toNat 0#64)
          (qh_a := qhS.getD a.toNat 0#64) hQmOk hQmSorted hQmSig'
          ha_eq ha_lt rfl rfl rfl hdC1 hdC2 hdC3 hdC4 hpi_lt
          hbpC_nb hcurC_tn hoC_le hoC_dm hoC_ds hoC_dl hoC_dh hloC
          hhiC hOkC hSortedC hSigC hwordsC hSrcTC hevalC ?_
        rw [getD_eq_getElem qm 0#32 ha_qm,
          getD_eq_getElem qs 0#64 ha_qs,
          getD_eq_getElem qlS 0#64 ha_qlS,
          getD_eq_getElem qhS 0#64 ha_qhS, hRro]
        rw [hSort_qm, hSort_qs, hSort_ql, hSort_qh] at hmC
        framecalc
  · intro JQ hJQ
    sym =>
      peel_blocks; fstep; fstep
      · ftactic =>
          have hcur_lt_tn : curC.toNat < s.tn.toNat := by
            fast_omega
          have hcur_tm : curC.toNat < srcTm.length :=
            Nat.lt_of_lt_of_le hcur_lt_tn (le_trans htn_le hsrcTm_len)
          rw [hRro, ← hSort_ql, ← hSort_qh] at hmC
          sym =>
            fsteps_nogrp
            ftactic =>
              refine FC.Head.head_wp_call rfl (hMcmp _ _ _ _
                ⟨s.pool.getD s.pc.toNat 0#64, srcPool,
                  (srcTm.getD curC.toNat 0#32).toNat,
                  (qm.getD a.toNat 0#32).toNat,
                  array (t := i32)
                    (s.tm.getD (1 - s.tc.toNat) 0#64) dTmC ⋆
                  array64 (s.ts.getD (1 - s.tc.toNat) 0#64) dTsC ⋆
                  array64 (s.tl.getD (1 - s.tc.toNat) 0#64) dTlC ⋆
                  array64 (s.th.getD (1 - s.tc.toNat) 0#64) dThC ⋆
                  arCtxMem cx sSort ⋆
                  array (t := i32) (s.tm.getD s.tc.toNat 0#64)
                    srcTm ⋆
                  array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
                  array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
                  array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
                  array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆
                  array64 s.ql qlS ⋆ array64 s.qh qhS ⋆
                  array (t := i32) sSort.ix ixS ⋆
                  array (t := i32) s.bx bx ⋆ restM ⋆ R,
                  (by simp only [Arg.val]
                      exact qm_pool_ptr_eq
                        (s.pool.getD s.pc.toNat 0#64)
                        (s.pool.getD s.pc.toNat 0#64) srcTm
                        hcur_tm rfl),
                  hqm_ptr,
                  ⟨Nat.lt_of_lt_of_le
                    (hTmOk curC.toNat hcur_lt_tn).1.1 hptop_le,
                   le_trans (hTmOk curC.toNat hcur_lt_tn).1.2
                    hptop_le⟩,
                  ⟨Nat.lt_of_lt_of_le (hQmOk a.toNat ha_lt).1.1
                    hptop_le,
                   le_trans (hQmOk a.toNat ha_lt).1.2 hptop_le⟩,
                  (hTmOk curC.toNat hcur_lt_tn).2,
                  by rw [hSort_ql, hSort_qh] at hmC
                     exact sep_cast hmC (by ac_rfl),
                  fun cmp hcmp => ?_⟩)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsym : symListAt srcPool
                        (srcTm.getD curC.toNat 0#32).toNat =
                      symListAt srcPool
                        (qm.getD
                          (ixS.getD pi.toNat 0#32).toNat
                          0#32).toNat := by
                      rw [← ha_eq]; exact hcmp (by assumption)
                    refine wp_join_group (fun (_ : Tup Val []) mK =>
                        mK = mC ∧ ¬(bpC.toNat < nb.toNat ∧
                          (bx.getD bpC.toNat 0#32).toNat =
                            curC.toNat)) ?_ ?_
                    · rintro JK ⟨⟩ mK ⟨hmK_eq, hne⟩
                      subst mK
                      have hcur_tl : curC.toNat < srcTl.length :=
                        Nat.lt_of_lt_of_le hcur_lt_tn (le_trans htn_le hsrcTl_len)
                      have hcur_th : curC.toNat < srcTh.length :=
                        Nat.lt_of_lt_of_le hcur_lt_tn (le_trans htn_le hsrcTh_len)
                      have ha_qlS : a.toNat < qlS.length :=
                        Nat.lt_of_lt_of_le ha_lt (le_trans hqn_le hqlS_cap)
                      have ha_qhS : a.toNat < qhS.length :=
                        Nat.lt_of_lt_of_le ha_lt (le_trans hqn_le hqhS_cap)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine FC.Head.head_wp_call rfl ?_
                          refine hCadd _ mC _ _
                            ⟨sSort,
                              array (t := i32)
                                (s.pool.getD s.pc.toNat 0#64)
                                srcPool ⋆
                              array (t := i32)
                                (s.tm.getD s.tc.toNat 0#64)
                                srcTm ⋆
                              array64
                                (s.ts.getD s.tc.toNat 0#64)
                                srcTs ⋆
                              array64
                                (s.tl.getD s.tc.toNat 0#64)
                                srcTl ⋆
                              array64
                                (s.th.getD s.tc.toNat 0#64)
                                srcTh ⋆
                              array (t := i32) s.qm qm ⋆
                              array64 s.qs qs ⋆
                              array64 s.ql qlS ⋆
                              array64 s.qh qhS ⋆
                              array (t := i32) sSort.ix ixS ⋆
                              array (t := i32) s.bx bx ⋆
                              restM ⋆ R ⋆
                              array (t := i32)
                                (s.tm.getD (1 - s.tc.toNat) 0#64)
                                dTmC ⋆
                              array64
                                (s.ts.getD (1 - s.tc.toNat) 0#64)
                                dTsC ⋆
                              array64
                                (s.tl.getD (1 - s.tc.toNat) 0#64)
                                dTlC ⋆
                              array64
                                (s.th.getD (1 - s.tc.toNat) 0#64)
                                dThC,
                              (by rw [hSort_nout, hSort_mlo,
                                    hSort_mhi]
                                  exact hMasks),
                              by rw [← hSort_ql, ← hSort_qh]
                                 exact sep_cast hmC (by ac_rfl),
                              fun nl nh hcadd => ?_⟩
                          have hcadd' : coeff128 s.modW nl nh =
                              coeff128 s.modW
                                (srcTl.getD curC.toNat 0#64)
                                (srcTh.getD curC.toNat 0#64) +
                              coeff128 s.modW
                                (qlS.getD
                                  (ixS.getD pi.toNat 0#32).toNat
                                  0#64)
                                (qhS.getD
                                  (ixS.getD pi.toNat 0#32).toNat
                                  0#64) := by
                            rw [hSort_nout] at hcadd
                            simp only [Arg.val] at hcadd
                            rw [getD_eq_getElem srcTl 0#64 hcur_tl,
                              getD_eq_getElem srcTh 0#64 hcur_th,
                              ← ha_eq,
                              getD_eq_getElem qlS 0#64 ha_qlS,
                              getD_eq_getElem qhS 0#64 ha_qhS]
                            exact hcadd
                          have hcur_p1 :
                              (curC + 1#32).toNat =
                                curC.toNat + 1 :=
                            bv32_succ_toNat
                              (by have := s.tcap.isLt; fast_omega)
                          have hsubC := strictIncBelow_cur_sub_bp
                            hinc hbpC_nb hcurC_tn hloC hhiC
                          have hoC_lt : oC.toNat < s.tcap.toNat := by fast_omega
                          have hoC_p1 :
                              (oC + 1#32).toNat = oC.toNat + 1 :=
                            bv32_succ_toNat
                              (Nat.lt_of_le_of_lt hoC_lt (Nat.lt_trans htcap30 (by decide)))
                          refine wp_join_group
                            (fun (v : Tup Val [i32]) mO =>
                              v.1.toNat =
                                (if nl ≠ 0#64 ∨ nh ≠ 0#64 then oC.toNat + 1 else oC.toNat) ∧
                              (if nl ≠ 0#64 ∨ nh ≠ 0#64 then
                                array (t := i32)
                                  (s.tm.getD (1 - s.tc.toNat) 0#64)
                                  (dTmC.set oC.toNat
                                    (srcTm.getD curC.toNat 0#32)) ⋆
                                array64
                                  (s.ts.getD (1 - s.tc.toNat) 0#64)
                                  (dTsC.set oC.toNat
                                    (srcTs.getD curC.toNat 0#64)) ⋆
                                array64
                                  (s.tl.getD (1 - s.tc.toNat) 0#64)
                                  (dTlC.set oC.toNat nl) ⋆
                                array64
                                  (s.th.getD (1 - s.tc.toNat) 0#64)
                                  (dThC.set oC.toNat nh) ⋆
                                Rro
                               else
                                array (t := i32)
                                  (s.tm.getD (1 - s.tc.toNat) 0#64)
                                  dTmC ⋆
                                array64
                                  (s.ts.getD (1 - s.tc.toNat) 0#64)
                                  dTsC ⋆
                                array64
                                  (s.tl.getD (1 - s.tc.toNat) 0#64)
                                  dTlC ⋆
                                array64
                                  (s.th.getD (1 - s.tc.toNat) 0#64)
                                  dThC ⋆ Rro) mO) ?_ ?_
                          · rintro JO ⟨oO, ⟨⟩⟩ mO ⟨hoO, hmO⟩
                            dsimp only at hoO hmO
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                change MergeProdInv s.tn.toNat
                                  s.tn.toNat s.qn.toNat nb.toNat
                                  k.toNat s.modW s.ptop.toNat
                                  srcPool srcTm qm ixS bx srcTl
                                  srcTh qlS qhS
                                  (s.tm.getD (1 - s.tc.toNat) 0#64)
                                  (s.ts.getD (1 - s.tc.toNat) 0#64)
                                  (s.tl.getD (1 - s.tc.toNat) 0#64)
                                  (s.th.getD (1 - s.tc.toNat) 0#64)
                                  dstTm0.length dstTs0.length
                                  dstTl0.length dstTh0.length Rro
                                  (pi + 1#32).toNat
                                  (curC + 1#32).toNat bpC.toNat
                                  oO.toNat mO
                                rw [hpip1, hcur_p1, hoO]
                                exact merge_cadd_step hinc hnb_bx
                                  hTmOk hTmSorted hTmSig' hsym
                                  hcadd' hne hdC1 hdC2 hdC3 hdC4
                                  hpi_lt hbpC_nb hcur_lt_tn hoC_le
                                  (hdC1 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTm_len)
                                  (hdC2 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTs_len)
                                  (hdC3 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTl_len)
                                  (hdC4 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTh_len)
                                  rfl hloC hhiC hOkC
                                  hSortedC hSigC hwordsC hSrcTC
                                  hevalC hmO
                          · intro JO hJO
                            refine wp_join_group
                              (fun (_ : Tup Val []) mS' =>
                                (nl ≠ 0#64 ∨ nh ≠ 0#64) ∧
                                  mS' = mC) ?_ ?_
                            · rintro Js ⟨⟩ mS' ⟨hnz, hmS'_eq⟩
                              subst mS'
                              have hcur_ts :
                                  curC.toNat < srcTs.length :=
                                Nat.lt_of_lt_of_le hcur_lt_tn (le_trans htn_le hsrcTs_len)
                              have hoC_dm :
                                  oC.toNat < dTmC.length :=
                                hdC1 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTm_len
                              have hoC_ds :
                                  oC.toNat < dTsC.length :=
                                hdC2 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTs_len
                              have hoC_dl :
                                  oC.toNat < dTlC.length :=
                                hdC3 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTl_len
                              have hoC_dh :
                                  oC.toNat < dThC.length :=
                                hdC4 ▸ Nat.lt_of_lt_of_le hoC_lt hdstTh_len
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ⟨by simp only [hnz, ↓reduceIte]; exact hoC_p1, ?_⟩
                                  simp only [hnz, ↓reduceIte]
                                  rw [getD_eq_getElem srcTm 0#32
                                      hcur_tm,
                                    getD_eq_getElem srcTs 0#64
                                      hcur_ts, hRro]
                                  rw [hSort_ql, hSort_qh] at hmC
                                  framecalc
                            · intro Js hJs
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact ⟨Or.inl (by assumption), rfl⟩
                                · ftactic =>
                                    exact ⟨Or.inr (by assumption), rfl⟩
                                · ftactic =>
                                    have hl0 : nl = 0#64 := by assumption
                                    have hh0 : nh = 0#64 := by assumption
                                    have hzero :
                                        ¬(nl ≠ 0#64 ∨ nh ≠ 0#64) :=
                                      fun h => h.elim (fun h' => h' hl0) (fun h' => h' hh0)
                                    exact ⟨by simp only [hzero, ↓reduceIte], by
                                      simp only [hzero, ↓reduceIte, hRro]
                                      rw [hSort_ql, hSort_qh] at hmC
                                      exact sep_cast hmC (by ac_rfl)⟩
                    · intro JK hJK
                      sym =>
                        peel_blocks; fstep; fstep
                        · ftactic =>
                            have hbp_lt :
                                bpC.toNat < nb.toNat := by
                              fast_omega
                            have hbp_bx :
                                bpC.toNat < bx.length := by fast_omega
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact rfl
                              · ftactic =>
                                  refine ⟨rfl, fun ⟨_, heq⟩ => ?_⟩
                                  have hne_bv :
                                      ¬ bx[bpC.toNat]'hbp_bx =
                                        curC := by assumption
                                  rw [getD_eq_getElem bx 0#32
                                    hbp_bx] at heq
                                  exact hne_bv
                                    (BitVec.eq_of_toNat_eq heq)
                        · fsteps_nogrp
                          ftactic =>
                            have hbp_ge :
                                ¬ bpC.toNat < nb.toNat := by
                              fast_omega
                            exact ⟨rfl, fun ⟨h, _⟩ => hbp_ge h⟩
                · ftactic => exact rfl
      · fsteps_nogrp
        ftactic => exact rfl

private theorem merge_prod_cur_loop_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X)
    {cx qmPtr : BitVec 64} {nb k o cur bp pi a j : BitVec 32} {s sSort : ArCtxState}
    {srcPool srcTm dstTm0 qm ixS bx dTm : List (BitVec 32)}
    {srcTs srcTl srcTh dstTs0 dstTl0 dstTh0 qs qlS qhS dTs dTl dTh : List (BitVec 64)}
    {restM R Rro : Mem 64 → Prop} {Q : Post []} {X : XPost}
    {JExit JL : Cont [i32, i32, i32, i32]} {mL : Mem 64}
    (mc : MergeCtx cx nb k s sSort srcPool srcTm dstTm0 qm ixS bx
      srcTs srcTl srcTh dstTs0 dstTl0 dstTh0 qs qlS qhS restM R Rro)
    (hcur_j : cur.toNat ≤ j.toNat) (hj_tn : j.toNat ≤ s.tn.toNat)
    (ha_spec : pi.toNat < k.toNat →
      a = ixS.getD pi.toNat 0#32 ∧ a.toNat < s.qn.toNat ∧
      qmPtr = s.pool.getD s.pc.toNat 0#64 + BitVec.ofNat 64 (4 * (qm.getD a.toNat 0#32).toNat))
    (hjk_spec : pi.toNat = k.toNat → j = s.tn)
    (hd1 : dTm.length = dstTm0.length) (hd2 : dTs.length = dstTs0.length)
    (hd3 : dTl.length = dstTl0.length) (hd4 : dTh.length = dstTh0.length)
    (hpi_k : pi.toNat ≤ k.toNat) (hbp_nb : bp.toNat ≤ nb.toNat) (hcur_tn : cur.toNat ≤ s.tn.toNat)
    (ho_le : o.toNat ≤ (cur.toNat - bp.toNat) + pi.toNat)
    (hlo : ∀ p < bp.toNat, (bx.getD p 0#32).toNat < cur.toNat)
    (hhi : bp.toNat < nb.toNat → cur.toNat ≤ (bx.getD bp.toNat 0#32).toNat)
    (hOk : ∀ i < o.toNat, MonoSliceOk srcPool (dTm.getD i 0#32).toNat s.ptop.toNat ∧
      (srcPool.getD (dTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : ∀ i < o.toNat, MonoSorted srcPool (dTm.getD i 0#32).toNat)
    (hSig : SigOk srcPool dTm dTs o.toNat)
    (hwords : monoTotalWords srcPool dTm o.toNat +
        tailWordSum srcPool srcTm cur.toNat s.tn.toNat +
        tailQWordSum srcPool qm ixS pi.toNat k.toNat ≤
      monoTotalWords srcPool srcTm s.tn.toNat + tailQWordSum srcPool qm ixS 0 k.toNat)
    (hSrcT : ∀ t < o.toNat,
      (∃ idx < s.tn.toNat, dTm.getD t 0#32 = srcTm.getD idx 0#32) ∨
      (∃ qidx < s.qn.toNat, dTm.getD t 0#32 = qm.getD qidx 0#32))
    (heval : ∀ σ : Nat → Bool,
      polyEval s.modW σ srcPool dTm dTl dTh o.toNat =
        nonBxRangeSum s.modW σ srcPool srcTm srcTl srcTh bx nb.toNat 0 cur.toNat +
          polyEvalIdxOf s.modW σ srcPool qm qlS qhS ixS 0 pi.toNat)
    (hmL : (array (t := i32) (s.tm.getD (1 - s.tc.toNat) 0#64) dTm ⋆
      array64 (s.ts.getD (1 - s.tc.toNat) 0#64) dTs ⋆
      array64 (s.tl.getD (1 - s.tc.toNat) 0#64) dTl ⋆
      array64 (s.th.getD (1 - s.tc.toNat) 0#64) dTh ⋆ Rro) mL)
    (hExit : ∀ (xs : Tup Val [i32, i32, i32, i32]) (mE : Mem 64),
      (let (oE, curE, bpE, piE, _) := xs
       piE = k ∧ curE = s.tn ∧
       MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat nb.toNat k.toNat s.modW s.ptop.toNat
         srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
         (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
         (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
         dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
         piE.toNat curE.toNat bpE.toNat oE.toNat mE) → JExit xs mE)
    (hrecL : ∀ (n' : Nat) (ys : Tup Val [i32, i32, i32, i32]) (m' : Mem 64),
      n' < (k.toNat + 1) - pi.toNat →
      (let (o', cur', bp', pi', _) := ys
       n' = (k.toNat + 1) - pi'.toNat ∧
       MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat nb.toNat k.toNat s.modW s.ptop.toNat
         srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
         (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
         (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
         dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
         pi'.toNat cur'.toNat bp'.toNat o'.toNat m') → JL ys m') :
    wp Γ Q X (mergeProdCurLoopExpr cx nb k
      (s.tm.getD s.tc.toNat 0#64) (s.ts.getD s.tc.toNat 0#64)
      (s.tl.getD s.tc.toNat 0#64) (s.th.getD s.tc.toNat 0#64)
      (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
      (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
      (s.pool.getD s.pc.toNat 0#64) s.bx s.tn (JExit, ()) (JL, ())
      o cur bp pi a j qmPtr) mL := by
  have mc0 := mc
  rcases mc with ⟨htn_le, hqn_le, htcap30, hqcap32, hcap_sum, hnb_tn, hnb_bx, hinc,
    hqm_len, hqs_len, hixS_len, hMasks, hptop_le, hTmOk, hQmOk, hTmSorted, hQmSorted,
    hTmSig', hQmSig', hk_qn, hix_lt, hSort_qm, hSort_qs, hSort_ql, hSort_qh,
    hSort_nout, hSort_mlo, hSort_mhi, hdstTm_len, hdstTs_len, hdstTl_len, hdstTh_len,
    hsrcTm_len, hsrcTs_len, hsrcTl_len, hsrcTh_len, hqlS_cap, hqhS_cap, hRro⟩
  delta mergeProdCurLoopExpr
  refine wp_loop_group (fun crem (v : Tup Val [i32, i32, i32]) mC =>
      crem = j.toNat - v.2.1.toNat ∧ cur.toNat ≤ v.2.1.toNat ∧ v.2.1.toNat ≤ j.toNat ∧
      MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat nb.toNat k.toNat s.modW
        s.ptop.toNat srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
        (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
        (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
        dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
        pi.toNat v.2.1.toNat v.2.2.1.toNat v.1.toNat mC) ?_ ?_
  · intro JC crem ⟨oC, curC, bpC, ⟨⟩⟩ mC hrecC
      ⟨hcrem, hcur_C, hC_j, dTmC, dTsC, dTlC, dThC, hdC1, hdC2, hdC3, hdC4,
        _, hbpC_nb, hcurC_tn, hoC_le, hloC, hhiC,
        hOkC, hSortedC, hSigC, hwordsC, hSrcTC, hevalC, hmC⟩
    clear hd1 hd2 hd3 hd4 hbp_nb hcur_tn ho_le hlo hhi
      hOk hSorted hSig hwords hSrcT heval hmL dTm dTs dTl dTh
    dsimp only at hcrem hcur_C hC_j hbpC_nb hcurC_tn hoC_le hloC hhiC
    dsimp only at hOkC hSortedC hSigC hwordsC hSrcTC hevalC hmC
    sym =>
      peel_blocks; fstep; fstep
      · ftactic =>
          have hcurC_lt : curC.toNat < j.toNat := by
            fast_omega
          refine wp_join_group (fun (v : Tup Val [i32]) mE =>
              mE = mC ∧ curC.toNat ≤ v.1.toNat ∧ v.1.toNat ≤ j.toNat ∧
              (v.1.toNat < j.toNat →
                bpC.toNat < nb.toNat ∧ v.1 = bx.getD bpC.toNat 0#32) ∧
              (bpC.toNat < nb.toNat →
                v.1.toNat ≤ (bx.getD bpC.toNat 0#32).toNat)) ?_ ?_
          · rintro JE ⟨e, ⟨⟩⟩ mE ⟨hmE, hcur_e, he_j, he_lt, he_hi⟩
            subst mE
            dsimp only at hcur_e he_j he_lt he_hi
            refine wp_loop_group (fun irem (v : Tup Val [i32, i32]) mI =>
                irem = e.toNat - v.2.1.toNat ∧ curC.toNat ≤ v.2.1.toNat ∧
                v.2.1.toNat ≤ e.toNat ∧
                MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat nb.toNat k.toNat
                  s.modW s.ptop.toNat srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
                  (s.tm.getD (1 - s.tc.toNat) 0#64)
                  (s.ts.getD (1 - s.tc.toNat) 0#64)
                  (s.tl.getD (1 - s.tc.toNat) 0#64)
                  (s.th.getD (1 - s.tc.toNat) 0#64)
                  dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
                  pi.toNat v.2.1.toNat bpC.toNat v.1.toNat mI) ?_ ?_
            · intro JI irem ⟨oI, iI, ⟨⟩⟩ mI hrecI
                ⟨hirem, hcur_I, hiI_e, dTmI, dTsI, dTlI, dThI, hdI1, hdI2, hdI3,
                  hdI4, _, hbpI_nb, hiI_tn, hoI_le, hloI, hhiI, hOkI, hSortedI,
                  hSigI, hwordsI, hSrcTI, hevalI, hmI⟩
              clear hdC1 hdC2 hdC3 hdC4 hbpC_nb hcurC_tn
                hoC_le hloC hhiC hOkC hSortedC hSigC hwordsC hSrcTC hevalC hmC
                dTmC dTsC dTlC dThC
              dsimp only at hirem hcur_I hiI_e hbpI_nb hiI_tn hoI_le hloI hhiI
              dsimp only at hOkI hSortedI hSigI hwordsI hSrcTI hevalI hmI
              sym =>
                peel_blocks; fstep; fstep
                · ftactic =>
                    have hiI_lt : iI.toNat < e.toNat := by
                      fast_omega
                    have hhiI1 : bpC.toNat < nb.toNat →
                        iI.toNat + 1 ≤ (bx.getD bpC.toNat 0#32).toNat := fun h => by
                      have := he_hi h; fast_omega
                    have hsub := strictIncBelow_cur_sub_bp hinc hbpI_nb
                      (by fast_omega : iI.toNat + 1 ≤ _)
                      (fun p hp => Nat.lt_trans (hloI p hp) (Nat.lt_succ_self _))
                      hhiI1
                    have hbp_le_iI : bpC.toNat ≤ iI.toNat :=
                      (strictIncBelow_cur_sub_bp hinc hbpI_nb
                        (by fast_omega : iI.toNat ≤ _) hloI
                        (fun h => by have := he_hi h; fast_omega)).1
                    have hoI_lt_cap : oI.toNat < s.tcap.toNat := by fast_omega
                    have hiI_p1 : (iI + 1#32).toNat = iI.toNat + 1 :=
                      bv32_succ_toNat (Nat.lt_of_le_of_lt hiI_lt e.isLt)
                    have hoI_p1 : (oI + 1#32).toNat = oI.toNat + 1 :=
                      bv32_succ_toNat
                        (Nat.lt_of_le_of_lt hoI_lt_cap (Nat.lt_trans htcap30 (by decide)))
                    have hiI_tn : iI.toNat < s.tn.toNat :=
                      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hiI_lt he_j) hj_tn
                    have hiI_tm : iI.toNat < srcTm.length :=
                      Nat.lt_of_lt_of_le hiI_tn (le_trans htn_le hsrcTm_len)
                    have hiI_ts : iI.toNat < srcTs.length :=
                      Nat.lt_of_lt_of_le hiI_tn (le_trans htn_le hsrcTs_len)
                    have hiI_tl : iI.toNat < srcTl.length :=
                      Nat.lt_of_lt_of_le hiI_tn (le_trans htn_le hsrcTl_len)
                    have hiI_th : iI.toNat < srcTh.length :=
                      Nat.lt_of_lt_of_le hiI_tn (le_trans htn_le hsrcTh_len)
                    have hoI_dm : oI.toNat < dTmI.length :=
                      hdI1 ▸ Nat.lt_of_lt_of_le hoI_lt_cap hdstTm_len
                    have hoI_ds : oI.toNat < dTsI.length :=
                      hdI2 ▸ Nat.lt_of_lt_of_le hoI_lt_cap hdstTs_len
                    have hoI_dl : oI.toNat < dTlI.length :=
                      hdI3 ▸ Nat.lt_of_lt_of_le hoI_lt_cap hdstTl_len
                    have hoI_dh : oI.toNat < dThI.length :=
                      hdI4 ▸ Nat.lt_of_lt_of_le hoI_lt_cap hdstTh_len
                    rw [hRro] at hmI
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hrecI (e.toNat - (iI + 1#32).toNat)
                          (oI + 1#32, iI + 1#32, ⟨⟩) _
                          (by rw [hiI_p1]; fast_omega)
                          ⟨rfl, by rw [hiI_p1]; fast_omega, by rw [hiI_p1]; fast_omega, ?_⟩
                        rw [hiI_p1, hoI_p1]
                        exact merge_copy_step hinc hnb_bx hTmOk hTmSorted hTmSig'
                          hdI1 hdI2 hdI3 hdI4 hpi_k hbpI_nb (by fast_omega) hoI_le
                          hoI_dm hloI hhiI1 hOkI hSortedI hSigI hwordsI hSrcTI
                          hevalI
                          (getD_eq_getElem srcTm 0#32 hiI_tm).symm
                          (getD_eq_getElem srcTs 0#64 hiI_ts).symm
                          (getD_eq_getElem srcTl 0#64 hiI_tl).symm
                          (getD_eq_getElem srcTh 0#64 hiI_th).symm
                          hoI_ds hoI_dl hoI_dh (by rw [hRro]; framecalc)
                · ftactic =>
                    have hi_eq : iI = e := BitVec.eq_of_toNat_eq
                      (by fast_omega)
                    subst hi_eq
                    have hminv : MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat
                        nb.toNat k.toNat s.modW s.ptop.toNat srcPool srcTm qm ixS bx
                        srcTl srcTh qlS qhS
                        (s.tm.getD (1 - s.tc.toNat) 0#64)
                        (s.ts.getD (1 - s.tc.toNat) 0#64)
                        (s.tl.getD (1 - s.tc.toNat) 0#64)
                        (s.th.getD (1 - s.tc.toNat) 0#64)
                        dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
                        pi.toNat iI.toNat bpC.toNat oI.toNat mI :=
                      ⟨dTmI, dTsI, dTlI, dThI, hdI1, hdI2, hdI3, hdI4, hpi_k,
                        hbpI_nb, hiI_tn, hoI_le, hloI, hhiI, hOkI, hSortedI,
                        hSigI, hwordsI, hSrcTI, hevalI, hmI⟩
                    refine wp_join_group (fun (v : Tup Val [i32, i32]) mN =>
                        mN = mI ∧
                        v.1.toNat =
                          (if iI.toNat < j.toNat then iI.toNat + 1 else j.toNat) ∧
                        v.2.1.toNat =
                          (if iI.toNat < j.toNat then bpC.toNat + 1
                           else bpC.toNat)) ?_ ?_
                    · rintro JN ⟨cur', bp', ⟨⟩⟩ mN ⟨hmN, hcur'_eq, hbp'_eq⟩
                      subst mN
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hrecC (j.toNat - cur'.toNat) (oI, cur', bp', ⟨⟩) mI
                            (by rw [hcur'_eq]; split <;> fast_omega)
                            ⟨rfl, by rw [hcur'_eq]; split <;> fast_omega,
                              by rw [hcur'_eq]; split <;> fast_omega, ?_⟩
                          rw [hcur'_eq, hbp'_eq]
                          exact merge_skip_bx_step hinc hnb_bx hj_tn he_j hminv
                            (fun h => ⟨(he_lt h).1,
                              (congrArg BitVec.toNat (he_lt h).2).symm⟩)
                    · intro JN hJN
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hlt : iI.toNat < j.toNat := by
                              fast_omega
                            have hbp_lt : bpC.toNat < nb.toNat := (he_lt hlt).1
                            have hep1 : (iI + 1#32).toNat = iI.toNat + 1 :=
                              bv32_succ_toNat (by have := j.isLt; fast_omega)
                            have hbp1 : (bpC + 1#32).toNat = bpC.toNat + 1 :=
                              bv32_succ_toNat (by have := nb.isLt; fast_omega)
                            exact ⟨rfl, by simp only [hlt, ↓reduceIte]; exact hep1,
                              by simp only [hlt, ↓reduceIte]; exact hbp1⟩
                        · ftactic =>
                            have hnlt : ¬ iI.toNat < j.toNat := by
                              fast_omega
                            exact ⟨rfl, by simp only [hnlt, ↓reduceIte],
                              by simp only [hnlt, ↓reduceIte]⟩
            · intro JI hJI
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hJI (e.toNat - curC.toNat) (oC, curC, ⟨⟩) mC
                    ⟨rfl, le_refl _, hcur_e, dTmC, dTsC, dTlC, dThC, hdC1, hdC2,
                      hdC3, hdC4, hpi_k, hbpC_nb, hcurC_tn, hoC_le, hloC, hhiC,
                      hOkC, hSortedC, hSigC, hwordsC, hSrcTC, hevalC, hmC⟩
          · intro JE hJE
            rw [hRro] at hmC
            sym =>
              peel_blocks; fstep; fstep
              · ftactic =>
                  have hbp_lt : bpC.toNat < nb.toNat := by
                    fast_omega
                  have hbp_bx : bpC.toNat < bx.length := by fast_omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hbx_lt : (bx[bpC.toNat]'hbp_bx).toNat < j.toNat := by
                          fast_omega
                        have hbx_eq : bx[bpC.toNat]'hbp_bx =
                            bx.getD bpC.toNat 0#32 :=
                          (getD_eq_getElem bx 0#32 hbp_bx).symm
                        exact ⟨rfl, by rw [hbx_eq]; exact hhiC hbp_lt,
                          le_of_lt hbx_lt, fun _ => ⟨hbp_lt, hbx_eq⟩,
                          fun _ => by rw [hbx_eq]; exact le_refl _⟩
                    · ftactic =>
                        have hbx_ge : j.toNat ≤ (bx.getD bpC.toNat 0#32).toNat := by
                          rw [getD_eq_getElem bx 0#32 hbp_bx]
                          fast_omega
                        exact ⟨rfl, le_of_lt hcurC_lt, le_refl _,
                          fun h => absurd h (Nat.lt_irrefl _), fun _ => hbx_ge⟩
              · fsteps_nogrp
                ftactic =>
                  have hbp_eq : bpC.toNat = nb.toNat := by
                    fast_omega
                  exact ⟨rfl, le_of_lt hcurC_lt, le_refl _,
                    fun h => absurd h (Nat.lt_irrefl _), fun h => by fast_omega⟩
      · ftactic =>
          have hC_eq : curC = j := BitVec.eq_of_toNat_eq
            (by fast_omega)
          subst hC_eq
          sym =>
            fstep; fstep
            · fsteps_nogrp
              ftactic =>
                have hpi_eq : pi = k := by assumption
                have hjk_eq : curC = s.tn := hjk_spec (by rw [hpi_eq])
                exact ⟨hpi_eq, hjk_eq, dTmC, dTsC, dTlC, dThC, hdC1, hdC2, hdC3,
                  hdC4, hpi_k, hbpC_nb, hcurC_tn, hoC_le, hloC, hhiC, hOkC,
                  hSortedC, hSigC, hwordsC, hSrcTC, hevalC, hmC⟩
            · ftactic =>
                have hpi_ne : ¬ pi = k := by assumption
                have hpi_lt : pi.toNat < k.toNat :=
                  Nat.lt_of_le_of_ne hpi_k fun h =>
                    hpi_ne (BitVec.eq_of_toNat_eq h)
                obtain ⟨ha_eq, ha_lt, hqm_ptr⟩ := ha_spec hpi_lt
                have hpip1 : (pi + 1#32).toNat = pi.toNat + 1 :=
                  bv32_succ_toNat (by fast_omega)
                refine wp_join_group (fun (v : Tup Val [i32, i32]) mN =>
                    MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat nb.toNat k.toNat
                      s.modW s.ptop.toNat srcPool srcTm qm ixS bx srcTl srcTh qlS
                      qhS (s.tm.getD (1 - s.tc.toNat) 0#64)
                      (s.ts.getD (1 - s.tc.toNat) 0#64)
                      (s.tl.getD (1 - s.tc.toNat) 0#64)
                      (s.th.getD (1 - s.tc.toNat) 0#64)
                      dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
                      (pi + 1#32).toNat v.2.1.toNat bpC.toNat v.1.toNat mN) ?_ ?_
                · rintro JN ⟨oN, curN, ⟨⟩⟩ mN hinvN
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hrecL ((k.toNat + 1) - (pi + 1#32).toNat)
                        (oN, curN, bpC, pi + 1#32, ⟨⟩) mN
                        (by rw [hpip1]; fast_omega) ⟨rfl, hinvN⟩
                · intro JN hJN
                  apply_kernel_wp_change (mergeProdQStepExpr cx nb
                    (s.tm.getD s.tc.toNat 0#64) (s.ts.getD s.tc.toNat 0#64)
                    (s.tl.getD s.tc.toNat 0#64) (s.th.getD s.tc.toNat 0#64)
                    (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
                    (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
                    (s.pool.getD s.pc.toNat 0#64) s.bx s.tn a curC qmPtr oC curC bpC (JN, ()))
                  exact merge_prod_q_step_wp Γ hMcmp hCadd mc0 hpi_lt ha_eq ha_lt hqm_ptr hpip1
                    hdC1 hdC2 hdC3 hdC4 hbpC_nb hcurC_tn hoC_le hloC hhiC hOkC hSortedC hSigC
                    hwordsC hSrcTC hevalC hmC hJN
  · intro JC hJC
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJC (j.toNat - cur.toNat) (o, cur, bp, ⟨⟩) mL
          ⟨rfl, le_refl _, hcur_j, dTm, dTs, dTl, dTh, hd1, hd2, hd3, hd4,
            hpi_k, hbp_nb, hcur_tn, ho_le, hlo, hhi, hOk, hSorted, hSig,
            hwords, hSrcT, heval, hmL⟩

public theorem ar_merge_products_wp (Γ : T.Env)
    (hSort : ∀ xs m Q X, arSortCombineSpec xs m Q X → Γ "ar_sort_combine" [i64] [i32] xs m Q X)
    (hGallop : ∀ xs m Q X, arGallopSpec xs m Q X →
      Γ "ar_gallop" [i64, i64, i32, i32, i64] [i32] xs m Q X)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X) :
    ∀ xs m Q X, arMergeProductsSpec xs m Q X → Func.wp Γ ar_merge_products_body xs m Q X := by
  rintro ⟨cx, nb, ⟨⟩⟩ m Q X hSpec
  dsimp only [arMergeProductsSpec] at hSpec
  rcases hSpec with ⟨s, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1,
    qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip, R, hSpec⟩
  rcases hSpec with ⟨hpc, htc, htn_le, hqn_le, hptop_cap, htcap30, hqcap32, hcap_sum,
    hnb_tn, hnb_bx, hinc,
    htm0_len, htm1_len, hts0_len, htl0_len, hth0_len, hts1_len, htl1_len, hth1_len,
    hp0_len, hp1_len, hqm_len, hqs_len, hql_len, hqh_len, hix_len, hix2_len,
    hMasks, hTmOk, hQmOk, hTmSorted, hQmSorted, hTmSig, hQmSig, hm, hQ⟩
  have hptop_le : s.ptop.toNat ≤ (if s.pc.toNat = 0 then pool0 else pool1).length := by
    split
    · exact le_trans hptop_cap hp0_len
    · exact le_trans hptop_cap hp1_len
  unfold Func.wp ar_merge_products_body
  refine FC.Head.head_wp_call rfl (hSort ⟨cx, ⟨⟩⟩ m _ X
    ⟨s, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1,
      qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip, R,
      hpc, hqn_le, hqcap32, hp0_len, hp1_len, hqm_len, hqs_len, hql_len, hqh_len,
      hix_len, hix2_len, hMasks,
      (fun i hi => ⟨⟨Nat.lt_of_lt_of_le (hQmOk i hi).1.1 hptop_le,
        le_trans (hQmOk i hi).1.2 hptop_le⟩, (hQmOk i hi).2⟩),
      hm,
      fun k sSort qlS qhS ixS ix2S mS hk_qn hqlS_len hqhS_len hixS_len hix2S_len
        hix_ptrs hsSort hix_lt hix_nd hq_eval hmS => ?_⟩)
  let srcPool := if s.pc.toNat = 0 then pool0 else pool1
  let srcTm := if s.tc.toNat = 0 then tm0 else tm1
  let srcTs := if s.tc.toNat = 0 then ts0 else ts1
  let srcTl := if s.tc.toNat = 0 then tl0 else tl1
  let srcTh := if s.tc.toNat = 0 then th0 else th1
  let dstTm0 := if s.tc.toNat = 0 then tm1 else tm0
  let dstTs0 := if s.tc.toNat = 0 then ts1 else ts0
  let dstTl0 := if s.tc.toNat = 0 then tl1 else tl0
  let dstTh0 := if s.tc.toNat = 0 then th1 else th0
  have hSort_pc : sSort.pc = s.pc := by rw [hsSort]
  have hSort_tc : sSort.tc = s.tc := by rw [hsSort]
  have hSort_tn : sSort.tn = s.tn := by rw [hsSort]
  have hSort_pool : sSort.pool = s.pool := by rw [hsSort]
  have hSort_tm : sSort.tm = s.tm := by rw [hsSort]
  have hSort_ts : sSort.ts = s.ts := by rw [hsSort]
  have hSort_tl : sSort.tl = s.tl := by rw [hsSort]
  have hSort_th : sSort.th = s.th := by rw [hsSort]
  have hSort_qm : sSort.qm = s.qm := by rw [hsSort]
  have hSort_qs : sSort.qs = s.qs := by rw [hsSort]
  have hSort_ql : sSort.ql = s.ql := by rw [hsSort]
  have hSort_qh : sSort.qh = s.qh := by rw [hsSort]
  have hSort_bx : sSort.bx = s.bx := by rw [hsSort]
  have hSort_nout : sSort.modW = s.modW := by rw [hsSort]; rfl
  have hSort_mlo : sSort.mlo = s.mlo := by rw [hsSort]
  have hSort_mhi : sSort.mhi = s.mhi := by rw [hsSort]
  obtain ⟨restM, hmS_eq, hfocM⟩ := tqMem_merge_focus sSort tm0 tm1 ts0 tl0 th0 ts1 tl1 th1
    pool0 pool1 qm qs qlS qhS ixS ix2S bx vqOff vq vqSkip
    (by rw [hSort_pc]; exact hpc) (by rw [hSort_tc]; exact htc)
  have hmS0 : (arCtxMem cx sSort ⋆ (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
      array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
      array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆ array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
      array (t := i32) (s.tm.getD (1 - s.tc.toNat) 0#64) dstTm0 ⋆
      array64 (s.ts.getD (1 - s.tc.toNat) 0#64) dstTs0 ⋆
      array64 (s.tl.getD (1 - s.tc.toNat) 0#64) dstTl0 ⋆
      array64 (s.th.getD (1 - s.tc.toNat) 0#64) dstTh0 ⋆
      array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql qlS ⋆ array64 s.qh qhS ⋆
      array (t := i32) sSort.ix ixS ⋆ array (t := i32) s.bx bx ⋆ restM ⋆ R)) mS := by
    have h' : ((tMem sSort tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem sSort qm qs qlS qhS ixS ix2S bx vqOff vq vqSkip) ⋆ (arCtxMem cx sSort ⋆ R)) mS :=
      sep_cast hmS (by ac_rfl)
    rw [hmS_eq] at h'
    simp only [hSort_pc, hSort_tc, hSort_pool, hSort_tm, hSort_ts, hSort_tl, hSort_th,
      hSort_qm, hSort_qs, hSort_ql, hSort_qh, hSort_bx] at h'
    exact sep_cast h' (by dsimp only [srcPool, srcTm, srcTs, srcTl, srcTh,
      dstTm0, dstTs0, dstTl0, dstTh0]; ac_rfl)
  clear hmS
  have hdstTm_len : s.tcap.toNat ≤ dstTm0.length := by dsimp only [dstTm0]; split <;> assumption
  have hdstTs_len : s.tcap.toNat ≤ dstTs0.length := by dsimp only [dstTs0]; split <;> assumption
  have hdstTl_len : s.tcap.toNat ≤ dstTl0.length := by dsimp only [dstTl0]; split <;> assumption
  have hdstTh_len : s.tcap.toNat ≤ dstTh0.length := by dsimp only [dstTh0]; split <;> assumption
  have hsrcTm_len : s.tcap.toNat ≤ srcTm.length := by dsimp only [srcTm]; split <;> assumption
  have hsrcTs_len : s.tcap.toNat ≤ srcTs.length := by dsimp only [srcTs]; split <;> assumption
  have hsrcTl_len : s.tcap.toNat ≤ srcTl.length := by dsimp only [srcTl]; split <;> assumption
  have hsrcTh_len : s.tcap.toNat ≤ srcTh.length := by dsimp only [srcTh]; split <;> assumption
  have hqlS_cap : s.qcap.toNat ≤ qlS.length := by rw [hqlS_len]; exact hql_len
  have hqhS_cap : s.qcap.toNat ≤ qhS.length := by rw [hqhS_len]; exact hqh_len
  have hTmSig' : SigOk srcPool srcTm srcTs s.tn.toNat := hTmSig
  have hQmSig' : SigOk srcPool qm qs s.qn.toNat := hQmSig
  have hdidx : (s.tc ^^^ 1#32).toNat = 1 - s.tc.toNat := by
    rcases bv32_lt2_cases htc with h0 | h0 <;> rw [h0] <;> decide
  have hs_tc_lt : sSort.tc.toNat < 2 := by rw [hSort_tc]; exact htc
  have hs_pc_lt : sSort.pc.toNat < 2 := by rw [hSort_pc]; exact hpc
  let Rro : Mem 64 → Prop :=
    arCtxMem cx sSort ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
    array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
    array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
    array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆ array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
    array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql qlS ⋆ array64 s.qh qhS ⋆
    array (t := i32) sSort.ix ixS ⋆ array (t := i32) s.bx bx ⋆ restM ⋆ R
  have hRro : Rro = arCtxMem cx sSort ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
    array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
    array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
    array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆ array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
    array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql qlS ⋆ array64 s.qh qhS ⋆
    array (t := i32) sSort.ix ixS ⋆ array (t := i32) s.bx bx ⋆ restM ⋆ R := rfl
  dsimp only
  apply_kernel_wp_change (mergeProdHdrExpr cx nb k)
  refine merge_prod_load_hdr_wp Γ hs_tc_lt hs_pc_lt hmS0 ?_
  clear hmS0
  intro hmS_fold
  simp only [hSort_tm, hSort_ts, hSort_tl, hSort_th, hSort_pool,
    hSort_tc, hdidx, hSort_pc, hSort_bx, hSort_tn]
  delta mergeProdOuterExpr
  refine wp_join_group (fun (v : Tup Val [i32, i32, i32, i32]) mE =>
      v.2.2.2.1 = k ∧ v.2.1 = s.tn ∧
      MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat nb.toNat k.toNat s.modW s.ptop.toNat
        srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
        (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
        (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
        dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
        v.2.2.2.1.toNat v.2.1.toNat v.2.2.1.toNat v.1.toNat mE)
    ?_ ?_
  · rintro JExit ⟨o, cur, bp, pi, ⟨⟩⟩ mE ⟨hpi_k_eq, hcur_tn_eq, dTm, dTs, dTl, dTh,
        hd1, hd2, hd3, hd4, _, hbp, _, ho_le, _, hhi,
        hOk, hSorted, hSig, hwords, hSrcT, heval, hmE⟩
    dsimp only at hpi_k_eq hcur_tn_eq hbp ho_le hhi hOk hSorted hSig hwords hSrcT heval hmE
    subst hpi_k_eq hcur_tn_eq
    have hbp_eq : bp.toNat = nb.toNat := merge_bx_all_visited hinc hbp hhi
    have ho_sum : o.toNat ≤ (s.tn.toNat - nb.toNat) + s.qn.toNat := by fast_omega
    rw [hRro] at hmE
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i hmF
        let sF : ArCtxState := { sSort with tc := sSort.tc ^^^ 1#32, tn := o }
        have hsF_ok : ArCtxLengthsOk sF := by
          have h := sep_has_pure_l (arCtxMem_has_lengths cx sSort) _ hmS_fold
          simp only [arCtxLengthsOk_iff] at h ⊢
          exact h
        have hsF_ctx : (sSort.toArCtx.set_tc (s.tc ^^^ 1#32)).set_tn o = sF.toArCtx := by
          rw [← hSort_tc, toArCtx_set_tc, toArCtx_set_tn]
        rw [hsF_ctx, ← arCtxMem_eq_bytes hsF_ok] at hmF
        have hfoc' := hfocM sF dTm dTs dTl dTh rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl
          (by dsimp only [dstTm0] at hd1; rw [hSort_tc]; exact hd1)
          (by dsimp only [dstTs0] at hd2; rw [hSort_tc]; exact hd2)
          (by dsimp only [dstTl0] at hd3; rw [hSort_tc]; exact hd3)
          (by dsimp only [dstTh0] at hd4; rw [hSort_tc]; exact hd4)
        simp only [hSort_pc, hSort_tc, hSort_pool, hSort_tm, hSort_ts, hSort_tl, hSort_th,
          hSort_qm, hSort_qs, hSort_ql, hSort_qh, hSort_bx] at hfoc'
        have hwords_done : monoTotalWords srcPool dTm o.toNat ≤
            monoTotalWords srcPool srcTm s.tn.toNat +
              monoTotalWords srcPool qm s.qn.toNat := by
          simp only [tailWordSum_nil, tailQWordSum_nil, Nat.add_zero] at hwords
          exact le_trans hwords (Nat.add_le_add_left (tailQWordSum_zero_le hix_nd hix_lt) _)
        have hSb_done : ∀ bd : Nat, SymsBound srcPool srcTm s.tn.toNat bd →
            SymsBound srcPool qm s.qn.toNat bd → SymsBound srcPool dTm o.toNat bd := by
          intro bd hSbT hSbQ i hi x hx
          rcases hSrcT i hi with ⟨idx, hidx, heq⟩ | ⟨qidx, hqidx, heq⟩
          · rw [heq] at hx; exact hSbT idx hidx x hx
          · rw [heq] at hx; exact hSbQ qidx hqidx x hx
        have heval_done : ∀ σ : Nat → Bool,
            polyEval s.modW σ srcPool dTm dTl dTh o.toNat =
              nonBxTermSum s.modW σ srcPool srcTm srcTl srcTh bx nb.toNat s.tn.toNat +
                polyEval s.modW σ srcPool qm ql qh s.qn.toNat := fun σ => by
          rw [heval σ, hq_eval σ]; rfl
        have hsF_tc : sF.tc.toNat = 1 - s.tc.toNat := by
          dsimp only [sF]; rw [hSort_tc]; exact hdidx
        have hsF_eq :
            sF = { s with tc := sF.tc, tn := sF.tn, ix := sF.ix, ix2 := sF.ix2 } := by
          dsimp only [sF]; rw [hsSort]
        have hixS_swap : (sF.ix = s.ix ∧ sF.ix2 = s.ix2 ∧
              ixS.length = ix.length ∧ ix2S.length = ix2.length) ∨
            (sF.ix = s.ix2 ∧ sF.ix2 = s.ix ∧
              ixS.length = ix2.length ∧ ix2S.length = ix.length) :=
          hix_ptrs
        refine hQ sF
          (if s.tc.toNat = 0 then tm0 else dTm) (if s.tc.toNat = 0 then dTm else tm1)
          (if s.tc.toNat = 0 then ts0 else dTs) (if s.tc.toNat = 0 then tl0 else dTl)
          (if s.tc.toNat = 0 then th0 else dTh) (if s.tc.toNat = 0 then dTs else ts1)
          (if s.tc.toNat = 0 then dTl else tl1) (if s.tc.toNat = 0 then dTh else th1)
          qlS qhS ixS ix2S _ hsF_tc ho_sum
          (le_trans ho_sum hcap_sum) hsF_eq ?_ ?_ ?_ ?_ ?_ ?_
          ?_ ?_ hqlS_len hqhS_len hixS_swap hixS_len hix2S_len ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · split <;> simp only [dstTm0, *, ↓reduceIte] at hd1 ⊢ <;> first | rfl | exact hd1
        · split <;> simp only [dstTm0, *, ↓reduceIte] at hd1 ⊢ <;> first | rfl | exact hd1
        · split <;> simp only [dstTs0, *, ↓reduceIte] at hd2 ⊢ <;> first | rfl | exact hd2
        · split <;> simp only [dstTl0, *, ↓reduceIte] at hd3 ⊢ <;> first | rfl | exact hd3
        · split <;> simp only [dstTh0, *, ↓reduceIte] at hd4 ⊢ <;> first | rfl | exact hd4
        · split <;> simp only [dstTs0, *, ↓reduceIte] at hd2 ⊢ <;> first | rfl | exact hd2
        · split <;> simp only [dstTl0, *, ↓reduceIte] at hd3 ⊢ <;> first | rfl | exact hd3
        · split <;> simp only [dstTh0, *, ↓reduceIte] at hd4 ⊢ <;> first | rfl | exact hd4
        · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        · by_cases ht : s.tc.toNat = 0
          · simp only [ht, ↓reduceIte]; exact hOk
          · simp only [ht, ↓reduceIte]; exact hOk
        · by_cases ht : s.tc.toNat = 0
          · simp only [ht, ↓reduceIte]; exact hSorted
          · simp only [ht, ↓reduceIte]; exact hSorted
        · by_cases ht : s.tc.toNat = 0
          · simp only [ht, ↓reduceIte]; exact hSig
          · simp only [ht, ↓reduceIte]; exact hSig
        · by_cases ht : s.tc.toNat = 0
          · simp only [ht, ↓reduceIte, srcTm, sF] at hwords_done ⊢; exact hwords_done
          · simp only [ht, ↓reduceIte, srcTm, sF] at hwords_done ⊢; exact hwords_done
        · intro bd hSbT hSbQ
          by_cases ht : s.tc.toNat = 0
          · simp only [ht, ↓reduceIte, srcTm, sF] at hSbT hSb_done ⊢; exact hSb_done bd hSbT hSbQ
          · simp only [ht, ↓reduceIte, srcTm, sF] at hSbT hSb_done ⊢; exact hSb_done bd hSbT hSbQ
        · by_cases ht : s.tc.toNat = 0
          · simp only [ht, ↓reduceIte, srcTm, srcTl, srcTh, sF] at heval_done ⊢; exact heval_done
          · simp only [ht, ↓reduceIte, srcTm, srcTl, srcTh, sF] at heval_done ⊢; exact heval_done
        · have hsep_eq : (arCtxMem cx sF ⋆
              tMem sF (if s.tc.toNat = 0 then tm0 else dTm)
                (if s.tc.toNat = 0 then dTm else tm1)
                (if s.tc.toNat = 0 then ts0 else dTs) (if s.tc.toNat = 0 then tl0 else dTl)
                (if s.tc.toNat = 0 then th0 else dTh) (if s.tc.toNat = 0 then dTs else ts1)
                (if s.tc.toNat = 0 then dTl else tl1) (if s.tc.toNat = 0 then dTh else th1)
                pool0 pool1 ⋆
              qMem sF qm qs qlS qhS ixS ix2S bx vqOff vq vqSkip ⋆ R) =
            (arCtxMem cx sF ⋆ (tMem sF (if s.tc.toNat = 0 then tm0 else dTm)
                (if s.tc.toNat = 0 then dTm else tm1)
                (if s.tc.toNat = 0 then ts0 else dTs) (if s.tc.toNat = 0 then tl0 else dTl)
                (if s.tc.toNat = 0 then th0 else dTh) (if s.tc.toNat = 0 then dTs else ts1)
                (if s.tc.toNat = 0 then dTl else tl1) (if s.tc.toNat = 0 then dTh else th1)
                pool0 pool1 ⋆
              qMem sF qm qs qlS qhS ixS ix2S bx vqOff vq vqSkip) ⋆ R) := by ac_rfl
          rw [hsep_eq, hfoc']
          by_cases ht : s.tc.toNat = 0 <;>
            · simp only [ht, ↓reduceIte, sF, srcPool, srcTm, srcTs, srcTl, srcTh] at hmF ⊢
              exact sep_cast hmF (by ac_rfl)
  · intro JExit hExit
    change s.ptop.toNat ≤ srcPool.length at hptop_le
    change ∀ i < s.tn.toNat, MonoSliceOk srcPool (srcTm.getD i 0#32).toNat s.ptop.toNat ∧
      (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 at hTmOk
    change ∀ i < s.qn.toNat, MonoSliceOk srcPool (qm.getD i 0#32).toNat s.ptop.toNat ∧
      (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 at hQmOk
    change ∀ i < s.tn.toNat, MonoSorted srcPool (srcTm.getD i 0#32).toNat at hTmSorted
    change ∀ i < s.qn.toNat, MonoSorted srcPool (qm.getD i 0#32).toNat at hQmSorted
    clear_value srcPool srcTm srcTs srcTl srcTh dstTm0 dstTs0 dstTl0 dstTh0 Rro
    clear hm hsSort hmS_eq hfocM hQ hTmSig hQmSig
      hpc htc hptop_cap hqlS_len hqhS_len
      htm0_len htm1_len hts0_len htl0_len hth0_len hts1_len htl1_len hth1_len
      hp0_len hp1_len hql_len hqh_len hix_len hix2_len hix2S_len
      hix_ptrs hix_nd hq_eval hdidx hs_tc_lt hs_pc_lt hSort
      hSort_pc hSort_tc hSort_tn hSort_pool hSort_tm hSort_ts hSort_tl hSort_th
      tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ix ix2 ix2S vqOff vq vqSkip ql qh
    refine wp_loop_group (fun prem (v : Tup Val [i32, i32, i32, i32]) mL =>
        prem = (k.toNat + 1) - v.2.2.2.1.toNat ∧
        MergeProdInv s.tn.toNat s.tn.toNat s.qn.toNat nb.toNat k.toNat s.modW s.ptop.toNat
          srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
          (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
          (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
          dstTm0.length dstTs0.length dstTl0.length dstTh0.length Rro
          v.2.2.2.1.toNat v.2.1.toNat v.2.2.1.toNat v.1.toNat mL) ?_ ?_
    · intro JL prem ⟨o, cur, bp, pi, ⟨⟩⟩ mL hrecL ⟨hprem, dTm, dTs, dTl, dTh,
          hd1, hd2, hd3, hd4, hpi_k, hbp_nb, hcur_tn, ho_le, hlo, hhi,
          hOk, hSorted, hSig, hwords, hSrcT, heval, hmL⟩
      dsimp only at hprem hpi_k hbp_nb hcur_tn ho_le hlo hhi hOk hSorted hSig hwords hSrcT heval hmL
      clear hmS_fold
      sym =>
        peel_blocks; fstep; fstep
        · ftactic =>
            refine wp_join_group (fun (v : Tup Val [i32, i32, i64]) mA =>
                mA = mL ∧ cur.toNat ≤ v.2.1.toNat ∧ v.2.1.toNat ≤ s.tn.toNat ∧
                (pi.toNat < k.toNat →
                  v.1 = ixS.getD pi.toNat 0#32 ∧ v.1.toNat < s.qn.toNat ∧
                  v.2.2.1 = s.pool.getD s.pc.toNat 0#64 +
                    BitVec.ofNat 64 (4 * (qm.getD v.1.toNat 0#32).toNat)) ∧
                (pi.toNat = k.toNat → v.2.1 = s.tn)) ?_ ?_
            · rintro JA ⟨a, j, qmPtr, ⟨⟩⟩ mA ⟨hmA, hcur_j, hj_tn, ha_spec, hjk_spec⟩
              dsimp only at hmA hcur_j hj_tn ha_spec hjk_spec
              subst mA
              have mc : MergeCtx cx nb k s sSort srcPool srcTm dstTm0 qm ixS bx
                  srcTs srcTl srcTh dstTs0 dstTl0 dstTh0 qs qlS qhS restM R Rro :=
                ⟨htn_le, hqn_le, htcap30, hqcap32, hcap_sum, hnb_tn, hnb_bx, hinc,
                  hqm_len, hqs_len, hixS_len, hMasks, hptop_le, hTmOk, hQmOk,
                  hTmSorted, hQmSorted, hTmSig', hQmSig', hk_qn, hix_lt,
                  hSort_qm, hSort_qs, hSort_ql, hSort_qh, hSort_nout, hSort_mlo, hSort_mhi,
                  hdstTm_len, hdstTs_len, hdstTl_len, hdstTh_len,
                  hsrcTm_len, hsrcTs_len, hsrcTl_len, hsrcTh_len, hqlS_cap, hqhS_cap, hRro⟩
              apply_kernel_wp_change (mergeProdCurLoopExpr cx nb k
                (s.tm.getD s.tc.toNat 0#64) (s.ts.getD s.tc.toNat 0#64)
                (s.tl.getD s.tc.toNat 0#64) (s.th.getD s.tc.toNat 0#64)
                (s.tm.getD (1 - s.tc.toNat) 0#64) (s.ts.getD (1 - s.tc.toNat) 0#64)
                (s.tl.getD (1 - s.tc.toNat) 0#64) (s.th.getD (1 - s.tc.toNat) 0#64)
                (s.pool.getD s.pc.toNat 0#64) s.bx s.tn (JExit, ()) (JL, ())
                o cur bp pi a j qmPtr)
              exact merge_prod_cur_loop_wp Γ hMcmp hCadd mc hcur_j hj_tn ha_spec hjk_spec
                hd1 hd2 hd3 hd4 hpi_k hbp_nb hcur_tn ho_le hlo hhi hOk hSorted hSig hwords
                hSrcT heval hmL hExit fun n' ys m' hn' hinv' =>
                  hrecL n' ys m' (by rw [hprem]; exact hn') hinv'
            · intro JA hJA
              have hmL_u := hmL; rw [hRro, ← hSort_qm] at hmL_u
              sym =>
                peel_blocks; fstep; fstep
                · ftactic =>
                    have hpi_lt : pi.toNat < k.toNat := by
                      fast_omega
                    have hpi_ix : pi.toNat < ixS.length := by fast_omega
                    have ha_lt : (ixS[pi.toNat]'hpi_ix).toNat < s.qn.toNat := by
                      rw [← getD_eq_getElem ixS 0#32 hpi_ix]; exact hix_lt pi.toNat hpi_lt
                    have ha_qm : (ixS[pi.toNat]'hpi_ix).toNat < qm.length := by fast_omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine FC.Head.head_wp_call rfl (hGallop _ _ _ _
                          ⟨srcTm, srcPool,
                            (qm.getD (ixS.getD pi.toNat 0#32).toNat 0#32).toNat,
                            arCtxMem cx sSort ⋆ array (t := i32) s.qm qm ⋆
                              array (t := i32) sSort.ix ixS ⋆
                              array (t := i32) (s.tm.getD (1 - s.tc.toNat) 0#64) dTm ⋆
                              array64 (s.ts.getD (1 - s.tc.toNat) 0#64) dTs ⋆
                              array64 (s.tl.getD (1 - s.tc.toNat) 0#64) dTl ⋆
                              array64 (s.th.getD (1 - s.tc.toNat) 0#64) dTh ⋆
                              array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆
                              array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
                              array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
                              array64 s.qs qs ⋆ array64 s.ql qlS ⋆ array64 s.qh qhS ⋆
                              array (t := i32) s.bx bx ⋆ restM ⋆ R,
                            hcur_tn, Nat.le_trans htn_le hsrcTm_len,
                            (by simp only [Arg.val]
                                rw [getD_eq_getElem ixS 0#32 hpi_ix,
                                  getD_eq_getElem qm 0#32 ha_qm,
                                  bv64_sw_mul4_eq]),
                            (by rw [getD_eq_getElem ixS 0#32 hpi_ix]
                                exact ⟨Nat.lt_of_lt_of_le (hQmOk _ ha_lt).1.1 hptop_le,
                                  le_trans (hQmOk _ ha_lt).1.2 hptop_le⟩),
                            (by rw [getD_eq_getElem ixS 0#32 hpi_ix]; exact (hQmOk _ ha_lt).2),
                            (fun i hi => ⟨⟨Nat.lt_of_lt_of_le (hTmOk i hi).1.1 hptop_le,
                              le_trans (hTmOk i hi).1.2 hptop_le⟩, (hTmOk i hi).2⟩),
                            (by dsimp only [Arg.val]
                                rw [hRro] at hmL
                                exact sep_cast hmL (by ac_rfl)),
                            fun j hcur_j hj_tn => ?_⟩)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            simp only [Arg.val] at hcur_j hj_tn
                            refine ⟨rfl, hcur_j, hj_tn,
                              fun _ => ⟨(getD_eq_getElem ixS 0#32 hpi_ix).symm, ha_lt, ?_⟩,
                              fun h => absurd hpi_lt (by rw [h]; exact Nat.lt_irrefl _)⟩
                            rw [getD_eq_getElem qm 0#32 ha_qm, bv64_sw_mul4_eq]
                · fsteps_nogrp
                  ftactic =>
                    have hpi_eq : pi.toNat = k.toNat := by
                      fast_omega
                    exact ⟨rfl, hcur_tn, le_refl _,
                      fun h => absurd h (by fast_omega), fun _ => rfl⟩
    · intro JL hJL
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJL (k.toNat + 1) (0#32, 0#32, 0#32, 0#32, ⟨⟩) mS ⟨rfl, dstTm0,
            dstTs0, dstTl0, dstTh0, rfl, rfl, rfl, rfl, Nat.zero_le _, Nat.zero_le _,
            Nat.zero_le _, Nat.zero_le _, fun _ hp => absurd hp (Nat.not_lt_zero _),
            fun _ => Nat.zero_le _, fun _ ht => absurd ht (Nat.not_lt_zero _),
            fun _ ht => absurd ht (Nat.not_lt_zero _), sigOk_empty _ _ _,
            (by simp only [BitVec.toNat_zero, tailWordSum_zero, monoTotalWords, List.range_zero,
              List.foldl_nil, Nat.zero_add]; exact le_refl _),
            (fun _ h0 => absurd h0 (Nat.not_lt_zero _)),
            (fun _ => by
              simp only [nonBxRangeSum, polyEval, polyEvalRange, polyEvalIdxOf]; rfl),
            by rw [hRro]; framecalc⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
