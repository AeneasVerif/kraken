/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalOp01Proofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntEvalOp26Proofs`: Profile B Arithmetic Opcode (`op ∈ 2..6`) WP Proofs

Proves `eval_step_op26_wp` (`ADD`, `SUB`, `NEG`, `MUL`, `POW`) (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

private theorem int_eval_addsub_stk {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' tm' tc' bnPool' : List (BitVec 64)} {w neg_b : BitVec 64}
    (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit) (htm'L : tm'.length = unit)
    (htcL : tcoef.length = unit) (htc'L : tc'.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hbp'L : bnPool'.length = 4 * unit) (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hwf' : IntStateWf unit hdr' pool tm' tc' bnPool')
    (hext' : IntExtends hdr pool tmon tcoef bnPool hdr' pool tm' tc' bnPool')
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat)
    (hsp' : (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1)
    (hstk' : ∀ s < (hdr.getD 2 0#64).toNat - 2,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (htop : ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx hdr' pool tm' tc' bnPool' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) -
            intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)
        else
          intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) +
            intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1))
    (hop : (neg_b = 0#64 ∧ (w &&& 255#64).toNat = 2) ∨ (neg_b = 1#64 ∧ (w &&& 255#64).toNat = 3))
    {α : Type} [CommRing α] (ctx : Context α) :
    intStkList ctx hdr' pool tm' tc' bnPool' (hdr'.getD 2 0#64).toNat =
      rpnStepK ctx w.toNat (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat) := by
  have hsp1 : (hdr'.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 2) + 1 := by omega
  have hstk0 : intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat =
      intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1) ::
      intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) ::
      intStkList ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) := by
    conv => lhs; rw [show (hdr.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 2) + 2 by omega]
    simp only [intStkList, show (hdr.getD 2 0#64).toNat - 2 + 1 = (hdr.getD 2 0#64).toNat - 1
      by omega]
  have htl := intStkList_ext hwf hpL hpL htmL htm'L htcL htc'L hbpL hbp'L hext' hwf' ctx
    ((hdr.getD 2 0#64).toNat - 2) (by omega) (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨rfl, hop2⟩ | ⟨rfl, hop3⟩
  · rw [hsp1, (rpnStepK_op_ring ctx w _).2.2.1 hop2 _ _ _ hstk0]; simp only [intStkList]
    rw [htl]; congr 1; simpa using htop ctx
  · rw [hsp1, (rpnStepK_op_ring ctx w _).2.2.2.1 hop3 _ _ _ hstk0]; simp only [intStkList]
    rw [htl]; congr 1; simpa using htop ctx

private theorem int_eval_unop_stk {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tm' tc' bnPool' : List (BitVec 64)} {w : BitVec 64}
    (hpL : pool.length = 3 * unit) (hp'L : pool'.length = 3 * unit)
    (htmL : tmon.length = unit) (htm'L : tm'.length = unit)
    (htcL : tcoef.length = unit) (htc'L : tc'.length = unit)
    (hbpL : bnPool.length = 4 * unit) (hbp'L : bnPool'.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hwf' : IntStateWf unit hdr' pool' tm' tc' bnPool')
    (hext' : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tm' tc' bnPool')
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hsp' : hdr'.getD 2 0#64 = hdr.getD 2 0#64)
    (hstk' : ∀ s < (hdr.getD 2 0#64).toNat - 1,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (hop : ((w &&& 255#64).toNat = 4 ∧ ∀ {α : Type} [CommRing α] (ctx : Context α),
          intStkDen ctx hdr' pool' tm' tc' bnPool' ((hdr.getD 2 0#64).toNat - 1) =
            - intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ∨
      ((w &&& 255#64).toNat = 6 ∧ ∀ {α : Type} [CommRing α] (ctx : Context α),
          intStkDen ctx hdr' pool' tm' tc' bnPool' ((hdr.getD 2 0#64).toNat - 1) =
            intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1) ^
              (w >>> 8#64).toNat))
    {α : Type} [CommRing α] (ctx : Context α) :
    intStkList ctx hdr' pool' tm' tc' bnPool' (hdr'.getD 2 0#64).toNat =
      rpnStepK ctx w.toNat (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat) := by
  have hspEq : (hdr.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 1) + 1 := by omega
  have hstk0 : intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat =
      intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1) ::
      intStkList ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1) := by
    conv => lhs; rw [hspEq]; simp only [intStkList]
  have htl := intStkList_ext hwf hpL hp'L htmL htm'L htcL htc'L hbpL hbp'L hext' hwf' ctx
    ((hdr.getD 2 0#64).toNat - 1) (by omega) (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨hop4, htop⟩ | ⟨hop6, htop⟩
  · rw [hsp', (rpnStepK_op_ring ctx w _).2.2.2.2.1 hop4 _ _ hstk0]
    conv => lhs; rw [hspEq]; simp only [intStkList]; rw [htop ctx, htl]
  · rw [hsp', (rpnStepK_op_ring ctx w _).2.2.2.2.2.2 hop6 _ _ hstk0]
    conv => lhs; rw [hspEq]; simp only [intStkList]; rw [htop ctx, htl]

private structure EvalCoreCtx (Γ : Env) (work unit w allow_cert : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (R : Mem 64 → Prop) (mem : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec
  hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec
  hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec
  hPow : Γ.Has "crp_int_op_pow" intOpPowSpec
  hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
    bnPool bnA bnB bnOut ⋆ R) mem
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hideal : IntIdealSound hdr pool tmon tcoef bnPool
  hfail : Q (0#64, ()) mem
  hQ : IntEvalStepQ work unit w allow_cert hdr pool tmon tcoef bnPool R Q

private structure EvalOp5PostCtx (work unit w allow_cert : BitVec 64)
    (hdr pool tmon tcoef bnPool
      hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1 bnOut1 : List (BitVec 64))
    (R Rh1 : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htmL : tmon.length = unit.toNat
  htcL : tcoef.length = unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hp1L : pool1.length = 3 * unit.toNat
  htm1L : tm1.length = unit.toNat
  htc1L : tc1.length = unit.toNat
  hbp1L : bnPool1.length = 4 * unit.toNat
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hideal : IntIdealSound hdr pool tmon tcoef bnPool
  hwf1 : IntStateWf unit.toNat hdr1 pool1 tm1 tc1 bnPool1
  hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bnPool1
  hext1 : IntExtends hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1
  hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat
  hsp1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64
  hns1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64
  hstk1 : ∀ s < (hdr.getD 2 0#64).toNat,
    hdr1.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
    hdr1.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
    hdr1.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64
  h56 : (hdr1.getD 5 0#64).toNat + (hdr1.getD 6 0#64).toNat ≤ (hdr1.getD 1 0#64).toNat
  hop5 : (w &&& 255#64).toNat = 5
  hden : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 (hdr1.getD 5 0#64).toNat
      (hdr1.getD 6 0#64).toNat) =
    intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) *
      intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)
  hre1 : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rh1) m' →
    (IntWorkMem work unit.toNat hdr' pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
      bnPool1 bnA1 bnB1 bnOut1 ⋆ R) m'
  hQ : IntEvalStepQ work unit w allow_cert hdr pool tmon tcoef bnPool R Q

public theorem eval_step_op26_wp (Γ : Env)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec)
    (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec)
    (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat) (hopLt7 : (w &&& 255#64).toNat < 7)
    (hspec : intEvalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem hm
      (fun h => absurd rfl h)
  have hctx : EvalCoreCtx Γ work unit w allow_cert hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut R mem Q :=
    ⟨hAdd, hNeg, hMul, hPow, hm, hwf, hideal, hfail, hQ⟩
  clear hAdd hNeg hMul hPow hm hwf hideal hfail hQ
  unfold Func.wp crp_int_eval_step_body
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep
    · -- op == 2 (ADD)
      tactic =>
        have hop2 : (w &&& 255#64).toNat = 2 := by
          rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
        have hwm := hctx.hm; have hwf := hctx.hwf
        have hideal : IntIdealSound hdr pool tmon tcoef bnPool := hctx.hideal
        have hAdd := hctx.hAdd
        sym =>
          fcall hAdd using hwm
          rename_i r hdr' tm' tc' tmpM' tmpC' ix' ix2' bnPool' bnA' bnB' bnOut' m' hpost
          fsteps_nogrp
          tactic =>
            refine hctx.hQ r hdr' pool tm' tc' tmpM' tmpC' ix' ix2' bnPool' bnA' bnB' bnOut'
              m' hm fun hr => ?_
            obtain ⟨hsp2, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
            obtain ⟨_, hpL, htmL, htcL, _, _, _, _, hbpL, _, _, _, _, _, _⟩ :=
              intWorkMem_to_sep hwm
            obtain ⟨_, _, htm'L, htc'L, _, _, _, _, hbp'L, _, _, _, _, _, _⟩ :=
              intWorkMem_to_sep hm
            exact ⟨hwf', hideal', hext', fun _ => ⟨hns', int_eval_addsub_stk hpL htmL htm'L
              htcL htc'L hbpL hbp'L hctx.hwf hwf' hext' hsp2 hsp' hstk' htop
              (Or.inl ⟨rfl, hop2⟩)⟩⟩
    · fstep; fstep
      · -- op == 3 (SUB)
        tactic =>
          have hop3 : (w &&& 255#64).toNat = 3 := by
            rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
          have hwm := hctx.hm; have hwf := hctx.hwf
          have hideal : IntIdealSound hdr pool tmon tcoef bnPool := hctx.hideal
          have hAdd := hctx.hAdd
          sym =>
            fcall hAdd using hwm
            rename_i r hdr' tm' tc' tmpM' tmpC' ix' ix2' bnPool' bnA' bnB' bnOut' m' hpost
            fsteps_nogrp
            tactic =>
              refine hctx.hQ r hdr' pool tm' tc' tmpM' tmpC' ix' ix2' bnPool' bnA' bnB' bnOut'
                m' hm fun hr => ?_
              obtain ⟨hsp2, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
              obtain ⟨_, hpL, htmL, htcL, _, _, _, _, hbpL, _, _, _, _, _, _⟩ :=
                intWorkMem_to_sep hwm
              obtain ⟨_, _, htm'L, htc'L, _, _, _, _, hbp'L, _, _, _, _, _, _⟩ :=
                intWorkMem_to_sep hm
              exact ⟨hwf', hideal', hext', fun _ => ⟨hns', int_eval_addsub_stk hpL htmL htm'L
                htcL htc'L hbpL hbp'L hctx.hwf hwf' hext' hsp2 hsp' hstk' htop
                (Or.inr ⟨rfl, hop3⟩)⟩⟩
      · fstep; fstep
        · -- op == 4 (NEG)
          tactic =>
            have hop4 : (w &&& 255#64).toNat = 4 := by
              rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
            have hwm := hctx.hm; have hwf := hctx.hwf
            have hideal : IntIdealSound hdr pool tmon tcoef bnPool := hctx.hideal
            have hNeg := hctx.hNeg
            sym =>
              fcall hNeg using hwm
              rename_i r hdr' tm' tc' bnPool' bnOut' m' hpost
              fsteps_nogrp
              tactic =>
                refine hctx.hQ r hdr' pool tm' tc' tmpMon tmpCoef ix ix2 bnPool' bnA bnB
                  bnOut' m' hm fun hr => ?_
                obtain ⟨hsp1, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
                obtain ⟨_, hpL, htmL, htcL, _, _, _, _, hbpL, _, _, _, _, _, _⟩ :=
                  intWorkMem_to_sep hwm
                obtain ⟨_, _, htm'L, htc'L, _, _, _, _, hbp'L, _, _, _, _, _, _⟩ :=
                  intWorkMem_to_sep hm
                exact ⟨hwf', hideal', hext', fun _ => ⟨hns', int_eval_unop_stk hpL hpL htmL
                  htm'L htcL htc'L hbpL hbp'L hctx.hwf hwf' hext' hsp1 hsp' hstk'
                  (Or.inl ⟨hop4, htop⟩)⟩⟩
        · fstep; fstep
          · -- op == 5 (MUL)
            tactic =>
              have hop5 : (w &&& 255#64).toNat = 5 := by
                rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
              obtain ⟨hhL, hpL, htmL, htcL, hbpL, _, _, Rhdr, hsepH, hreH⟩ :=
                intWorkMem_split_hdr hctx.hm
              have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hctx.hwf.2.2.2.2.2.2.1
              clear hopGe2 hopLt7 hc
              sym =>
                    fsteps_nogrp
                    · tactic => exact hctx.hfail
                    · ftactic =>
                        have hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat := by
                          rw [bv64_getElem_getD0 hdr (by omega : 16 / 8 < hdr.length) rfl] at hc
                          change ¬(hdr.getD 2 0#64).toNat < 2 at hc; omega
                        generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
                        have hsEq : sp = hdr.getD 2 0#64 :=
                          hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
                        have hiAB : ((64#64 + sp - 2#64) * 8#64).toNat / 8 =
                            64 + ((hdr.getD 2 0#64).toNat - 2) := by
                          rw [hsEq]; exact bv64_slot_idx 64 2 _ (by omega) hsp2 hspLe
                        have hiAL : ((128#64 + sp - 2#64) * 8#64).toNat / 8 =
                            128 + ((hdr.getD 2 0#64).toNat - 2) := by
                          rw [hsEq]; exact bv64_slot_idx 128 2 _ (by omega) hsp2 hspLe
                        have hiAI : ((192#64 + sp - 2#64) * 8#64).toNat / 8 =
                            192 + ((hdr.getD 2 0#64).toNat - 2) := by
                          rw [hsEq]; exact bv64_slot_idx 192 2 _ (by omega) hsp2 hspLe
                        have hiBB : ((64#64 + sp - 1#64) * 8#64).toNat / 8 =
                            64 + ((hdr.getD 2 0#64).toNat - 1) := by
                          rw [hsEq]; exact bv64_slot_idx 64 1 _ (by omega) (by omega) hspLe
                        have hiBL : ((128#64 + sp - 1#64) * 8#64).toNat / 8 =
                            128 + ((hdr.getD 2 0#64).toNat - 1) := by
                          rw [hsEq]; exact bv64_slot_idx 128 1 _ (by omega) (by omega) hspLe
                        have hiBI : ((192#64 + sp - 1#64) * 8#64).toNat / 8 =
                            192 + ((hdr.getD 2 0#64).toNat - 1) := by
                          rw [hsEq]; exact bv64_slot_idx 192 1 _ (by omega) (by omega) hspLe
                        have hiABLt : ((64#64 + sp - 2#64) * 8#64).toNat / 8 < hdr.length := by
                          rw [hiAB]; omega
                        have hiALLt : ((128#64 + sp - 2#64) * 8#64).toNat / 8 < hdr.length := by
                          rw [hiAL]; omega
                        have hiAILt : ((192#64 + sp - 2#64) * 8#64).toNat / 8 < hdr.length := by
                          rw [hiAI]; omega
                        have hiBBLt : ((64#64 + sp - 1#64) * 8#64).toNat / 8 < hdr.length := by
                          rw [hiBB]; omega
                        have hiBLLt : ((128#64 + sp - 1#64) * 8#64).toNat / 8 < hdr.length := by
                          rw [hiBL]; omega
                        have hiBILt : ((192#64 + sp - 1#64) * 8#64).toNat / 8 < hdr.length := by
                          rw [hiBI]; omega
                        clear hc hsV
                      fsteps_nogrp
                      ftactic =>
                        have hwm := hctx.hm; have hwf := hctx.hwf; have hMul := hctx.hMul
                        have hideal : IntIdealSound hdr pool tmon tcoef bnPool := hctx.hideal
                        have habnd : (hdr[((64#64 + sp - 2#64) * 8#64).toNat / 8]'hiABLt).toNat +
                            (hdr[((128#64 + sp - 2#64) * 8#64).toNat / 8]'hiALLt).toNat ≤
                            (hdr.getD 1 0#64).toNat := by
                          rw [bv64_getElem_getD0 hdr hiABLt hiAB,
                              bv64_getElem_getD0 hdr hiALLt hiAL]
                          exact (hwf.2.2.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 2)
                            (by omega)).1
                        have hbbnd : (hdr[((64#64 + sp - 1#64) * 8#64).toNat / 8]'hiBBLt).toNat +
                            (hdr[((128#64 + sp - 1#64) * 8#64).toNat / 8]'hiBLLt).toNat ≤
                            (hdr.getD 1 0#64).toNat := by
                          rw [bv64_getElem_getD0 hdr hiBBLt hiBB,
                              bv64_getElem_getD0 hdr hiBLLt hiBL]
                          exact (hwf.2.2.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1)
                            (by omega)).1
                        clear hsepH hreH
                      fcall hMul using hwm
                      rename_i r1 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1
                        bnOut1 mem1 hmulP
                      fsteps_nogrp
                      · tactic =>
                          exact hctx.hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1
                            bnA1 bnB1 bnOut1 mem1 hm (fun h => absurd rfl h)
                      · ftactic =>
                          obtain ⟨hwf1, hideal1, hext1, hsp1, hns1, hstk1, _, h56, hden1⟩ :=
                            hmulP hc
                          obtain ⟨hh1L, hp1L, htm1L, htc1L, hbp1L, _, _, Rh1, hsep1, hre1⟩ :=
                            intWorkMem_split_hdr hm
                          have hden1' : ∀ {α : Type} [CommRing α] (ctx : Context α),
                              polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1
                                (hdr1.getD 5 0#64).toNat (hdr1.getD 6 0#64).toNat) =
                              intStkDen ctx hdr pool tmon tcoef bnPool
                                  ((hdr.getD 2 0#64).toNat - 2) *
                                intStkDen ctx hdr pool tmon tcoef bnPool
                                  ((hdr.getD 2 0#64).toNat - 1) := fun ctx => by
                            have h := hden1 ctx
                            rw [bv64_getElem_getD0 hdr hiABLt hiAB,
                              bv64_getElem_getD0 hdr hiALLt hiAL,
                              bv64_getElem_getD0 hdr hiBBLt hiBB,
                              bv64_getElem_getD0 hdr hiBLLt hiBL] at h
                            exact h
                          have hpctx : EvalOp5PostCtx work unit w allow_cert hdr pool tmon tcoef
                              bnPool hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1 bnA1 bnB1
                              bnOut1 R Rh1 Q :=
                            ⟨hpL, htmL, htcL, hbpL, hp1L, htm1L, htc1L, hbp1L, hctx.hwf,
                              hctx.hideal, hwf1, hideal1, hext1, hsp2, hsp1, hns1, hstk1, h56,
                              hop5, hden1', hre1, hctx.hQ⟩
                          have hiAB1 : ((64#64 + sp - 2#64) * 8#64).toNat / 8 < hdr1.length := by
                            rw [hiAB]; omega
                          have hiAL1 : ((128#64 + sp - 2#64) * 8#64).toNat / 8 < hdr1.length := by
                            rw [hiAL]; omega
                          have hiAI1 : ((192#64 + sp - 2#64) * 8#64).toNat / 8 < hdr1.length := by
                            rw [hiAI]; omega
                          clear hm hwm hwf hideal hMul habnd hbbnd hmulP hwf1 hideal1 hext1 hsp1
                            hns1 hstk1 h56 hden1 hden1' hp1L htm1L htc1L hbp1L hre1 hctx hc hop5
                        fsteps_nogrp
                        tactic =>
                          rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ mF pk4 hpk4 _ hmF
                          have hpk1' : pk1 = hdr1.set 2 (hdr.getD 2 0#64 - 1#64) := by
                            rw [hpk1, hsEq]
                          have hg5_pk1 : pk1[5]'(by rw [hpk1']; simp [hh1L]) =
                              hdr1.getD 5 0#64 := by
                            rw [bv64_getElem_getD0 pk1 (by rw [hpk1']; simp [hh1L]) rfl, hpk1',
                              bv64_getD_set_ne _ _ _ _ (by omega)]
                          have hpk2' : pk2 = (hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
                              (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64) := by
                            rw [hpk2, hiAB, hg5_pk1, hpk1']
                          have hg6_pk2 : pk2[6]'(by rw [hpk2']; simp [hh1L]) =
                              hdr1.getD 6 0#64 := by
                            rw [bv64_getElem_getD0 pk2 (by rw [hpk2']; simp [hh1L]) rfl, hpk2',
                              bv64_getD_set_ne _ _ _ _ (by omega),
                              bv64_getD_set_ne _ _ _ _ (by omega)]
                          have hpk3' : pk3 = ((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
                              (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).set
                              (128 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 6 0#64) := by
                            rw [hpk3, hiAL, hg6_pk2, hpk2']
                          have hpk4' : pk4 = (((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
                              (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).set
                              (128 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 6 0#64)).set
                              (192 + ((hdr.getD 2 0#64).toNat - 2))
                              (hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 |||
                               hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
                            rw [hpk4, hpk3', bv64_getElem_getD0 hdr hiAILt hiAI,
                              bv64_getElem_getD0 hdr hiBILt hiBI, hiAI]
                          have hwmF := hpctx.hre1 pk4 mF (by rw [hpk4']; simp [hh1L]) hmF
                          have hpost := int_eval_op5_post hh1L hpctx.hpL hpctx.hp1L hpctx.htmL
                            hpctx.htcL hpctx.htm1L hpctx.htc1L hpctx.hbpL hpctx.hbp1L hpctx.hwf
                            hpctx.hideal hpctx.hwf1 hpctx.hideal1 hpctx.hext1 hpctx.hsp2
                            hpctx.hsp1 hpctx.hns1 hpctx.hstk1 hpctx.h56 rfl rfl hpctx.hden hpk4'
                          refine hpctx.hQ 1#64 pk4 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 bnPool1
                            bnA1 bnB1 bnOut1 mF hwmF fun _ =>
                            ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => ⟨hpost.2.2.2.1,
                              fun {α} _ ctx => ?_⟩⟩
                          have hspEq : (hdr.getD 2 0#64).toNat =
                              ((hdr.getD 2 0#64).toNat - 2) + 2 := by have := hpctx.hsp2; omega
                          have hstk0 : intStkList ctx hdr pool tmon tcoef bnPool
                              (hdr.getD 2 0#64).toNat =
                              intStkDen ctx hdr pool tmon tcoef bnPool
                                ((hdr.getD 2 0#64).toNat - 1) ::
                              intStkDen ctx hdr pool tmon tcoef bnPool
                                ((hdr.getD 2 0#64).toNat - 2) ::
                              intStkList ctx hdr pool tmon tcoef bnPool
                                ((hdr.getD 2 0#64).toNat - 2) := by
                            conv => lhs; rw [hspEq]; simp only [intStkList]
                            rw [show (hdr.getD 2 0#64).toNat - 2 + 1 =
                                (hdr.getD 2 0#64).toNat - 1 by have := hpctx.hsp2; omega]
                          rw [hpost.2.2.2.2 ctx,
                            (rpnStepK_op_ring ctx w _).2.2.2.2.2.1 hpctx.hop5 _ _ _ hstk0]
          · -- op == 6 (POW, since 2 <= op < 7 and op != 2,3,4,5)
            fstep; fstep
            tactic =>
              have hop6 : (w &&& 255#64).toNat = 6 := by
                rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
              have hwm := hctx.hm; have hwf := hctx.hwf
              have hideal : IntIdealSound hdr pool tmon tcoef bnPool := hctx.hideal
              have hPow := hctx.hPow
              sym =>
                fcall hPow using hwm
                rename_i r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bnPool' bnA' bnB' bnOut'
                  m' hpost
                fsteps_nogrp
                tactic =>
                  refine hctx.hQ r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bnPool' bnA' bnB'
                    bnOut' m' hm fun hr => ?_
                  obtain ⟨hsp1, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
                  obtain ⟨_, hpL, htmL, htcL, _, _, _, _, hbpL, _, _, _, _, _, _⟩ :=
                    intWorkMem_to_sep hwm
                  obtain ⟨_, hp'L, htm'L, htc'L, _, _, _, _, hbp'L, _, _, _, _, _, _⟩ :=
                    intWorkMem_to_sep hm
                  exact ⟨hwf', hideal', hext', fun _ => ⟨hns', int_eval_unop_stk hpL hp'L
                    htmL htm'L htcL htc'L hbpL hbp'L hctx.hwf hwf' hext' hsp1 hsp' hstk'
                    (Or.inr ⟨hop6, fun ctx => by
                      simpa [BitVec.ushiftRight_eq'] using htop ctx⟩)⟩⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
