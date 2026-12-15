/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Parse
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Basic
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Soundness Proof for `kissat_activate_literal`
(`Proofs.Parse.kissat_activate_literal`)

Verifies `Src.Parse.kissat_activate_literal_body` against `Spec.Parse.activateLiteralSpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Parse
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem activateHdr_self (h : FullHdr) :
    activateHdr h h.unassigned h.q_last h.q_first h.q_cur_stamp
      h.q_search_idx h.q_search_stamp h.heap_len = h := by
  cases h; rfl

private theorem activateHdr_eq_set_hl (h : FullHdr) (unass ql qf qcs qsi qss : BitVec 64) :
    activateHdr h unass ql qf qcs qsi qss h.heap_len =
      (((((h.set_unassigned unass).set_q_last ql).set_q_first qf).set_q_cur_stamp
        qcs).set_q_search_idx qsi).set_q_search_stamp qss := by
  cases h; rfl

private theorem activate_arrLensOk {h : FullHdr} {vs : ArrVals}
    {unass ql qf qcs qsi qss hl' : BitVec 64}
    {fl1 gu1 qp1 qn1 qs1 hp1 ps1 : List (BitVec 32)} {sc1 : List (BitVec 64)}
    (hfl1 : fl1.length = h.max_vars.toNat) (hgu1 : gu1.length = 64)
    (hqp1 : qp1.length = h.max_vars.toNat) (hqn1 : qn1.length = h.max_vars.toNat)
    (hqs1 : qs1.length = h.max_vars.toNat) (hsc1 : sc1.length = h.max_vars.toNat)
    (hhp1 : hp1.length = h.max_vars.toNat) (hps1 : ps1.length = h.max_vars.toNat) :
    let h' := activateHdr h unass ql qf qcs qsi qss hl'
    let vs' := { vs with
      flags := fl1, glue_used := gu1, q_prev := qp1, q_next := qn1,
      q_stamp := qs1, score := sc1, heap := hp1, pos := ps1 }
    ArrLensOk h' activateArrs vs' := by
  intro h' vs' a ha
  rw [expectedArrLen_congr_hdr (rfl : h.CfgEq h') a]
  simp only [activateArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, vs', expectedArrLen]
  · exact hfl1
  · exact hgu1
  · exact hqp1
  · exact hqn1
  · exact hqs1
  · exact hsc1
  · exact hhp1
  · exact hps1

private theorem act_zext_mul4 (x : BitVec 32) :
    ((x.setWidth 64 * 4#64).toNat % 4 = 0) ∧ ((x.setWidth 64 * 4#64).toNat / 4 = x.toNat) := by
  grind

private theorem act_zext_mul8 (x : BitVec 32) :
    ((x.setWidth 64 * 8#64).toNat % 8 = 0) ∧ ((x.setWidth 64 * 8#64).toNat / 8 = x.toNat) := by
  grind

private theorem act_lt_of_not_le64 {x : BitVec 32} {cv : BitVec 64}
    (_hcv : cv.toNat < 2 ^ 64) (hle : ¬ cv.toNat ≤ x.toNat % 2 ^ 64) : x.toNat < cv.toNat := by
  grind

private theorem activate_hdr_comp (h : FullHdr) (unass qf qcs qsi qss hl' : BitVec 64)
    (v : BitVec 32) :
    let h1 := h.set_unassigned unass
    let h2 := (h1.set_q_last (v.setWidth 64)).set_q_first qf
    (((h2.set_q_cur_stamp qcs).set_q_search_idx qsi).set_q_search_stamp qss).set_heap_len hl' =
      activateHdr h unass (v.setWidth 64) qf qcs qsi qss hl' := by
  cases h; rfl

private theorem activate_hdr_fields (h h2 h3 : FullHdr) (qcs qsi qss : BitVec 64)
    (hh3 : h3 = ((h2.set_q_cur_stamp qcs).set_q_search_idx qsi).set_q_search_stamp qss)
    (hfl : h2.flags = h.flags) (hgu : h2.glue_used = h.glue_used)
    (hqp : h2.q_prev = h.q_prev) (hqn : h2.q_next = h.q_next)
    (hqs : h2.q_stamp = h.q_stamp) (hsc : h2.score = h.score)
    (hhp : h2.heap = h.heap) (hps : h2.pos = h.pos)
    (hcv : h2.cur_vars = h.cur_vars) (hst : h2.stable = h.stable) :
    h3.cur_vars = h.cur_vars ∧ h3.stable = h.stable ∧
      h3.flags = h.flags ∧ h3.glue_used = h.glue_used ∧ h3.q_prev = h.q_prev ∧
      h3.q_next = h.q_next ∧ h3.q_stamp = h.q_stamp ∧ h3.score = h.score ∧
      h3.heap = h.heap ∧ h3.pos = h.pos ∧
      ∀ hl', (h3.set_heap_len hl').flags = h.flags ∧
        (h3.set_heap_len hl').glue_used = h.glue_used ∧
        (h3.set_heap_len hl').q_prev = h.q_prev ∧
        (h3.set_heap_len hl').q_next = h.q_next ∧
        (h3.set_heap_len hl').q_stamp = h.q_stamp ∧
        (h3.set_heap_len hl').score = h.score ∧
        (h3.set_heap_len hl').heap = h.heap ∧
        (h3.set_heap_len hl').pos = h.pos := by
  subst hh3; cases h2
  exact ⟨hcv, hst, hfl, hgu, hqp, hqn, hqs, hsc, hhp, hps,
    fun _ => ⟨hfl, hgu, hqp, hqn, hqs, hsc, hhp, hps⟩⟩

private theorem activate_tail3_props (x : FullHdr) (a b c : BitVec 64) :
    let y := ((x.set_q_cur_stamp a).set_q_search_idx b).set_q_search_stamp c
    y.set_heap_len x.heap_len = y ∧ y.flags = x.flags ∧ y.glue_used = x.glue_used ∧
      y.q_prev = x.q_prev ∧ y.q_next = x.q_next ∧ y.q_stamp = x.q_stamp ∧
      y.score = x.score ∧ y.heap = x.heap ∧ y.pos = x.pos := by
  cases x; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def dummyActVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => BitVec.zero n
  | .float f => BitVec.zero f.width
  | .pair a b => (dummyActVal a, dummyActVal b)

private def dummyActTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | t :: ts => (dummyActVal t, dummyActTup ts)

private def eToGrp {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .let_ _ k => eToGrp (k (dummyActTup _))
  | .load t _ k => eToGrp (k (dummyActVal t))
  | .store _ _ k => eToGrp k
  | .call (bs := _) _ _ k => eToGrp (k (dummyActTup _))
  | e => e

private def eActJnzE {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ _ f => f
  | e => e

private def eActGrpHead1 {rs : List Ty} {t : Ty} (J : Cont [t]) (x : Val t) :
    Expr Val Cont rs → Expr Val Cont rs
  | e@(.group (sig := [ts]) bs _) =>
    if h : ts = [t] then (bs (h ▸ J, ())).get .here (h ▸ (x, ())) else e
  | e => e

private def eActGrpHead0 {rs : List Ty} (J : Cont []) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) bs _ => (bs (J, ())).get .here ()
  | e => e

private def eActGrpBody0 {rs : List Ty} (J : Cont []) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) _ k => k (J, ())
  | e => e

private def actStableExpr (hp : BitVec 64) (v : BitVec 32) (J : Cont []) :
    Expr Val Cont [] :=
  let e0 := kissat_activate_literal_body Val Cont (hp, v, ())
  let e1 := eToGrp (eActJnzE (eToGrp (eActJnzE (eToGrp e0))))
  let e2 := eToGrp (eActGrpHead1 (t := i32) (fun _ _ => True) (0#32 : Val i32) e1)
  let e3 := eToGrp (eActGrpHead0 (fun _ _ => True) e2)
  eActGrpBody0 J e3

private theorem act_stable_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec)
    {Q : Post []} {X : XPost} {J : Cont []}
    (hp : BitVec 64) (v : BitVec 32)
    (h h2 : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (fl1 gu1 qp1 qn1 qs1 : List (BitVec 32)) (sc1 : List (BitVec 64))
    (qf1 qss64 : BitVec 64) (m_sc : Mem 64)
    (_hmx_lt : h.max_vars.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hfl1 : fl1.length = h.max_vars.toNat) (hgu1 : gu1.length = 64)
    (hqp1 : qp1.length = h.max_vars.toNat) (hqn1 : qn1.length = h.max_vars.toNat)
    (hqs1 : qs1.length = h.max_vars.toNat) (hsc1 : sc1.length = h.max_vars.toNat)
    (hhp0 : vs.heap.length = h.max_vars.toNat) (hps0 : vs.pos.length = h.max_vars.toNat)
    (hcv_lt32 : h.cur_vars.toNat < 2 ^ 32)
    (_hv_lt : v.toNat < h.cur_vars.toNat)
    (h2_eq : h2 = ((h.set_unassigned (h.unassigned + 1#64)).set_q_last (v.setWidth 64)).set_q_first
      qf1)
    (h2_fl : h2.flags = h.flags) (h2_gu : h2.glue_used = h.glue_used)
    (h2_qp : h2.q_prev = h.q_prev) (h2_qn : h2.q_next = h.q_next)
    (h2_qs : h2.q_stamp = h.q_stamp) (h2_sc : h2.score = h.score)
    (h2_hp : h2.heap = h.heap) (h2_ps : h2.pos = h.pos)
    (h2_cv : h2.cur_vars = h.cur_vars) (h2_st : h2.stable = h.stable)
    (_h2_hl : h2.heap_len = h.heap_len)
    (hgu1_23 : gu1[23]? = vs.glue_used[23]?)
    (hm_sc : (Eq ((((h2.set_q_cur_stamp (h.q_cur_stamp + 1#64)).set_q_search_idx
      (v.setWidth 64)).set_q_search_stamp qss64).toBytes.At hp) ⋆ array (t := i32) h.flags fl1 ⋆
      array (t := i32) h.glue_used gu1 ⋆ array (t := i32) h.q_prev qp1 ⋆
      array (t := i32) h.q_next qn1 ⋆ array (t := i32) h.q_stamp qs1 ⋆
      array64 h.score sc1 ⋆ array (t := i32) h.heap vs.heap ⋆
      array (t := i32) h.pos vs.pos ⋆ R) m_sc)
    (hJ : ∀ xs m, Q () m → J xs m)
    (hQ : ∀ unass' ql' qf' qcs' qsi' qss' hl' vs' m',
      have h' := activateHdr h unass' ql' qf' qcs' qsi' qss' hl';
      ArrLensOk h' activateArrs vs' → vs'.glue_used[23]? = vs.glue_used[23]? →
      (ActivateMem hp h' vs' ⋆ R) m' → Q () m') :
    wp Γ Q X (actStableExpr hp v J) m_sc := by
  let h3 : FullHdr :=
    ((h2.set_q_cur_stamp (h.q_cur_stamp + 1#64)).set_q_search_idx
      (v.setWidth 64)).set_q_search_stamp qss64
  have h3_eq : h3 = ((h2.set_q_cur_stamp (h.q_cur_stamp + 1#64)).set_q_search_idx
      (v.setWidth 64)).set_q_search_stamp qss64 := rfl
  obtain ⟨h3_cv_eq, _h3_st, h3_fl, h3_gu, h3_qp, h3_qn, h3_qs, h3_sc, h3_hp, h3_ps, h3_hl⟩ :=
    activate_hdr_fields h h2 h3 (h.q_cur_stamp + 1#64) (v.setWidth 64) qss64
      h3_eq h2_fl h2_gu h2_qp h2_qn h2_qs h2_sc h2_hp h2_ps h2_cv h2_st
  have h3_cv : h3.cur_vars.toNat < 2 ^ 32 := by rw [h3_cv_eq]; exact hcv_lt32
  rw [← h3_eq] at hm_sc
  clear_value h3
  dsimp only [actStableExpr, eToGrp, eActJnzE, eActGrpHead1, eActGrpHead0, eActGrpBody0,
    kissat_activate_literal_body, dummyActVal, dummyActTup]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ ?_
        dsimp only [LeanQbe.T.vals, Arg.val]
        apply hPush
        refine ⟨h3, vs.heap, vs.pos, sc1,
          array (t := i32) h.flags fl1 ⋆ array (t := i32) h.glue_used gu1 ⋆
          array (t := i32) h.q_prev qp1 ⋆ array (t := i32) h.q_next qn1 ⋆
          array (t := i32) h.q_stamp qs1 ⋆ R,
          ⟨h3_cv, by rw [h3_cv_eq]; omega, by rw [h3_cv_eq]; omega, by rw [h3_cv_eq]; omega⟩,
          ?_, ?_⟩
        · unfold HeapMem
          rw [h3_hp, h3_ps, h3_sc]; fperm hm_sc
        · intro hl' hp1 ps1 m' hhp1 hps1 hm'
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hQ (h.unassigned + 1#64) (v.setWidth 64) qf1
                (h.q_cur_stamp + 1#64) (v.setWidth 64) qss64 hl'
                { vs with
                  flags := fl1, glue_used := gu1, q_prev := qp1, q_next := qn1,
                  q_stamp := qs1, score := sc1, heap := hp1, pos := ps1 } m' ?_ hgu1_23 ?_
              · exact activate_arrLensOk hfl1 hgu1 hqp1 hqn1 hqs1 hsc1
                  (hhp1.trans hhp0) (hps1.trans hps0)
              · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := h3_hl hl'
                rw [← activate_hdr_comp h (h.unassigned + 1#64) qf1
                  (h.q_cur_stamp + 1#64) (v.setWidth 64) qss64 hl' v]
                rw [← h2_eq, ← h3_eq]
                dsimp only [ActivateMem, ArrSet, activateArrs, List.map, ArrSet.sepL, arrAtom]
                rw [f1, f2, f3, f4, f5, f6, f7, f8]
                rw [f6, f7, f8] at hm'
                fperm hm'
    · ftactic =>
        refine hQ (h.unassigned + 1#64) (v.setWidth 64) qf1
          (h.q_cur_stamp + 1#64) (v.setWidth 64) qss64 h.heap_len
          { vs with
            flags := fl1, glue_used := gu1, q_prev := qp1, q_next := qn1,
            q_stamp := qs1, score := sc1 } m_sc ?_ hgu1_23 ?_
        · exact activate_arrLensOk hfl1 hgu1 hqp1 hqn1 hqs1 hsc1 hhp0 hps0
        · obtain ⟨hid, t1, t2, t3, t4, t5, t6, t7, t8⟩ :=
            activate_tail3_props h2 (h.q_cur_stamp + 1#64) (v.setWidth 64) qss64
          rw [activateHdr_eq_set_hl, ← h2_eq]
          rw [h3_eq] at hm_sc
          dsimp only [ActivateMem, ArrSet, activateArrs, List.map, ArrSet.sepL, arrAtom]
          rw [t1, t2, t3, t4, t5, t6, t7, t8]
          rw [h2_fl, h2_gu, h2_qp, h2_qn, h2_qs, h2_sc, h2_hp, h2_ps]; fperm hm_sc

/-- WP soundness proof for `kissat_activate_literal` against `Spec.Parse.activateLiteralSpec`. -/
public theorem kissat_activate_literal_wp (Γ : Env)
    (hInv : Γ.Has "f64u_inv_u64" f64uInvU64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ a m Q X, activateLiteralSpec a m Q X →
      Func.wp Γ kissat_activate_literal_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hl, hm0, hQ⟩
  have hmx_lt := hb.max_vars_lt; unfold dimacsBound at hmx_lt
  have hcv_le := hb.cur_vars_le
  have hfl0 : vs.flags.length = h.max_vars.toNat := hl .flags (by decide)
  have hgu0 : vs.glue_used.length = 64 := hl .glue_used (by decide)
  have hqp0 : vs.q_prev.length = h.max_vars.toNat := hl .q_prev (by decide)
  have hqn_init : vs.q_next.length = h.max_vars.toNat := hl .q_next (by decide)
  have hqs0 : vs.q_stamp.length = h.max_vars.toNat := hl .q_stamp (by decide)
  have hsc0 : vs.score.length = h.max_vars.toNat := hl .score (by decide)
  have hhp0 : vs.heap.length = h.max_vars.toNat := hl .heap (by decide)
  have hps0 : vs.pos.length = h.max_vars.toNat := hl .pos (by decide)
  have hcv_lt32 : h.cur_vars.toNat < 2 ^ 32 := by omega
  have hv_z : (v.setWidth 64).toNat = v.toNat := bv32_setWidth64_toNat v
  dsimp only [ActivateMem, ArrSet, activateArrs, List.map, ArrSet.sepL, arrAtom] at hm0
  unfold Func.wp kissat_activate_literal_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ h.unassigned h.q_last h.q_first h.q_cur_stamp h.q_search_idx h.q_search_stamp
          h.heap_len vs m0 (by rw [activateHdr_self]; exact hl) rfl
          (by
            rw [activateHdr_self]
            dsimp only [ActivateMem, ArrSet, activateArrs, List.map, ArrSet.sepL, arrAtom]
            fperm hm0)
    · ftactic =>
        exact hQ h.unassigned h.q_last h.q_first h.q_cur_stamp h.q_search_idx h.q_search_stamp
          h.heap_len vs m0 (by rw [activateHdr_self]; exact hl) rfl
          (by
            rw [activateHdr_self]
            dsimp only [ActivateMem, ArrSet, activateArrs, List.map, ArrSet.sepL, arrAtom]
            fperm hm0)
    · ftactic =>
        rename_i m_f pk1 pk1_h hpk1 hm_f
        have hv_lt : v.toNat < h.cur_vars.toNat := act_lt_of_not_le64 (by omega) ‹_›
        obtain ⟨hv_m4, hv_d4⟩ := act_zext_mul4 v
        have hv_fl : ((v.setWidth 64) * 4#64).toNat / 4 < vs.flags.length := by
          rw [hv_d4]; omega
        have hv_lit : (v <<< 1).toNat / 2 = v.toNat := by
          have hv31 : v.toNat < 2 ^ 31 := by omega
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
          omega
        have hpk1_len : pk1.length = h.max_vars.toNat := hpk1.trans hfl0
        refine wp_call_of_spec _ _ ?_
        dsimp only [LeanQbe.T.vals, Arg.val]
        apply hMark
        refine ⟨h, pk1, vs.glue_used,
          array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.q_next vs.q_next ⋆
            array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
            array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆ R,
          hcv_lt32, by omega, hgu0, by fperm hm_f, ?_⟩
        dsimp only [Arg.val]
        rw [ite_eq_right (fun hge => absurd hge (by rw [hv_lit]; omega))]
        intro m_mk hm_mk
        clear m_f pk1_h hpk1 hm_f
        let lit_a := v <<< 1#32
        let fv_a := pk1[lit_a.toNat / 2]?.getD 0#32
        let fbit_a := if (lit_a &&& 1#32) ≠ 0#32 then 64#32 else 32#32
        let fl_mk := pk1.set (lit_a.toNat / 2) (fv_a ||| 8#32 ||| fbit_a)
        let gu_mk := if (fv_a &&& fbit_a) = 0#32
          then extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64) else vs.glue_used
        have hfl_mk : fl_mk.length = h.max_vars.toNat := by
          dsimp only [fl_mk]; rw [List.length_set, hpk1_len]
        have hgu_mk : gu_mk.length = 64 := by
          dsimp only [gu_mk]; split <;> simp [extSet64List, hgu0]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m_u hm_u
            have h31_gu : 31 < gu_mk.length := by rw [hgu_mk]; omega
            have h31_m4 : (31#64 * 4#64).toNat % 4 = 0 := by decide
            have h31_d4 : (31#64 * 4#64).toNat / 4 = 31 := by decide
            let h1 : FullHdr := h.set_unassigned (h.unassigned + 1#64)
            have h1_ql : h1.q_last = h.q_last := rfl
            have h1_qf : h1.q_first = h.q_first := rfl
            have h1_qcs : h1.q_cur_stamp = h.q_cur_stamp := rfl
            have h1_hl : h1.heap_len = h.heap_len := rfl
            have h1_st : h1.stable = h.stable := rfl
            have h1_cv : h1.cur_vars = h.cur_vars := rfl
            have h1_fl : h1.flags = h.flags := rfl
            have h1_gu : h1.glue_used = h.glue_used := rfl
            have h1_qp : h1.q_prev = h.q_prev := rfl
            have h1_qn : h1.q_next = h.q_next := rfl
            have h1_qs : h1.q_stamp = h.q_stamp := rfl
            have h1_sc : h1.score = h.score := rfl
            have h1_hp : h1.heap = h.heap := rfl
            have h1_ps : h1.pos = h.pos := rfl
            have h1_eq : h1 = h.set_unassigned (h.unassigned + 1#64) := rfl
            refine wp_join_group (ts := [i32])
              (fun _ m1 => ∃ fl1, fl1.length = h.max_vars.toNat ∧
                (Eq (h1.At hp) ⋆
                  array (t := i32) h.flags fl1 ⋆ array (t := i32) h.glue_used gu_mk ⋆
                  array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.q_next vs.q_next ⋆
                  array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
                  array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
                  R) m1)
              ?_ ?_
            · rintro _ ⟨k, ⟨⟩⟩ m1 ⟨fl1, hfl1, hm1⟩
              clear_value h1
              clear hm_u m_u
              rw [Blocks.get_here]
              have hv_qp : ((v.setWidth 64) * 4#64).toNat / 4 < vs.q_prev.length := by
                rw [hv_d4]; omega
              have hv_qn : ((v.setWidth 64) * 4#64).toNat / 4 < vs.q_next.length := by
                rw [hv_d4]; omega
              have h31_gu' : (31#64 * 4#64).toNat / 4 < gu_mk.length := by
                rw [h31_d4]; exact h31_gu
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m_gu gu1 hgu1_eq hgu1 hm_gu m_qp qp1 _ hqp1 hm_qp
                    m_qn qn0 _ hqn0 hm_qn m_ql hm_ql
                  have hgu1_23 : gu1[23]? = vs.glue_used[23]? := by
                    rw [hgu1_eq, List.getElem?_set_ne (by decide)]
                    dsimp only [gu_mk]
                    split
                    · unfold Spec.Limits.extSet64List
                      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
                    · rfl
                  refine wp_join_group (ts := [])
                    (fun _ m2 => ∃ qf1 qn1, qn1.length = h.max_vars.toNat ∧
                      (Eq (((h1.set_q_last (v.setWidth 64)).set_q_first qf1).At hp) ⋆
                        array (t := i32) h.flags fl1 ⋆ array (t := i32) h.glue_used gu1 ⋆
                        array (t := i32) h.q_prev qp1 ⋆ array (t := i32) h.q_next qn1 ⋆
                        array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
                        array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
                        R) m2)
                    ?_ ?_
                  · rintro _ ⟨⟩ m2 ⟨qf1, qn1, hqn1, hm2⟩
                    rw [Blocks.get_here]
                    rw [h1_qs]
                    let h2 : FullHdr := (h1.set_q_last (v.setWidth 64)).set_q_first qf1
                    have h2_cv : h2.cur_vars = h.cur_vars := h1_cv
                    have h2_qcs : h2.q_cur_stamp = h.q_cur_stamp := h1_qcs
                    have h2_hl : h2.heap_len = h.heap_len := h1_hl
                    have h2_st : h2.stable = h.stable := h1_st
                    have h2_qs : h2.q_stamp = h.q_stamp := h1_qs
                    have h2_sc : h2.score = h.score := h1_sc
                    have h2_hp : h2.heap = h.heap := h1_hp
                    have h2_ps : h2.pos = h.pos := h1_ps
                    have h2_fl : h2.flags = h.flags := h1_fl
                    have h2_gu : h2.glue_used = h.glue_used := h1_gu
                    have h2_qp : h2.q_prev = h.q_prev := h1_qp
                    have h2_qn : h2.q_next = h.q_next := h1_qn
                    have h2_eq : h2 = (h1.set_q_last (v.setWidth 64)).set_q_first qf1 := rfl
                    have h2_eq' : h2 = ((h.set_unassigned (h.unassigned + 1#64)).set_q_last
                      (v.setWidth 64)).set_q_first qf1 := h1_eq ▸ h2_eq
                    rw [← h2_eq] at hm2
                    clear_value h2
                    clear hm0 hl hm1 hm_gu hm_qp hm_qn hm_ql h2_eq
                    have hv_qs : ((v.setWidth 64) * 4#64).toNat / 4 < vs.q_stamp.length := by
                      rw [hv_d4]; exact Nat.lt_of_lt_of_le hv_lt (hqs0 ▸ hcv_le)
                    obtain ⟨hv_m8, hv_d8⟩ := act_zext_mul8 v
                    have hv_sc : ((v.setWidth 64) * 8#64).toNat / 8 < vs.score.length := by
                      rw [hv_d8]; exact Nat.lt_of_lt_of_le hv_lt (hsc0 ▸ hcv_le)
                    sym =>
                      fsteps_nogrp
                      fcall! hInv
                      fsteps_nogrp
                      fcall! hSub
                      fsteps_nogrp
                      ftactic =>
                                rename_i m_qs qs1 _ hqs1 hm_qs m_qsi hm_qsi
                                  m_qss hm_qss r_inv r_sub m_sc sc1 _ hsc1 hm_sc
                                refine wp_join_group (ts := []) (fun _ mf => Q () mf) ?_ ?_
                                · rintro _ ⟨⟩ mf hmf
                                  rw [Blocks.get_here]
                                  sym => fsteps_nogrp; ftactic => exact hmf
                                · intro _ _
                                  rw [h2_qcs] at hm_sc
                                  clear_value m_sc
                                  clear hm_qs hm_qsi hm_qss m_qss m_qsi m_qs
                                  refine act_stable_wp Γ hPush hp v h h2 vs R fl1 gu1 qp1 qn1 qs1
                                    sc1 qf1 (BitVec.setWidth 64
                                      (qs1[v.toNat]'(by
                                        rw [hqs1, hqs0]; exact Nat.lt_of_lt_of_le hv_lt hcv_le)))
                                    m_sc hmx_lt hcv_le hfl1 (hgu1.trans hgu_mk) (hqp1.trans hqp0)
                                    hqn1 (hqs1.trans hqs0) (hsc1.trans hsc0) hhp0 hps0 hcv_lt32
                                    hv_lt h2_eq' h2_fl h2_gu h2_qp h2_qn h2_qs h2_sc h2_hp h2_ps
                                    h2_cv h2_st h2_hl hgu1_23 (by fperm hm_sc)
                                    (by assumption) hQ
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact ⟨v.setWidth 64, qn0, hqn0.trans hqn_init, by fperm⟩
                      · ftactic =>
                          have hold_lt : (h.q_last.setWidth 32).toNat < h.cur_vars.toNat := by
                            have hc_ql : ¬ h.cur_vars.toNat ≤ h1.q_last.toNat % 2 ^ 32 % 2 ^ 64 :=
                              by assumption
                            rw [h1_ql] at hc_ql; grind
                          obtain ⟨hold_m4, hold_d4⟩ := act_zext_mul4 (h.q_last.setWidth 32)
                          have hold_qn :
                              (((h.q_last.setWidth 32).setWidth 64) * 4#64).toNat / 4 <
                                qn0.length := by
                            rw [hold_d4]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m_qn2 qn1 _ hqn1 hm_qn2
                              refine ⟨h.q_first, qn1, hqn1.trans (hqn0.trans hqn_init), ?_⟩
                              have hqf : ((h1.set_q_last (v.setWidth 64)).set_q_first
                                  h1.q_first) = h1.set_q_last (v.setWidth 64) := by
                                cases h1; rfl
                              rw [← h1_qf, hqf]; fperm hm_qn2
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ⟨fl_mk, hfl_mk, by
                      fold_pk at hm_u; dsimp only [fl_mk, gu_mk, fv_a, fbit_a, lit_a]
                      have hsh : v <<< 1#32 = v <<< 1 := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]
                      simp only [hsh, hv_lit] at hm_u ⊢; rw [h1_eq]; fperm hm_u⟩
                · ftactic =>
                    exact ⟨fl_mk, hfl_mk, by
                      fold_pk at hm_u; dsimp only [fl_mk, gu_mk, fv_a, fbit_a, lit_a]
                      have hsh : v <<< 1#32 = v <<< 1 := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]
                      simp only [hsh, hv_lit] at hm_u ⊢; rw [h1_eq]; fperm hm_u⟩

end LeanQbe.T.Examples.Kissat.Proofs.Parse
