/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# State Invariants & Step Helpers for `kissat_compact_variables` (`Proofs.Compact.VarsState`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

public structure VarsArrLens (h : FullHdr) (vs : ArrVals) : Prop where
  values : vs.values.length = 2 * h.max_vars.toNat
  flags : h.max_vars.toNat ≤ vs.flags.length
  level : h.max_vars.toNat ≤ vs.level.length
  reason : h.max_vars.toNat ≤ vs.reason.length
  trail : h.max_vars.toNat ≤ vs.trail.length
  trail_pos : h.max_vars.toNat ≤ vs.trail_pos.length
  frame_trail : 0 < vs.frame_trail.length
  frame_dec : h.max_vars.toNat + 1 ≤ vs.frame_dec.length
  phases : h.max_vars.toNat ≤ vs.phases.length
  phases_target : h.max_vars.toNat ≤ vs.phases_target.length
  phases_best : h.max_vars.toNat ≤ vs.phases_best.length
  walk_best : h.max_vars.toNat ≤ vs.walk_best.length
  score : h.max_vars.toNat ≤ vs.score.length
  q_stamp : h.max_vars.toNat ≤ vs.q_stamp.length
  q_prev : h.max_vars.toNat ≤ vs.q_prev.length
  q_next : h.max_vars.toNat ≤ vs.q_next.length
  pos : h.max_vars.toNat ≤ vs.pos.length
  work_stk1 : h.max_vars.toNat ≤ vs.work_stk1.length
  work_stk2 : h.max_vars.toNat ≤ vs.work_stk2.length
  glue_used : 64 ≤ vs.glue_used.length

public theorem vars_arrLens_of_ok {h : FullHdr} {vs : ArrVals}
    (hl : Dense.ArrLensOk h compactVarsArrs vs) : VarsArrLens h vs :=
  let get (a : ArrayFieldTag) (ha : a ∈ compactVarsArrs) :
      (vs a).length = Dense.expectedArrLen h a := hl a ha
  let le (a : ArrayFieldTag) (ha : a ∈ compactVarsArrs) {n}
      (he : Dense.expectedArrLen h a = n) : n ≤ (vs a).length :=
    Nat.le_of_eq ((get a ha).trans he).symm
  { values := get .values (by decide), flags := le .flags (by decide) rfl
    level := le .level (by decide) rfl, reason := le .reason (by decide) rfl
    trail := le .trail (by decide) rfl, trail_pos := le .trail_pos (by decide) rfl
    frame_trail := by
      have h_ : vs.frame_trail.length = h.max_vars.toNat + 1 := get .frame_trail (by decide)
      omega
    frame_dec := le .frame_dec (by decide) rfl, phases := le .phases (by decide) rfl
    phases_target := le .phases_target (by decide) rfl
    phases_best := le .phases_best (by decide) rfl, walk_best := le .walk_best (by decide) rfl
    score := le .score (by decide) rfl, q_stamp := le .q_stamp (by decide) rfl
    q_prev := le .q_prev (by decide) rfl, q_next := le .q_next (by decide) rfl
    pos := le .pos (by decide) rfl
    work_stk1 := by
      have h_ : vs.work_stk1.length = 2 * h.max_vars.toNat := get .work_stk1 (by decide)
      omega
    work_stk2 := by
      have h_ : vs.work_stk2.length = 2 * h.max_vars.toNat := get .work_stk2 (by decide)
      omega
    glue_used := le .glue_used (by decide) rfl }

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsMfSt (vs0 : ArrVals) (ncv old_cv : Nat) where
  mf_nv : BitVec 64
  mf_val : BitVec 8
  nv_exit : BitVec 64
  hmf : mf_nv = 0xFFFFFFFFFFFFFFFF#64 ∨ (mf_nv.toNat < ncv ∧ ∃ ov : BitVec 32,
      vs0.work_stk2[mf_nv.toNat]? = some ov ∧ ov.toNat < old_cv ∧ vs0.level[ov.toNat]? = some 0#32 ∧
      vs0.values[2 * ov.toNat]? = some mf_val ∧ mf_val ≠ 0#8)

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsMidSt (vs0 : ArrVals) where
  valsL : List (BitVec 8)
  flagsL : List (BitVec 32)
  levelL : List (BitVec 32)
  reasonL : List (BitVec 32)
  phL : List (BitVec 8)
  ptL : List (BitVec 8)
  pbL : List (BitVec 8)
  wbL : List (BitVec 8)
  scL : List (BitVec 64)
  qsL : List (BitVec 32)
  qpL : List (BitVec 32)
  qnL : List (BitVec 32)
  posL : List (BitVec 32)
  hvals : valsL.length = vs0.values.length
  hflags : flagsL.length = vs0.flags.length
  hlevel : levelL.length = vs0.level.length
  hreason : reasonL.length = vs0.reason.length
  hph : phL.length = vs0.phases.length
  hpt : ptL.length = vs0.phases_target.length
  hpb : pbL.length = vs0.phases_best.length
  hwb : wbL.length = vs0.walk_best.length
  hsc : scL.length = vs0.score.length
  hqs : qsL.length = vs0.q_stamp.length
  hqp : qpL.length = vs0.q_prev.length
  hqn : qnL.length = vs0.q_next.length
  hpos : posL.length = vs0.pos.length

@[expose] public def VarsValLvlOk (lim : Nat) (wk2 : List (BitVec 32))
    (vals0 : List (BitVec 8)) (lvl0 : List (BitVec 32))
    (valsL : List (BitVec 8)) (lvlL : List (BitVec 32)) : Prop := ∀ nv < lim,
    let ov := (wk2[nv]?.getD 0#32).toNat; lvlL[nv]? = lvl0[ov]? ∧ valsL[2 * nv]? = vals0[2 * ov]? ∧
    (valsL[2 * nv + 1]? = vals0[2 * ov + 1]? ∨
      (lvl0[ov]? = some 0#32 ∧ vals0[2 * ov]?.getD 0#8 ≠ 0#8 ∧
        valsL[2 * nv + 1]? = some (-vals0[2 * ov]?.getD 0#8)))

@[expose] public def VarsRsnAt (old_cv : Nat) (wk1 : List (BitVec 32))
    (vals0 : List (BitVec 8)) (lvl0 rsn0 : List (BitVec 32)) (ov : Nat) : BitVec 32 :=
  let vp := vals0[2 * ov]?.getD 0#8; let rv := rsn0[ov]?.getD 0xFFFFFFFF#32
  if vp = 0#8 ∨ lvl0[ov]?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
  else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
    let ot := rv &&& 0x7FFFFFFF#32; let ov2 := ot.toNat / 2
    if ov2 < old_cv ∧ (wk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
      (((wk1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) |||
        0x80000000#32
    else 0xFFFFFFFF#32
  else rv

@[expose] public def VarsRsnOk (lim old_cv : Nat) (wk2 wk1 : List (BitVec 32))
    (vals0 : List (BitVec 8)) (lvl0 rsn0 rsnL : List (BitVec 32)) : Prop :=
  ∀ nv < lim, rsnL[nv]? = some (VarsRsnAt old_cv wk1 vals0 lvl0 rsn0 (wk2[nv]?.getD 0#32).toNat)

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsLoop2St (vs0 : ArrVals) (ncv old_cv : Nat) where
  tgt_asg : BitVec 64
  bst_asg : BitVec 64
  n_unass : BitVec 64
  nv : BitVec 64
  mid : VarsMidSt vs0
  hnv : nv.toNat ≤ ncv
  hvl : VarsValLvlOk nv.toNat vs0.work_stk2 vs0.values vs0.level mid.valsL mid.levelL
  hrsn : VarsRsnOk nv.toNat old_cv vs0.work_stk2 vs0.work_stk1 vs0.values vs0.level vs0.reason
    mid.reasonL
  htail_vals : ∀ k, 2 * nv.toNat ≤ k → mid.valsL[k]? = vs0.values[k]?
  htail_lvl : ∀ k, nv.toNat ≤ k → mid.levelL[k]? = vs0.level[k]?
  htail_rsn : ∀ k, nv.toNat ≤ k → mid.reasonL[k]? = vs0.reason[k]?
  htail_fl : ∀ k, nv.toNat ≤ k → mid.flagsL[k]? = vs0.flags[k]?
  htail_ph : ∀ k, nv.toNat ≤ k → mid.phL[k]? = vs0.phases[k]?
  htail_pt : ∀ k, nv.toNat ≤ k → mid.ptL[k]? = vs0.phases_target[k]?
  htail_pb : ∀ k, nv.toNat ≤ k → mid.pbL[k]? = vs0.phases_best[k]?
  htail_wb : ∀ k, nv.toNat ≤ k → mid.wbL[k]? = vs0.walk_best[k]?
  htail_sc : ∀ k, nv.toNat ≤ k → mid.scL[k]? = vs0.score[k]?
  htail_qs : ∀ k, nv.toNat ≤ k → mid.qsL[k]? = vs0.q_stamp[k]?

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsLoop2BodySt (vs0 : ArrVals) (nv old_cv : Nat) where
  tgt_asg : BitVec 64
  bst_asg : BitVec 64
  n_unass : BitVec 64
  mid : VarsMidSt vs0
  hvl : VarsValLvlOk (nv + 1) vs0.work_stk2 vs0.values vs0.level mid.valsL mid.levelL
  hrsn : VarsRsnOk (nv + 1) old_cv vs0.work_stk2 vs0.work_stk1 vs0.values vs0.level vs0.reason
    mid.reasonL
  htail_vals : ∀ k, 2 * (nv + 1) ≤ k → mid.valsL[k]? = vs0.values[k]?
  htail_lvl : ∀ k, nv + 1 ≤ k → mid.levelL[k]? = vs0.level[k]?
  htail_rsn : ∀ k, nv + 1 ≤ k → mid.reasonL[k]? = vs0.reason[k]?
  htail_fl : ∀ k, nv + 1 ≤ k → mid.flagsL[k]? = vs0.flags[k]?
  htail_ph : ∀ k, nv + 1 ≤ k → mid.phL[k]? = vs0.phases[k]?
  htail_pt : ∀ k, nv + 1 ≤ k → mid.ptL[k]? = vs0.phases_target[k]?
  htail_pb : ∀ k, nv + 1 ≤ k → mid.pbL[k]? = vs0.phases_best[k]?
  htail_wb : ∀ k, nv + 1 ≤ k → mid.wbL[k]? = vs0.walk_best[k]?
  htail_sc : ∀ k, nv + 1 ≤ k → mid.scL[k]? = vs0.score[k]?
  htail_qs : ∀ k, nv + 1 ≤ k → mid.qsL[k]? = vs0.q_stamp[k]?

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsLoop2RsnSt (vs0 : ArrVals) (nv old_cv : Nat) where
  rsnL : List (BitVec 32)
  hrsn_len : rsnL.length = vs0.reason.length
  hrsn : VarsRsnOk (nv + 1) old_cv vs0.work_stk2 vs0.work_stk1 vs0.values vs0.level vs0.reason rsnL
  htail : ∀ k, nv + 1 ≤ k → rsnL[k]? = vs0.reason[k]?

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsLoop3St (vs0 : ArrVals) (ncv old_cv : Nat) where
  v : BitVec 64
  mid : VarsMidSt vs0
  hv_ge : ncv ≤ v.toNat
  hv : v.toNat ≤ old_cv
  hvl : VarsValLvlOk ncv vs0.work_stk2 vs0.values vs0.level mid.valsL mid.levelL
  hrsn : VarsRsnOk ncv old_cv vs0.work_stk2 vs0.work_stk1 vs0.values vs0.level vs0.reason
    mid.reasonL

/-- Trail and frame-decision invariant packaged separately so `VarsCurLvlOut` stays small. -/
@[expose] public def VarsCurLvlTrailOk (h : FullHdr) (vs0 : ArrVals)
    (trlL tposL fdecL : List (BitVec 32)) : Prop :=
  0 < h.cur_level.toNat → (∀ i < h.trail_end.toNat,
      let tl := (vs0.trail[i]?.getD 0#32).toNat
      let mv := (vs0.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
      trlL[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧ ((∀ j, i < j → j < h.trail_end.toNat →
        (vs0.work_stk1[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
        (tposL[mv]?.getD 0#32).toNat = i)) ∧ (∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
      let dl := (vs0.frame_dec[L]?.getD 0#32).toNat
      let mv := (vs0.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
      fdecL[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2)))

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsCurLvlOut (h : FullHdr) (ncv : BitVec 64) (vs0 : ArrVals) where
  trlL : List (BitVec 32)
  tposL : List (BitVec 32)
  fdecL : List (BitVec 32)
  trl_end' : BitVec 64
  prop' : BitVec 64
  htrl : trlL.length = vs0.trail.length
  htpos : tposL.length = vs0.trail_pos.length
  hfdec : fdecL.length = vs0.frame_dec.length
  htrl_end_eq : trl_end' = if h.cur_level = 0#64 then 0#64 else h.trail_end
  hprop_eq : prop' = if h.cur_level = 0#64 then 0#64 else h.propagated
  hfdec0 : h.cur_level = 0#64 → fdecL = vs0.frame_dec.set 0 0xFFFFFFFF#32
  hfdec_ok : FrameDecOk { h with cur_vars := ncv } fdecL
  htrl_ok : VarsCurLvlTrailOk h vs0 trlL tposL fdecL

@[expose] public def VarsMidSt.apply (vs0 : ArrVals)
    (trlL tposL ftL fdL guL : List (BitVec 32)) (mid : VarsMidSt vs0) : ArrVals := { vs0 with
    values := mid.valsL, flags := mid.flagsL, level := mid.levelL, reason := mid.reasonL
    trail := trlL, trail_pos := tposL, frame_trail := ftL, frame_dec := fdL
    phases := mid.phL, phases_target := mid.ptL, phases_best := mid.pbL, walk_best := mid.wbL
    score := mid.scL, q_stamp := mid.qsL, q_prev := mid.qpL, q_next := mid.qnL
    pos := mid.posL, glue_used := guL }

public theorem vars_apply_lensOk {h : FullHdr} {vs0 : ArrVals}
    {trlL tposL ftL fdL guL : List (BitVec 32)} {mid : VarsMidSt vs0}
    (hl : Dense.ArrLensOk h compactVarsArrs vs0)
    (htrl : trlL.length = vs0.trail.length) (htpos : tposL.length = vs0.trail_pos.length)
    (hft : ftL.length = vs0.frame_trail.length) (hfd : fdL.length = vs0.frame_dec.length)
    (hgu : guL.length = vs0.glue_used.length) :
    Dense.ArrLensOk h compactVarsArrs (mid.apply vs0 trlL tposL ftL fdL guL) := by
  intro a ha; cases a <;> first
    | exact mid.hvals.trans (hl .values ha) | exact mid.hflags.trans (hl .flags ha)
    | exact mid.hlevel.trans (hl .level ha) | exact mid.hreason.trans (hl .reason ha)
    | exact htrl.trans (hl .trail ha) | exact htpos.trans (hl .trail_pos ha)
    | exact hft.trans (hl .frame_trail ha) | exact hfd.trans (hl .frame_dec ha)
    | exact mid.hph.trans (hl .phases ha) | exact mid.hpt.trans (hl .phases_target ha)
    | exact mid.hpb.trans (hl .phases_best ha) | exact mid.hwb.trans (hl .walk_best ha)
    | exact mid.hsc.trans (hl .score ha) | exact mid.hqs.trans (hl .q_stamp ha)
    | exact mid.hqp.trans (hl .q_prev ha) | exact mid.hqn.trans (hl .q_next ha)
    | exact mid.hpos.trans (hl .pos ha) | exact hl .work_stk1 ha | exact hl .work_stk2 ha
    | exact hgu.trans (hl .glue_used ha) | exact absurd ha (by decide)

private theorem vars_valLvlOk_step {nv ov : Nat} {wk2 : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 : List (BitVec 32)}
    {valsL : List (BitVec 8)} {lvlL : List (BitVec 32)} {v0 v1 : BitVec 8} {lv : BitVec 32}
    (hvl : VarsValLvlOk nv wk2 vals0 lvl0 valsL lvlL)
    (h20 : 2 * nv < valsL.length) (h21 : 2 * nv + 1 < (valsL.set (2 * nv) v0).length)
    (hlv_len : nv < lvlL.length) (hwk : (wk2[nv]?.getD 0#32).toNat = ov)
    (hlv_eq : some lv = lvl0[ov]?) (hv0_eq : some v0 = vals0[2 * ov]?)
    (hv1_eq : v1 = vals0[2 * ov + 1]?.getD 0#8 ∧ 2 * ov + 1 < vals0.length ∨
      (lvl0[ov]? = some 0#32 ∧ vals0[2 * ov]?.getD 0#8 ≠ 0#8 ∧ v1 = -vals0[2 * ov]?.getD 0#8)) :
    VarsValLvlOk (nv + 1) wk2 vals0 lvl0
      ((valsL.set (2 * nv) v0).set (2 * nv + 1) v1) (lvlL.set nv lv) := by
  intro k hk; by_cases hkn : k = nv
  · subst hkn
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem?_set_self hlv_len, hwk, hlv_eq]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self h20, hwk, hv0_eq]
    · rw [List.getElem?_set_self h21, hwk]
      rcases hv1_eq with ⟨rfl, hlt⟩ | ⟨h1, h2, rfl⟩
      · left; rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      · right; exact ⟨h1, h2, rfl⟩
  · obtain ⟨hl_k, hv0_k, hv1_k⟩ := hvl k (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rwa [List.getElem?_set_ne (Ne.symm hkn)]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hv0_k
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hv1_k

private theorem vars_valLvlOk_clear {ncv v : Nat} {wk2 : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 lvlL : List (BitVec 32)} (vals8 : List (BitVec 8))
    (hv : ncv ≤ v) (hvl : VarsValLvlOk ncv wk2 vals0 lvl0 vals8 lvlL) :
    VarsValLvlOk ncv wk2 vals0 lvl0
      ((vals8.set (2 * v) 0#8).set (2 * v + 1) 0#8) (lvlL.set v 0#32) := by
  intro k hk; obtain ⟨hl_k, hv0_k, hv1_k⟩ := hvl k hk; refine ⟨?_, ?_, ?_⟩
  · rwa [List.getElem?_set_ne (by omega)]
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hv0_k
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hv1_k

public theorem vars_rsnOk_step {nv old_cv : Nat} {wk2 wk1 : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 rsnL : List (BitVec 32)} {rv_new : BitVec 32}
    (hrsn : VarsRsnOk nv old_cv wk2 wk1 vals0 lvl0 rsn0 rsnL) (hlen : nv < rsnL.length)
    (hrv : rv_new = VarsRsnAt old_cv wk1 vals0 lvl0 rsn0 (wk2[nv]?.getD 0#32).toNat) :
    VarsRsnOk (nv + 1) old_cv wk2 wk1 vals0 lvl0 rsn0 (rsnL.set nv rv_new) := by
  intro k hk; by_cases hkn : k = nv
  · subst hkn; rw [List.getElem?_set_self hlen, hrv]
  · rw [List.getElem?_set_ne (Ne.symm hkn)]; exact hrsn k (by omega)

private theorem vars_rsnOk_clear {ncv old_cv v : Nat} {wk2 wk1 : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 rsnL : List (BitVec 32)}
    (hv : ncv ≤ v) (hrsn : VarsRsnOk ncv old_cv wk2 wk1 vals0 lvl0 rsn0 rsnL) :
    VarsRsnOk ncv old_cv wk2 wk1 vals0 lvl0 rsn0 (rsnL.set v 0xFFFFFFFF#32) := by
  intro k hk; rw [List.getElem?_set_ne (by omega)]; exact hrsn k hk

private theorem vars_loop2_tail_set_self {α : Type _} {xs xs0 : List α} {nv : Nat} {v : α}
    (htail : ∀ k, nv ≤ k → xs[k]? = xs0[k]?) :
    ∀ k, nv + 1 ≤ k → (xs.set nv v)[k]? = xs0[k]? := fun k hk => by
  rw [List.getElem?_set_ne (by omega)]; exact htail k (by omega)

public theorem vars_mul48_bd (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    (x * 4#64).toNat / 4 = x.toNat ∧ (x * 4#64).toNat % 4 = 0 ∧
    (x * 8#64).toNat / 8 = x.toNat ∧ (x * 8#64).toNat % 8 = 0 := by grind

public theorem vars_arrSet_compactVarsUpdHdr (h : FullHdr) (ncv tgt bst n_un qsi : BitVec 64)
    (vs : ArrVals) : ArrSet (compactVarsUpdHdr h ncv tgt bst n_un qsi) compactVarsArrs vs =
      ArrSet h compactVarsArrs vs := by
  dsimp only [compactVarsUpdHdr]; split <;> simp only [compactVars_arrSet_eq] <;> rfl

private theorem vars_swp_base_eq (h : FullHdr) (hmax_bd : h.max_vars.toNat < 2 ^ 60) :
    h.arena - ((((h.max_vars + 1#64) <<< 2#64) + 7#64) &&& ~~~7#64) =
      h.arena - BitVec.ofNat 64 (swpSchedBytes h) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hsh : ((h.max_vars + 1#64) <<< 2#64).toNat = 4 * (h.max_vars.toNat + 1) := by
    grind (instances := 0)
  have halign : align8 ((h.max_vars + 1#64) <<< 2#64).toNat < 2 ^ 64 := by
    unfold align8; rw [hsh]; omega
  rw [bv64_align8_toNat _ halign, hsh]; unfold align8 swpSchedBytes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem vars_swp_region_open {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64}
    (hmax_bd : h.max_vars.toNat < 2 ^ 60) (hm : (swpSchedRegion h ⋆ R) m) :
    let cap := 2 * ((4 * (h.max_vars.toNat + 1) + 7) / 8)
    let base := h.arena - ((((h.max_vars + 1#64) <<< 2#64) + 7#64) &&& ~~~7#64)
    h.max_vars.toNat + 1 ≤ cap ∧ 4 * cap ≤ 2 ^ 64 ∧
    ∃ sched : List (BitVec 32), sched.length = cap ∧ (array (t := i32) base sched ⋆ R) m := by
  intro cap base
  have hbytes_eq : swpSchedBytes h = 4 * cap := by unfold swpSchedBytes; dsimp only [cap]; omega
  have hcap_ge : h.max_vars.toNat + 1 ≤ cap := by dsimp only [cap]; omega
  have hcap_le : 4 * cap ≤ 2 ^ 64 := by dsimp only [cap]; omega
  refine ⟨hcap_ge, hcap_le, ?_⟩
  have hstep := LeanQbe.T.FC.sep_ex_l'
    (fun _ hm1 => show ∃ s : { sched : List (BitVec 32) // sched.length = cap },
        array (t := i32) base s.1 _ by
      unfold swpSchedRegion at hm1; rw [← vars_swp_base_eq h hmax_bd, hbytes_eq] at hm1
      obtain ⟨sched, hlen, hsched⟩ := region_to_array_bits (b := 4) base cap hcap_le hm1
      exact ⟨⟨sched, hlen⟩, hsched⟩)
    hm
  obtain ⟨⟨sched, hlen⟩, hmem⟩ := hstep
  exact ⟨sched, hlen, hmem⟩

public theorem vars_swp_region_close {h : FullHdr} {sched : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hmax_bd : h.max_vars.toNat < 2 ^ 60)
    (hlen : sched.length = 2 * ((4 * (h.max_vars.toNat + 1) + 7) / 8)) (hm : (array (t := i32)
      (h.arena - ((((h.max_vars + 1#64) <<< 2#64) + 7#64) &&& ~~~7#64)) sched ⋆ R) m) :
    (swpSchedRegion h ⋆ R) m := by
  have hcap_le : 4 * sched.length ≤ 2 ^ 64 := by rw [hlen]; omega
  have hbytes_eq : swpSchedBytes h = 4 * sched.length := by unfold swpSchedBytes; rw [hlen]; omega
  refine sep_mono (fun _ hm1 => ?_) hm
  unfold swpSchedRegion; rw [← vars_swp_base_eq h hmax_bd, hbytes_eq]
  exact array_to_region (t := i32) hcap_le hm1

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsTrailSt (trl0 tpos0 wk1 : List (BitVec 32)) (tend ncv : Nat) where
  ti : BitVec 64
  trlL : List (BitVec 32)
  tposL : List (BitVec 32)
  hti : ti.toNat ≤ tend
  htrl : trlL.length = trl0.length
  htpos : tposL.length = tpos0.length
  htail : ∀ k, ti.toNat ≤ k → trlL[k]? = trl0[k]?
  hok : ∀ i < ti.toNat, let tl := (trl0[i]?.getD 0#32).toNat
    let mv := (wk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
    trlL[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧ ((∀ j, i < j → j < ti.toNat →
      (wk1[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
      (tposL[mv]?.getD 0#32).toNat = i)

public theorem vars_trail_step {trl0 wk1 trlL tposL : List (BitVec 32)}
    {ti : BitVec 64} {ml mv : BitVec 32} (htrl_bd : ti.toNat < trlL.length)
    (hmv_bd : mv.toNat < tposL.length) (hti_bd : ti.toNat < 2 ^ 32)
    (htl_eq : (wk1[(trl0[ti.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = mv.toNat)
    (hml_eq : ml = BitVec.ofNat 32 (2 * mv.toNat + (trl0[ti.toNat]?.getD 0#32).toNat % 2))
    (hok : ∀ i < ti.toNat, let tl := (trl0[i]?.getD 0#32).toNat
      let mvi := (wk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
      trlL[i]? = some (BitVec.ofNat 32 (2 * mvi + tl % 2)) ∧ ((∀ j, i < j → j < ti.toNat →
        (wk1[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mvi) →
        (tposL[mvi]?.getD 0#32).toNat = i)) : ∀ i < ti.toNat + 1,
      let tl := (trl0[i]?.getD 0#32).toNat; let mvi := (wk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
      (trlL.set ti.toNat ml)[i]? = some (BitVec.ofNat 32 (2 * mvi + tl % 2)) ∧
      ((∀ j, i < j → j < ti.toNat + 1 →
        (wk1[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mvi) →
        ((tposL.set mv.toNat (ti.setWidth 32))[mvi]?.getD 0#32).toNat = i) := by
  intro i hi; by_cases hit : i = ti.toNat
  · subst hit
    refine ⟨?_, fun _ => ?_⟩
    · rw [List.getElem?_set_self htrl_bd, hml_eq, htl_eq]
    · rw [htl_eq, List.getElem?_set_self hmv_bd, Option.getD_some, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt hti_bd]
  · obtain ⟨h1, h2⟩ := hok i (by omega)
    refine ⟨?_, fun huniq => ?_⟩
    · rw [List.getElem?_set_ne (Ne.symm hit)]; exact h1
    · have hne : mv.toNat ≠
          (wk1[(trl0[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat := by
        rw [← htl_eq]; exact huniq ti.toNat (by omega) (by omega)
      rw [List.getElem?_set_ne hne]; exact h2 (fun j hj1 hj2 => huniq j hj1 (by omega))

set_option genInjectivity false in
set_option genSizeOf false in
public structure VarsFdecSt (fdec0 wk1 : List (BitVec 32)) (clvl : Nat) where
  li : BitVec 64
  fdecL : List (BitVec 32)
  hli : 1 ≤ li.toNat
  hli_le : li.toNat ≤ clvl + 1
  hfdec : fdecL.length = fdec0.length
  htail : ∀ L, li.toNat ≤ L → fdecL[L]? = fdec0[L]?
  hok : ∀ L, 1 ≤ L → L < li.toNat → let dl := (fdec0[L]?.getD 0#32).toNat
    let mv := (wk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
    fdecL[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2))

public theorem vars_fdec_step {fdec0 wk1 fdecL : List (BitVec 32)}
    {li : BitVec 64} {ml : BitVec 32} (hli_bd : li.toNat < fdecL.length)
    (hml_eq : ml = BitVec.ofNat 32 (2 * (wk1[(fdec0[li.toNat]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32).toNat + (fdec0[li.toNat]?.getD 0#32).toNat % 2))
    (hok : ∀ L, 1 ≤ L → L < li.toNat → let dl := (fdec0[L]?.getD 0#32).toNat
      let mv := (wk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
      fdecL[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2))) : ∀ L, 1 ≤ L → L < li.toNat + 1 →
      let dl := (fdec0[L]?.getD 0#32).toNat; let mv := (wk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
      (fdecL.set li.toNat ml)[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2)) := by
  intro L hL1 hL2; by_cases hLi : L = li.toNat
  · subst hLi; rw [List.getElem?_set_self hli_bd, hml_eq]
  · rw [List.getElem?_set_ne (Ne.symm hLi)]; exact hok L hL1 (by omega)

public theorem vars_rsnAt_neg1 {old_cv : Nat} {wk1 : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {ov : Nat}
    (h : vals0[2 * ov]?.getD 0#8 = 0#8 ∨ lvl0[ov]?.getD 0#32 = 0#32) :
    VarsRsnAt old_cv wk1 vals0 lvl0 rsn0 ov = 0xFFFFFFFF#32 := by simp [VarsRsnAt, h]

public theorem vars_rsnAt_keep {old_cv : Nat} {wk1 : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {ov : Nat}
    (hvp : vals0[2 * ov]?.getD 0#8 ≠ 0#8) (hlv : lvl0[ov]?.getD 0#32 ≠ 0#32)
    (hnb : ¬ (rsn0[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
      (rsn0[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32)) :
    VarsRsnAt old_cv wk1 vals0 lvl0 rsn0 ov = rsn0[ov]?.getD 0xFFFFFFFF#32 := by
  simp only [VarsRsnAt, hvp, hlv, or_self, hnb, ↓reduceIte]

public theorem vars_rsnAt_bin_ok {old_cv : Nat} {wk1 : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {ov : Nat}
    (hvp : vals0[2 * ov]?.getD 0#8 ≠ 0#8) (hlv : lvl0[ov]?.getD 0#32 ≠ 0#32)
    (hrn : rsn0[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hrb : (rsn0[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32)
    (hov2 : ((rsn0[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2) < old_cv)
    (hmv : (wk1[(rsn0[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD
      0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32) : let ot := rsn0[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32
    let mo := (wk1[ot.toNat / 2]?.getD 0xFFFFFFFF#32 <<< 1#32) ||| (ot &&& 1#32)
    VarsRsnAt old_cv wk1 vals0 lvl0 rsn0 ov = (mo &&& 0x7FFFFFFF#32) ||| 0x80000000#32 := by
  simp only [VarsRsnAt, hvp, hlv, or_self, ne_eq, hrn, not_false_eq_true, hrb, and_self, hov2, hmv,
    ↓reduceIte]

public theorem vars_rsnAt_bin_neg1 {old_cv : Nat} {wk1 : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {ov : Nat}
    (hvp : vals0[2 * ov]?.getD 0#8 ≠ 0#8) (hlv : lvl0[ov]?.getD 0#32 ≠ 0#32)
    (hrn : rsn0[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hrb : (rsn0[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32)
    (hno : ¬ (((rsn0[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2) < old_cv ∧
      (wk1[(rsn0[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD
        0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32)) :
    VarsRsnAt old_cv wk1 vals0 lvl0 rsn0 ov = 0xFFFFFFFF#32 := by
  simp only [VarsRsnAt, hvp, hlv, or_self, ne_eq, hrn, not_false_eq_true, hrb, and_self, hno,
    ↓reduceIte]

public theorem vars_shl1_or1 {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    ((x <<< 1#64) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem vars_shl1_nat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by grind

public theorem vars_shl1_or1_nat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    ((x <<< (1 : Nat)) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem vars_neg_sext_trunc (v : BitVec 8) :
    BitVec.setWidth 8 (-BitVec.signExtend 32 v) = -v := by grind

public theorem vars_loop2_mf_body_proofs {vs0 : ArrVals} {ncv old_cv : Nat}
    (st2 : VarsLoop2St vs0 ncv old_cv) {ov : BitVec 32} {mf_val : BitVec 8}
    {vL0 vL1 phL ptL pbL wbL : List (BitVec 8)}
    {fl1 lvL rsL qsL : List (BitVec 32)} {scL : List (BitVec 64)}
    (hwk : vs0.work_stk2[st2.nv.toNat]? = some ov) (hlv0 : vs0.level[ov.toNat]? = some 0#32)
    (hv00 : vs0.values[2 * ov.toNat]? = some mf_val) (hmf_ne : mf_val ≠ 0#8)
    (hv0 : vL0 = st2.mid.valsL.set (2 * st2.nv.toNat) mf_val)
    (hv1 : vL1 = vL0.set (2 * st2.nv.toNat + 1) (-mf_val))
    (hfl : fl1 = st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]?.getD 0#32))
    (hlv : lvL = st2.mid.levelL.set st2.nv.toNat 0#32)
    (hrs : rsL = st2.mid.reasonL.set st2.nv.toNat 0xFFFFFFFF#32)
    (hph : phL = st2.mid.phL.set st2.nv.toNat 0#8) (hpt : ptL = st2.mid.ptL.set st2.nv.toNat 0#8)
    (hpb : pbL = st2.mid.pbL.set st2.nv.toNat 0#8) (hwb : wbL = st2.mid.wbL.set st2.nv.toNat 1#8)
    (hsc : scL = st2.mid.scL.set st2.nv.toNat 0#64) (hqs : qsL = st2.mid.qsL.set st2.nv.toNat 0#32)
    (h20 : 2 * st2.nv.toNat < st2.mid.valsL.length) (h21 : 2 * st2.nv.toNat + 1 < vL0.length)
    (hlv_bd : st2.nv.toNat < st2.mid.levelL.length)
    (hrs_bd : st2.nv.toNat < st2.mid.reasonL.length) :
    VarsValLvlOk (st2.nv.toNat + 1) vs0.work_stk2 vs0.values vs0.level vL1 lvL ∧
    VarsRsnOk (st2.nv.toNat + 1) old_cv
      vs0.work_stk2 vs0.work_stk1 vs0.values vs0.level vs0.reason rsL ∧
    (∀ k, 2 * (st2.nv.toNat + 1) ≤ k → vL1[k]? = vs0.values[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → lvL[k]? = vs0.level[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → rsL[k]? = vs0.reason[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → fl1[k]? = vs0.flags[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → phL[k]? = vs0.phases[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → ptL[k]? = vs0.phases_target[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → pbL[k]? = vs0.phases_best[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → wbL[k]? = vs0.walk_best[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → scL[k]? = vs0.score[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → qsL[k]? = vs0.q_stamp[k]?) := by
  have hwk_n : (vs0.work_stk2[st2.nv.toNat]?.getD 0#32).toNat = ov.toNat := by
    rw [hwk, Option.getD_some]
  refine ⟨?_, ?_, ?_, hlv ▸ vars_loop2_tail_set_self st2.htail_lvl,
    hrs ▸ vars_loop2_tail_set_self st2.htail_rsn, hfl ▸ vars_loop2_tail_set_self st2.htail_fl,
    hph ▸ vars_loop2_tail_set_self st2.htail_ph, hpt ▸ vars_loop2_tail_set_self st2.htail_pt,
    hpb ▸ vars_loop2_tail_set_self st2.htail_pb, hwb ▸ vars_loop2_tail_set_self st2.htail_wb,
    hsc ▸ vars_loop2_tail_set_self st2.htail_sc, hqs ▸ vars_loop2_tail_set_self st2.htail_qs⟩
  · rw [hv1, hv0, hlv]
    refine vars_valLvlOk_step st2.hvl h20 (hv0 ▸ h21) hlv_bd hwk_n hlv0.symm hv00.symm
      (Or.inr ⟨hlv0, by rw [hv00, Option.getD_some]; exact hmf_ne, by rw [hv00, Option.getD_some]⟩)
  · rw [hrs]; refine vars_rsnOk_step st2.hrsn hrs_bd ?_
    rw [hwk_n]; simp only [VarsRsnAt, hlv0, Option.getD_some, or_true, ↓reduceIte]
  · intro k hk
    rw [hv1, hv0, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact st2.htail_vals k (by omega)

@[expose] public noncomputable def vars_loop2_mf_body {vs0 : ArrVals} {ncv old_cv : Nat}
    (st2 : VarsLoop2St vs0 ncv old_cv) {ov : BitVec 32} {mf_val : BitVec 8}
    {vL0 vL1 phL ptL pbL wbL : List (BitVec 8)}
    {fl1 lvL rsL qsL qpL qnL psL : List (BitVec 32)} {scL : List (BitVec 64)}
    (hwk : vs0.work_stk2[st2.nv.toNat]? = some ov) (hlv0 : vs0.level[ov.toNat]? = some 0#32)
    (hv00 : vs0.values[2 * ov.toNat]? = some mf_val) (hmf_ne : mf_val ≠ 0#8)
    (hv0 : vL0 = st2.mid.valsL.set (2 * st2.nv.toNat) mf_val)
    (hv1 : vL1 = vL0.set (2 * st2.nv.toNat + 1) (-mf_val))
    (hfl : fl1 = st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]?.getD 0#32))
    (hlv : lvL = st2.mid.levelL.set st2.nv.toNat 0#32)
    (hrs : rsL = st2.mid.reasonL.set st2.nv.toNat 0xFFFFFFFF#32)
    (hph : phL = st2.mid.phL.set st2.nv.toNat 0#8) (hpt : ptL = st2.mid.ptL.set st2.nv.toNat 0#8)
    (hpb : pbL = st2.mid.pbL.set st2.nv.toNat 0#8) (hwb : wbL = st2.mid.wbL.set st2.nv.toNat 1#8)
    (hsc : scL = st2.mid.scL.set st2.nv.toNat 0#64) (hqs : qsL = st2.mid.qsL.set st2.nv.toNat 0#32)
    (hlen_v0 : vL0.length = st2.mid.valsL.length) (hlen_v1 : vL1.length = vL0.length)
    (hlen_fl : fl1.length = st2.mid.flagsL.length) (hlen_lv : lvL.length = st2.mid.levelL.length)
    (hlen_rs : rsL.length = st2.mid.reasonL.length) (hlen_ph : phL.length = st2.mid.phL.length)
    (hlen_pt : ptL.length = st2.mid.ptL.length) (hlen_pb : pbL.length = st2.mid.pbL.length)
    (hlen_wb : wbL.length = st2.mid.wbL.length) (hlen_sc : scL.length = st2.mid.scL.length)
    (hlen_qs : qsL.length = st2.mid.qsL.length) (hlen_qp : qpL.length = st2.mid.qpL.length)
    (hlen_qn : qnL.length = st2.mid.qnL.length) (hlen_ps : psL.length = st2.mid.posL.length)
    (h20 : 2 * st2.nv.toNat < st2.mid.valsL.length) (h21 : 2 * st2.nv.toNat + 1 < vL0.length)
    (hlv_bd : st2.nv.toNat < st2.mid.levelL.length)
    (hrs_bd : st2.nv.toNat < st2.mid.reasonL.length) : VarsLoop2BodySt vs0 st2.nv.toNat old_cv :=
  let pf := vars_loop2_mf_body_proofs st2 hwk hlv0 hv00 hmf_ne hv0 hv1 hfl hlv hrs hph hpt hpb
    hwb hsc hqs h20 h21 hlv_bd hrs_bd
  { tgt_asg := st2.tgt_asg, bst_asg := st2.bst_asg, n_unass := st2.n_unass
    mid := ⟨vL1, fl1, lvL, rsL, phL, ptL, pbL, wbL, scL, qsL, qpL, qnL, psL,
      hlen_v1.trans hlen_v0 |>.trans st2.mid.hvals,
      hlen_fl.trans st2.mid.hflags, hlen_lv.trans st2.mid.hlevel,
      hlen_rs.trans st2.mid.hreason, hlen_ph.trans st2.mid.hph, hlen_pt.trans st2.mid.hpt,
      hlen_pb.trans st2.mid.hpb, hlen_wb.trans st2.mid.hwb, hlen_sc.trans st2.mid.hsc,
      hlen_qs.trans st2.mid.hqs, hlen_qp.trans st2.mid.hqp, hlen_qn.trans st2.mid.hqn,
      hlen_ps.trans st2.mid.hpos⟩
    hvl := pf.1, hrsn := pf.2.1, htail_vals := pf.2.2.1, htail_lvl := pf.2.2.2.1,
    htail_rsn := pf.2.2.2.2.1, htail_fl := pf.2.2.2.2.2.1, htail_ph := pf.2.2.2.2.2.2.1,
    htail_pt := pf.2.2.2.2.2.2.2.1, htail_pb := pf.2.2.2.2.2.2.2.2.1,
    htail_wb := pf.2.2.2.2.2.2.2.2.2.1, htail_sc := pf.2.2.2.2.2.2.2.2.2.2.1,
    htail_qs := pf.2.2.2.2.2.2.2.2.2.2.2 }

public theorem vars_loop2_reg_body_proofs {vs0 : ArrVals} {ncv old_cv : Nat}
    (st2 : VarsLoop2St vs0 ncv old_cv) {ov : BitVec 32} {vL0 vL1 phL ptL pbL wbL : List (BitVec 8)}
    {fl1 lvL qsL : List (BitVec 32)} {scL : List (BitVec 64)}
    (hwk : vs0.work_stk2[st2.nv.toNat]? = some ov)
    (hv0 : vL0 = st2.mid.valsL.set (2 * st2.nv.toNat) (vs0.values[2 * ov.toNat]?.getD 0#8))
    (hv1 : vL1 = vL0.set (2 * st2.nv.toNat + 1) (vs0.values[2 * ov.toNat + 1]?.getD 0#8))
    (hfl : fl1 = st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]?.getD 0#32))
    (hlv : lvL = st2.mid.levelL.set st2.nv.toNat (vs0.level[ov.toNat]?.getD 0#32))
    (hph : phL = st2.mid.phL.set st2.nv.toNat (vs0.phases[ov.toNat]?.getD 0#8))
    (hpt : ptL = st2.mid.ptL.set st2.nv.toNat (vs0.phases_target[ov.toNat]?.getD 0#8))
    (hpb : pbL = st2.mid.pbL.set st2.nv.toNat (vs0.phases_best[ov.toNat]?.getD 0#8))
    (hwb : wbL = st2.mid.wbL.set st2.nv.toNat (vs0.walk_best[ov.toNat]?.getD 0#8))
    (hsc : scL = st2.mid.scL.set st2.nv.toNat (vs0.score[ov.toNat]?.getD 0#64))
    (hqs : qsL = st2.mid.qsL.set st2.nv.toNat (vs0.q_stamp[ov.toNat]?.getD 0#32))
    (h20 : 2 * st2.nv.toNat < st2.mid.valsL.length)
    (h21 : 2 * st2.nv.toNat + 1 < vL0.length) (hlv_bd : st2.nv.toNat < st2.mid.levelL.length)
    (hov20 : 2 * ov.toNat < vs0.values.length) (hov21 : 2 * ov.toNat + 1 < vs0.values.length)
    (hovlv : ov.toNat < vs0.level.length) :
    VarsValLvlOk (st2.nv.toNat + 1) vs0.work_stk2 vs0.values vs0.level vL1 lvL ∧
    (∀ k, 2 * (st2.nv.toNat + 1) ≤ k → vL1[k]? = vs0.values[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → lvL[k]? = vs0.level[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → fl1[k]? = vs0.flags[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → phL[k]? = vs0.phases[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → ptL[k]? = vs0.phases_target[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → pbL[k]? = vs0.phases_best[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → wbL[k]? = vs0.walk_best[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → scL[k]? = vs0.score[k]?) ∧
    (∀ k, st2.nv.toNat + 1 ≤ k → qsL[k]? = vs0.q_stamp[k]?) := by
  have hwk_n : (vs0.work_stk2[st2.nv.toNat]?.getD 0#32).toNat = ov.toNat := by
    rw [hwk, Option.getD_some]
  refine ⟨?_, ?_, hlv ▸ vars_loop2_tail_set_self st2.htail_lvl,
    hfl ▸ vars_loop2_tail_set_self st2.htail_fl, hph ▸ vars_loop2_tail_set_self st2.htail_ph,
    hpt ▸ vars_loop2_tail_set_self st2.htail_pt, hpb ▸ vars_loop2_tail_set_self st2.htail_pb,
    hwb ▸ vars_loop2_tail_set_self st2.htail_wb, hsc ▸ vars_loop2_tail_set_self st2.htail_sc,
    hqs ▸ vars_loop2_tail_set_self st2.htail_qs⟩
  · rw [hv1, hv0, hlv]
    refine vars_valLvlOk_step st2.hvl h20 (hv0 ▸ h21) hlv_bd hwk_n ?_ ?_ (Or.inl ⟨rfl, hov21⟩)
    · rw [List.getElem?_eq_getElem hovlv, Option.getD_some]
    · rw [List.getElem?_eq_getElem hov20, Option.getD_some]
  · intro k hk
    rw [hv1, hv0, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact st2.htail_vals k (by omega)

@[expose] public noncomputable def vars_loop2_reg_body {vs0 : ArrVals} {ncv old_cv : Nat}
    (st2 : VarsLoop2St vs0 ncv old_cv) (stR : VarsLoop2RsnSt vs0 st2.nv.toNat old_cv)
    (tgt' bst' n_un' : BitVec 64) {ov : BitVec 32} {vL0 vL1 phL ptL pbL wbL : List (BitVec 8)}
    {fl1 lvL qsL qpL qnL psL : List (BitVec 32)} {scL : List (BitVec 64)}
    (hwk : vs0.work_stk2[st2.nv.toNat]? = some ov)
    (hv0 : vL0 = st2.mid.valsL.set (2 * st2.nv.toNat) (vs0.values[2 * ov.toNat]?.getD 0#8))
    (hv1 : vL1 = vL0.set (2 * st2.nv.toNat + 1) (vs0.values[2 * ov.toNat + 1]?.getD 0#8))
    (hfl : fl1 = st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]?.getD 0#32))
    (hlv : lvL = st2.mid.levelL.set st2.nv.toNat (vs0.level[ov.toNat]?.getD 0#32))
    (hph : phL = st2.mid.phL.set st2.nv.toNat (vs0.phases[ov.toNat]?.getD 0#8))
    (hpt : ptL = st2.mid.ptL.set st2.nv.toNat (vs0.phases_target[ov.toNat]?.getD 0#8))
    (hpb : pbL = st2.mid.pbL.set st2.nv.toNat (vs0.phases_best[ov.toNat]?.getD 0#8))
    (hwb : wbL = st2.mid.wbL.set st2.nv.toNat (vs0.walk_best[ov.toNat]?.getD 0#8))
    (hsc : scL = st2.mid.scL.set st2.nv.toNat (vs0.score[ov.toNat]?.getD 0#64))
    (hqs : qsL = st2.mid.qsL.set st2.nv.toNat (vs0.q_stamp[ov.toNat]?.getD 0#32))
    (hlen_v0 : vL0.length = st2.mid.valsL.length) (hlen_v1 : vL1.length = vL0.length)
    (hlen_fl : fl1.length = st2.mid.flagsL.length) (hlen_lv : lvL.length = st2.mid.levelL.length)
    (hlen_ph : phL.length = st2.mid.phL.length) (hlen_pt : ptL.length = st2.mid.ptL.length)
    (hlen_pb : pbL.length = st2.mid.pbL.length) (hlen_wb : wbL.length = st2.mid.wbL.length)
    (hlen_sc : scL.length = st2.mid.scL.length) (hlen_qs : qsL.length = st2.mid.qsL.length)
    (hlen_qp : qpL.length = st2.mid.qpL.length) (hlen_qn : qnL.length = st2.mid.qnL.length)
    (hlen_ps : psL.length = st2.mid.posL.length) (h20 : 2 * st2.nv.toNat < st2.mid.valsL.length)
    (h21 : 2 * st2.nv.toNat + 1 < vL0.length) (hlv_bd : st2.nv.toNat < st2.mid.levelL.length)
    (hov20 : 2 * ov.toNat < vs0.values.length) (hov21 : 2 * ov.toNat + 1 < vs0.values.length)
    (hovlv : ov.toNat < vs0.level.length) : VarsLoop2BodySt vs0 st2.nv.toNat old_cv :=
  let pf := vars_loop2_reg_body_proofs st2 hwk hv0 hv1 hfl hlv hph hpt hpb hwb hsc hqs h20 h21
    hlv_bd hov20 hov21 hovlv
  { tgt_asg := tgt', bst_asg := bst', n_unass := n_un'
    mid := ⟨vL1, fl1, lvL, stR.rsnL, phL, ptL, pbL, wbL, scL, qsL, qpL, qnL, psL,
      hlen_v1.trans hlen_v0 |>.trans st2.mid.hvals,
      hlen_fl.trans st2.mid.hflags, hlen_lv.trans st2.mid.hlevel, stR.hrsn_len,
      hlen_ph.trans st2.mid.hph, hlen_pt.trans st2.mid.hpt, hlen_pb.trans st2.mid.hpb,
      hlen_wb.trans st2.mid.hwb, hlen_sc.trans st2.mid.hsc, hlen_qs.trans st2.mid.hqs,
      hlen_qp.trans st2.mid.hqp, hlen_qn.trans st2.mid.hqn, hlen_ps.trans st2.mid.hpos⟩
    hvl := pf.1, hrsn := stR.hrsn, htail_vals := pf.2.1, htail_rsn := stR.htail,
    htail_lvl := pf.2.2.1, htail_fl := pf.2.2.2.1, htail_ph := pf.2.2.2.2.1,
    htail_pt := pf.2.2.2.2.2.1, htail_pb := pf.2.2.2.2.2.2.1, htail_wb := pf.2.2.2.2.2.2.2.1,
    htail_sc := pf.2.2.2.2.2.2.2.2.1, htail_qs := pf.2.2.2.2.2.2.2.2.2 }

public theorem vars_loop3_step_proofs {vs0 : ArrVals} {ncv old_cv : Nat}
    (st3 : VarsLoop3St vs0 ncv old_cv) (hv_lt : st3.v.toNat < old_cv)
    (hv1_bd : st3.v.toNat + 1 < 2 ^ 64) {vL0 vL1 : List (BitVec 8)} {lv1 rs1 : List (BitVec 32)}
    (hv0 : vL0 = st3.mid.valsL.set (2 * st3.v.toNat) 0#8)
    (hv1 : vL1 = vL0.set (2 * st3.v.toNat + 1) 0#8)
    (hlv : lv1 = st3.mid.levelL.set st3.v.toNat 0#32)
    (hrs : rs1 = st3.mid.reasonL.set st3.v.toNat 0xFFFFFFFF#32) :
    ncv ≤ (st3.v + 1#64).toNat ∧ (st3.v + 1#64).toNat ≤ old_cv ∧
    VarsValLvlOk ncv vs0.work_stk2 vs0.values vs0.level vL1 lv1 ∧
    VarsRsnOk ncv old_cv vs0.work_stk2 vs0.work_stk1 vs0.values vs0.level vs0.reason rs1 := by
  have hv_add := bv64_add1_toNat hv1_bd
  refine ⟨by rw [hv_add]; have := st3.hv_ge; omega, by rw [hv_add]; exact hv_lt, ?_, ?_⟩
  · rw [hv1, hv0, hlv]; exact vars_valLvlOk_clear _ st3.hv_ge st3.hvl
  · rw [hrs]; exact vars_rsnOk_clear st3.hv_ge st3.hrsn

@[expose] public noncomputable def vars_loop3_step {vs0 : ArrVals} {ncv old_cv : Nat}
    (st3 : VarsLoop3St vs0 ncv old_cv) (hv_lt : st3.v.toNat < old_cv)
    (hv1_bd : st3.v.toNat + 1 < 2 ^ 64) {vL0 vL1 ph1 pt1 pb1 wb1 : List (BitVec 8)}
    {fl1 lv1 rs1 qs1 qp1 qn1 ps1 : List (BitVec 32)} {sc1 : List (BitVec 64)}
    (hv0 : vL0 = st3.mid.valsL.set (2 * st3.v.toNat) 0#8)
    (hv1 : vL1 = vL0.set (2 * st3.v.toNat + 1) 0#8)
    (hlv : lv1 = st3.mid.levelL.set st3.v.toNat 0#32)
    (hrs : rs1 = st3.mid.reasonL.set st3.v.toNat 0xFFFFFFFF#32)
    (hlen_v0 : vL0.length = st3.mid.valsL.length) (hlen_v1 : vL1.length = vL0.length)
    (hlen_fl : fl1.length = st3.mid.flagsL.length) (hlen_lv : lv1.length = st3.mid.levelL.length)
    (hlen_rs : rs1.length = st3.mid.reasonL.length) (hlen_sc : sc1.length = st3.mid.scL.length)
    (hlen_ph : ph1.length = st3.mid.phL.length) (hlen_pt : pt1.length = st3.mid.ptL.length)
    (hlen_pb : pb1.length = st3.mid.pbL.length) (hlen_wb : wb1.length = st3.mid.wbL.length)
    (hlen_qs : qs1.length = st3.mid.qsL.length) (hlen_qp : qp1.length = st3.mid.qpL.length)
    (hlen_qn : qn1.length = st3.mid.qnL.length) (hlen_ps : ps1.length = st3.mid.posL.length) :
    VarsLoop3St vs0 ncv old_cv :=
  let pf := vars_loop3_step_proofs st3 hv_lt hv1_bd hv0 hv1 hlv hrs
  { v := st3.v + 1#64
    mid := ⟨vL1, fl1, lv1, rs1, ph1, pt1, pb1, wb1, sc1, qs1, qp1, qn1, ps1,
      hlen_v1.trans hlen_v0 |>.trans st3.mid.hvals,
      hlen_fl.trans st3.mid.hflags, hlen_lv.trans st3.mid.hlevel,
      hlen_rs.trans st3.mid.hreason, hlen_ph.trans st3.mid.hph, hlen_pt.trans st3.mid.hpt,
      hlen_pb.trans st3.mid.hpb, hlen_wb.trans st3.mid.hwb, hlen_sc.trans st3.mid.hsc,
      hlen_qs.trans st3.mid.hqs, hlen_qp.trans st3.mid.hqp, hlen_qn.trans st3.mid.hqn,
      hlen_ps.trans st3.mid.hpos⟩
    hv_ge := pf.1, hv := pf.2.1, hvl := pf.2.2.1, hrsn := pf.2.2.2 }

public structure VarsMfLoopBds (vs : ArrVals) (nv : BitVec 64) (old_cv : Nat) : Prop where
  hnv_wk : nv.toNat < vs.work_stk2.length
  hnv4_div : (nv * 4#64).toNat / 4 = nv.toNat
  hnv_idx : (nv * 4#64).toNat / 4 < vs.work_stk2.length
  hov_lt_old : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat < old_cv
  hov_v0 : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) <<< 1#64).toNat <
    vs.values.length
  hov_lv : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 4#64).toNat / 4 <
    vs.level.length
  hnv1 : (nv + 1#64).toNat = nv.toNat + 1
  hidx4 : nv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = nv.toNat
  hov_wk_eq : vs.work_stk2[nv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
    rw [hidx4]; exact hnv_wk) = vs.work_stk2[nv.toNat]'hnv_wk
  hov_mul4 : (vs.work_stk2[nv.toNat]'hnv_wk).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
    (vs.work_stk2[nv.toNat]'hnv_wk).toNat
  hov_lt_v : 2 * (vs.work_stk2[nv.toNat]'hnv_wk).toNat < vs.values.length
  hov_lt_l : (vs.work_stk2[nv.toNat]'hnv_wk).toNat < vs.level.length

public theorem vars_mf_loop_bds {h : FullHdr} {vs : ArrVals} {old_cv ncv nv : BitVec 64}
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hnv_lt : nv.toNat < ncv.toNat) : VarsMfLoopBds vs nv old_cv.toNat :=
  have hnv_max : nv.toNat < h.max_vars.toNat := by omega
  have hnv_wk : nv.toNat < vs.work_stk2.length := by have := hL.work_stk2; omega
  have hm48 := vars_mul48_bd nv (by omega)
  have hnv_idx : (nv * 4#64).toNat / 4 < vs.work_stk2.length := by rw [hm48.1]; exact hnv_wk
  have hov_eq : vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx = vs.work_stk2[nv.toNat]'hnv_wk := by
    congr 1; exact hm48.1
  have hov_lt_old_cv : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat <
      old_cv.toNat := by
    rw [bv32_setWidth64_toNat, hov_eq]; have htmp := (hstk_lt nv.toNat hnv_lt).2
    rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
  have hov_lt_max : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat <
      h.max_vars.toNat := by omega
  have hm48o := vars_mul48_bd (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64)
    (by omega)
  have hidx4 : nv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = nv.toNat := by omega
  have hov_wk_eq : vs.work_stk2[nv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
      rw [hidx4]; exact hnv_wk) = vs.work_stk2[nv.toNat]'hnv_wk := by congr 1
  have hov_lt_ov : (vs.work_stk2[nv.toNat]'hnv_wk).toNat < old_cv.toNat := by
    have := hov_lt_old_cv; rwa [bv32_setWidth64_toNat, hov_eq] at this
  { hnv_wk := hnv_wk, hnv4_div := hm48.1, hnv_idx := hnv_idx
    hov_lt_old := hov_lt_old_cv
    hov_v0 := by rw [bv64_shl1_bv_toNat (by omega), hL.values]; omega
    hov_lv := by rw [hm48o.1]; have := hL.level; omega
    hnv1 := bv64_add1_toNat (by omega)
    hidx4 := hidx4, hov_wk_eq := hov_wk_eq
    hov_mul4 := by omega
    hov_lt_v := by have := hL.values; omega
    hov_lt_l := by have := hL.level; omega }

public structure VarsLoop2Bds (vs : ArrVals) (mid : VarsMidSt vs) (nv : BitVec 64)
    (old_cv : Nat) : Prop where
  hnv_wk : nv.toNat < vs.work_stk2.length
  hnv4_div : (nv * 4#64).toNat / 4 = nv.toNat
  hnv4_mod : (nv * 4#64).toNat % 4 = 0
  hnv8_div : (nv * 8#64).toNat / 8 = nv.toNat
  hnv8_mod : (nv * 8#64).toNat % 8 = 0
  hnv_idx : (nv * 4#64).toNat / 4 < vs.work_stk2.length
  hov_eq : vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx = vs.work_stk2[nv.toNat]'hnv_wk
  hov_lt_old : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat < old_cv
  hov4_div : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 4#64).toNat / 4 =
    (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat
  hov4_mod : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 4#64).toNat % 4 = 0
  hov8_div : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 8#64).toNat / 8 =
    (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat
  hov8_mod : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 8#64).toNat % 8 = 0
  hnv_fl : (nv * 4#64).toNat / 4 < mid.flagsL.length
  hov_fl : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 4#64).toNat / 4 <
    mid.flagsL.length
  hnv_v0 : (nv <<< 1#64).toNat < mid.valsL.length
  hnv_v1 : ((nv <<< 1#64) ||| 1#64).toNat < (mid.valsL.set (nv <<< 1#64).toNat 0#8).length
  hov_v0 : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) <<< 1#64).toNat <
    mid.valsL.length
  hov_v1 : (((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) <<< 1#64) |||
    1#64).toNat < mid.valsL.length
  hnv_lv : (nv * 4#64).toNat / 4 < mid.levelL.length
  hov_lv : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 4#64).toNat / 4 <
    mid.levelL.length
  hnv_rs : (nv * 4#64).toNat / 4 < mid.reasonL.length
  hov_rs : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 4#64).toNat / 4 <
    mid.reasonL.length
  hnv_ph : nv.toNat < mid.phL.length
  hov_ph : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat < mid.phL.length
  hnv_pt : nv.toNat < mid.ptL.length
  hov_pt : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat < mid.ptL.length
  hnv_pb : nv.toNat < mid.pbL.length
  hov_pb : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat < mid.pbL.length
  hnv_wb : nv.toNat < mid.wbL.length
  hov_wb : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat < mid.wbL.length
  hnv_sc : (nv * 8#64).toNat / 8 < mid.scL.length
  hov_sc : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 8#64).toNat / 8 <
    mid.scL.length
  hnv_qs : (nv * 4#64).toNat / 4 < mid.qsL.length
  hov_qs : ((vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64) * 4#64).toNat / 4 <
    mid.qsL.length
  hnv_qp : (nv * 4#64).toNat / 4 < mid.qpL.length
  hnv_qn : (nv * 4#64).toNat / 4 < mid.qnL.length
  hnv_ps : (nv * 4#64).toNat / 4 < mid.posL.length

public theorem vars_loop2_bds {h : FullHdr} {vs : ArrVals} (mid : VarsMidSt vs)
    {old_cv ncv nv : BitVec 64}
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hnv_lt : nv.toNat < ncv.toNat) : VarsLoop2Bds vs mid nv old_cv.toNat :=
  have hnv_max : nv.toNat < h.max_vars.toNat := by omega
  have hnv_wk : nv.toNat < vs.work_stk2.length := by have := hL.work_stk2; omega
  have hm48 := vars_mul48_bd nv (by omega)
  have hnv_idx : (nv * 4#64).toNat / 4 < vs.work_stk2.length := by rw [hm48.1]; exact hnv_wk
  have hov_eq : vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx = vs.work_stk2[nv.toNat]'hnv_wk := by
    congr 1; exact hm48.1
  have hov_lt_old : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat <
      old_cv.toNat := by
    rw [bv32_setWidth64_toNat, hov_eq]; have htmp := (hstk_lt nv.toNat hnv_lt).2
    rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
  have hov_lt_max : (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64).toNat <
      h.max_vars.toNat := by omega
  have hm48o := vars_mul48_bd (vs.work_stk2[(nv * 4#64).toNat / 4]'hnv_idx |>.setWidth 64)
    (by omega)
  { hnv_wk := hnv_wk, hnv4_div := hm48.1, hnv4_mod := hm48.2.1, hnv8_div := hm48.2.2.1,
    hnv8_mod := hm48.2.2.2, hnv_idx := hnv_idx, hov_eq := hov_eq, hov_lt_old := hov_lt_old,
    hov4_div := hm48o.1, hov4_mod := hm48o.2.1, hov8_div := hm48o.2.2.1, hov8_mod := hm48o.2.2.2,
    hnv_fl := (by rw [hm48.1, mid.hflags]; have := hL.flags; omega),
    hov_fl := (by rw [hm48o.1, mid.hflags]; have := hL.flags; omega),
    hnv_v0 := (by rw [bv64_shl1_bv_toNat (by omega), mid.hvals, hL.values]; omega),
    hnv_v1 := (by rw [List.length_set, vars_shl1_or1 (by omega), mid.hvals, hL.values]; omega),
    hov_v0 := (by rw [bv64_shl1_bv_toNat (by omega), mid.hvals, hL.values]; omega),
    hov_v1 := (by rw [vars_shl1_or1 (by omega), mid.hvals, hL.values]; omega),
    hnv_lv := (by rw [hm48.1, mid.hlevel]; have := hL.level; omega),
    hov_lv := (by rw [hm48o.1, mid.hlevel]; have := hL.level; omega),
    hnv_rs := (by rw [hm48.1, mid.hreason]; have := hL.reason; omega),
    hov_rs := (by rw [hm48o.1, mid.hreason]; have := hL.reason; omega),
    hnv_ph := (by rw [mid.hph]; have := hL.phases; omega),
    hov_ph := (by rw [mid.hph]; have := hL.phases; omega),
    hnv_pt := (by rw [mid.hpt]; have := hL.phases_target; omega),
    hov_pt := (by rw [mid.hpt]; have := hL.phases_target; omega),
    hnv_pb := (by rw [mid.hpb]; have := hL.phases_best; omega),
    hov_pb := (by rw [mid.hpb]; have := hL.phases_best; omega),
    hnv_wb := (by rw [mid.hwb]; have := hL.walk_best; omega),
    hov_wb := (by rw [mid.hwb]; have := hL.walk_best; omega),
    hnv_sc := (by rw [hm48.2.2.1, mid.hsc]; have := hL.score; omega),
    hov_sc := (by rw [hm48o.2.2.1, mid.hsc]; have := hL.score; omega),
    hnv_qs := (by rw [hm48.1, mid.hqs]; have := hL.q_stamp; omega),
    hov_qs := (by rw [hm48o.1, mid.hqs]; have := hL.q_stamp; omega),
    hnv_qp := (by rw [hm48.1, mid.hqp]; have := hL.q_prev; omega),
    hnv_qn := (by rw [hm48.1, mid.hqn]; have := hL.q_next; omega),
    hnv_ps := (by rw [hm48.1, mid.hpos]; have := hL.pos; omega) }

end LeanQbe.T.Examples.Kissat.Proofs.Compact
