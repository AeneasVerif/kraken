/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Pure Definitions & Footprints for `Spec.Backtrack` (`Spec/Backtrack/Base.lean`)

Small-footprint spatial memory predicates (`AssignMem`, `SavePhasesMem`, `BacktrackRawMem`,
`BacktrackMem`), header update helpers, pure trail unwind (`btKeptList`), and trail-only
invariant (`BacktrackTrailInv`) shared across the `6` per-function specifications in
`Spec/Backtrack/*.lean` (`0` `: Spec` contracts, `0` theorems, `0` `Src.*` imports,
`0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Literal Assignment Footprint & Post (`kissat_assign*`) -/

/-- Well-formedness preconditions for `kissat_assign_at_level` and `kissat_assign`. -/
structure AssignOk (h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) : Prop where
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  max_vars_lt : h.max_vars.toNat < 2 ^ 31
  vals_len : 2 * h.cur_vars.toNat ≤ vals.length
  ph_len : h.cur_vars.toNat ≤ ph.length
  fl_len : h.cur_vars.toNat ≤ fl.length
  lvl_len : h.cur_vars.toNat ≤ lvl.length
  rsns_len : h.cur_vars.toNat ≤ rsns.length
  tpos_len : h.cur_vars.toNat ≤ tpos.length
  trl_len : h.max_vars.toNat ≤ trl.length

/-- Minimal `7`-array spatial footprint of `kissat_assign_at_level` and `kissat_assign`. -/
abbrev AssignMem (p : BitVec 64) (h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.phases ph ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
    array (t := i32) h.trail_pos tpos

/-- Pure `FullHdr` update performed on the active branch of `kissat_assign_at_level`. -/
@[expose] noncomputable def assignHdrSet (h : FullHdr) (lit : BitVec 32)
    (fl : List (BitVec 32)) (alvl : BitVec 32) : FullHdr :=
  let v := lit.toNat / 2
  let unass' :=
    if (fl[v]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat then h.unassigned - 1#64
    else h.unassigned
  let unfl' := if alvl = 0#32 then h.unflushed + 1#64 else h.unflushed
  ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed unfl'

/-- Post-state memory footprint on the active branch of `kissat_assign_at_level`. -/
@[expose] def assignPostMem (p : BitVec 64) (h : FullHdr) (vals ph : List (BitVec 8))
    (fl lvl rsns trl tpos : List (BitVec 32)) (lit rsn alvl : BitVec 32)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let v := lit.toNat / 2
  let vals' := (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
  let ph' :=
    if h.probing = 0#64 then ph.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else ph
  let fl' := if alvl = 0#32 then fl.set v (fl[v]?.getD 0#32 &&& ~~~1#32) else fl
  let lvl' := lvl.set v alvl
  let rsns' := rsns.set v (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn)
  let tpos' := tpos.set v (BitVec.ofNat 32 h.trail_end.toNat)
  let trl' := trl.set h.trail_end.toNat lit
  AssignMem p (assignHdrSet h lit fl alvl) vals' ph' fl' lvl' rsns' trl' tpos' ⋆ R

/-- Additional array-length preconditions needed when `kissat_assign_at_level` deactivates a
level-0 variable via `kissat_deactivate_variable`. -/
structure AssignDeactOk (h : FullHdr) (qp qn qs hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) : Prop where
  qp_len : h.cur_vars.toNat ≤ qp.length
  qn_len : h.cur_vars.toNat ≤ qn.length
  qs_len : h.cur_vars.toNat ≤ qs.length
  hp_len : h.cur_vars.toNat ≤ hp.length
  ps_len : h.cur_vars.toNat ≤ ps.length
  sc_len : h.cur_vars.toNat ≤ sc.length

/-- Additional `6`-array footprint (`q_prev, q_next, q_stamp, heap, pos, score`) touched on the
`alvl = 0` deactivation branch of `kissat_assign_at_level`. -/
abbrev AssignDeactExtraMem (h : FullHdr) (qp qn qs hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
    array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.heap hp ⋆
    array (t := i32) h.pos ps ⋆ array64 h.score sc

/-- Pure `FullHdr` update on the `alvl = 0` branch of `kissat_assign_at_level`. -/
@[expose] noncomputable def assignHdrLvl0Set (h : FullHdr)
    (unass' qsi' qss' qf' ql' hl' : BitVec 64) : FullHdr :=
  (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
    (h.unflushed + 1#64)).set_q_search_idx qsi').set_q_search_stamp qss').set_q_first
    qf').set_q_last ql').set_heap_len hl'

/-- Post-state memory footprint on the active `alvl = 0` branch of `kissat_assign_at_level`. -/
@[expose] def assignPostLvl0Mem (p : BitVec 64) (h : FullHdr) (vals ph : List (BitVec 8))
    (lvl rsns trl tpos : List (BitVec 32)) (lit : BitVec 32)
    (unass' qsi' qss' qf' ql' hl' : BitVec 64)
    (fl' qp' qn' qs hp' ps' : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let v := lit.toNat / 2
  let vals' := (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
  let ph' :=
    if h.probing = 0#64 then ph.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else ph
  let lvl' := lvl.set v 0#32
  let rsns' := rsns.set v 0xFFFFFFFF#32
  let tpos' := tpos.set v (BitVec.ofNat 32 h.trail_end.toNat)
  let trl' := trl.set h.trail_end.toNat lit
  let h' := assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl'
  AssignMem p h' vals' ph' fl' lvl' rsns' trl' tpos' ⋆
    AssignDeactExtraMem h' qp' qn' qs hp' ps' sc ⋆ R

/-! ## 2. Target/Best Phase Saving Footprint & Post (`kissat_update_target_and_best_phases`) -/

/-- Well-formedness preconditions for `kissat_update_target_and_best_phases`. -/
structure SavePhasesOk (h : FullHdr) (vals ptgt pbst : List (BitVec 8)) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 31
  vals_len : 2 * h.cur_vars.toNat ≤ vals.length
  ptgt_len : h.cur_vars.toNat ≤ ptgt.length
  pbst_len : h.cur_vars.toNat ≤ pbst.length

/-- Minimal `3`-array spatial footprint of `kissat_update_target_and_best_phases`. -/
abbrev SavePhasesMem (p : BitVec 64) (h : FullHdr)
    (vals ptgt pbst : List (BitVec 8)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆
    array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst

/-- Number of assigned variables `(cv > h.unassigned) ? (cv - h.unassigned) : 0`. -/
@[expose] def savePhasesAssigned (h : FullHdr) : BitVec 64 :=
  if h.unassigned.toNat < h.cur_vars.toNat then h.cur_vars - h.unassigned else 0#64

/-- Pure `FullHdr` update performed by `kissat_update_target_and_best_phases`. -/
@[expose] noncomputable def savePhasesHdrSet (h : FullHdr) : FullHdr :=
  if h.probing ≠ 0#64 ∨ h.stable = 0#64 then h
  else
    let ass := savePhasesAssigned h
    let h1 := if h.target_assigned.toNat < ass.toNat then h.set_target_assigned ass else h
    if h.best_assigned.toNat < ass.toNat then h1.set_best_assigned ass else h1

/-- Pointwise postcondition for one saved phase array (`phases_target` or `phases_best`). -/
@[expose] def SavePhasesArrPost (cv : Nat) (doUpd : Bool)
    (vals orig upd : List (BitVec 8)) : Prop :=
  upd.length = orig.length ∧
  if doUpd then
    ∀ k, k < orig.length →
      upd[k]? = if k < cv ∧ vals[2 * k]?.getD 0#8 ≠ 0#8 then vals[2 * k]? else orig[k]?
  else upd = orig

/-! ## 3. Pure Trail Unwind, `BacktrackTrailInv` & Backtrack Footprints -/

/-- Exact trail prefix + filtered tail preserved when backtracking to `target_lvl`. -/
@[expose] def btKeptList (target_lvl tend : Nat)
    (lvl trl ftrl : List (BitVec 32)) : List (BitVec 32) :=
  let q_start := min (ftrl[target_lvl + 1]?.getD 0#32).toNat tend
  List.take q_start trl ++
    List.filter (fun lit => decide ((lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl))
      (List.drop q_start (List.take tend trl))

/-- Pure, witness-free trail/value/level/frame invariant preserved across chronological
backtracking. -/
structure BacktrackTrailInv (h : FullHdr) (vals : List (BitVec 8))
    (lvl trl tpos ftrl : List (BitVec 32)) : Prop where
  trail_lits_lt : ∀ i < h.trail_end.toNat, (trl[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  trail_vars_nodup : ((trl.take h.trail_end.toNat).map (fun l => l.toNat / 2)).Nodup
  vals_domain : ∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8
  vals_neg_iff : ∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 0xFF#8 ↔ vals[l ^^^ 1]?.getD 0#8 = 1#8
  trail_vals_true : ∀ i < h.trail_end.toNat,
    vals[(trl[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
  vals_pos_on_trail : ∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 1#8 →
    0 < (lvl[l / 2]?.getD 0#32).toNat →
    ∃ i < h.trail_end.toNat, (trl[i]?.getD 0#32).toNat = l
  vals_lvl_le : ∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 1#8 →
    (lvl[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
  trail_pos_inv : ∀ i < h.trail_end.toNat,
    (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i
  frame_trail_lt : ∀ k ≤ h.cur_level.toNat,
    (if k = 0 then 0 else (ftrl[k]?.getD 0#32).toNat) ≤ h.trail_end.toNat
  frame_trail_mono : ∀ k1 k2, k1 ≤ k2 → k2 ≤ h.cur_level.toNat →
    (if k1 = 0 then 0 else (ftrl[k1]?.getD 0#32).toNat) ≤
    (if k2 = 0 then 0 else (ftrl[k2]?.getD 0#32).toNat)
  frame_trail_before_lt : ∀ k, 1 ≤ k → k ≤ h.cur_level.toNat →
    ∀ i < (ftrl[k]?.getD 0#32).toNat,
    (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < k

theorem BacktrackTrailInv.lvl_le {h : FullHdr} {vals : List (BitVec 8)}
    {lvl trl tpos ftrl : List (BitVec 32)}
    (hb : BacktrackTrailInv h vals lvl trl tpos ftrl)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat :=
  hb.vals_lvl_le _ (hb.trail_lits_lt i hi) (hb.trail_vals_true i hi)

/-- Well-formedness preconditions for `kissat_backtrack_without_updating_phases`. -/
structure BacktrackRawOk (h : FullHdr) (vals : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (target_lvl : BitVec 64) : Prop where
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  max_vars_lt : h.max_vars.toNat < 2 ^ 31
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  target_lvl_lt : target_lvl.toNat < h.cur_level.toNat →
    target_lvl.toNat < h.max_vars.toNat ∧ target_lvl.toNat + 1 < ftrl.length
  vals_len : 2 * h.cur_vars.toNat ≤ vals.length
  fl_len : h.cur_vars.toNat ≤ fl.length
  lvl_len : h.cur_vars.toNat ≤ lvl.length
  rsns_len : h.cur_vars.toNat ≤ rsns.length
  trl_len : h.cur_vars.toNat ≤ trl.length
  tpos_len : h.cur_vars.toNat ≤ tpos.length
  qs_len : h.cur_vars.toNat ≤ qs.length
  hp_len : h.cur_vars.toNat ≤ hp.length
  ps_len : h.cur_vars.toNat ≤ ps.length
  sc_len : h.cur_vars.toNat ≤ sc.length

/-- Minimal `11`-array spatial footprint of `kissat_backtrack_without_updating_phases`. -/
abbrev BacktrackRawMem (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
    array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
    array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.frame_trail ftrl ⋆
    array (t := i32) h.heap hp ⋆ array (t := i32) h.pos ps ⋆ array64 h.score sc

/-- `FullHdr` update performed by `kissat_backtrack_without_updating_phases`. -/
@[expose] noncomputable def backtrackRawHdrSet (h : FullHdr)
    (hl' unass' qsi' qss' te' prop' cl' : BitVec 64) : FullHdr :=
  ((((((h.set_heap_len hl').set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
    qss').set_trail_end te').set_propagated prop').set_cur_level cl'

/-- Post-state invariants guaranteed by `kissat_backtrack_without_updating_phases` whenever
`target_lvl.toNat < h.cur_level.toNat`. -/
@[expose] def BacktrackRawPost (h : FullHdr) (vals : List (BitVec 8))
    (lvl rsns trl tpos ftrl hp ps : List (BitVec 32)) (target_lvl : BitVec 64)
    (hl' unass' qsi' qss' te' prop' : BitVec 64) (vals' : List (BitVec 8))
    (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) : Prop :=
  let h' := backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl
  vals'.length = vals.length ∧ lvl'.length = lvl.length ∧ rsns'.length = rsns.length ∧
  trl'.length = trl.length ∧ tpos'.length = tpos.length ∧
  hp'.length = hp.length ∧ ps'.length = ps.length ∧
  te'.toNat ≤ h.trail_end.toNat ∧ prop'.toNat ≤ te'.toNat ∧
  (h.stable ≠ 0#64 → qsi' = h.q_search_idx ∧ qss' = h.q_search_stamp) ∧
  (h.stable = 0#64 → hl' = h.heap_len) ∧
  ((∀ i < h.trail_end.toNat, (trl[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
    ∀ i < te'.toNat, (trl'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
  (∀ v < h.cur_vars.toNat, (lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat →
    lvl'[v]?.getD 0#32 = lvl[v]?.getD 0#32) ∧
  (∀ v < h.cur_vars.toNat, (lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat →
    rsns'[v]?.getD 0xFFFFFFFF#32 = rsns[v]?.getD 0xFFFFFFFF#32) ∧
  (BacktrackTrailInv h vals lvl trl tpos ftrl →
    BacktrackTrailInv h' vals' lvl' trl' tpos' ftrl ∧
    te'.toNat = (btKeptList target_lvl.toNat h.trail_end.toNat lvl trl ftrl).length ∧
    (∀ i < te'.toNat, (trl'[i]?.getD 0#32).toNat =
      ((btKeptList target_lvl.toNat h.trail_end.toNat lvl trl ftrl)[i]?.getD 0#32).toNat) ∧
    (∀ l < 2 * h.cur_vars.toNat, vals'[l]?.getD 0#8 =
      if (lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then vals[l]?.getD 0#8 else 0#8) ∧
    (∀ i < h.trail_end.toNat,
      let v := (trl[i]?.getD 0#32).toNat / 2
      lvl'[v]?.getD 0#32 =
        if (lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat then lvl[v]?.getD 0#32 else 0#32) ∧
    (∀ i < h.trail_end.toNat,
      let v := (trl[i]?.getD 0#32).toNat / 2
      rsns'[v]?.getD 0xFFFFFFFF#32 =
        if (lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat then
          rsns[v]?.getD 0xFFFFFFFF#32 else 0xFFFFFFFF#32))

/-- Well-formedness preconditions for `kissat_backtrack` and `kissat_backtrack_after_conflict`. -/
structure BacktrackOk (h : FullHdr) (vals ptgt pbst : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (target_lvl : BitVec 64) : Prop where
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  max_vars_lt : h.max_vars.toNat < 2 ^ 31
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  target_lvl_lt : target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat
  vals_len : 2 * h.cur_vars.toNat ≤ vals.length
  ptgt_len : h.cur_vars.toNat ≤ ptgt.length
  pbst_len : h.cur_vars.toNat ≤ pbst.length
  fl_len : h.cur_vars.toNat ≤ fl.length
  lvl_len : h.cur_vars.toNat ≤ lvl.length
  rsns_len : h.cur_vars.toNat ≤ rsns.length
  trl_len : h.cur_vars.toNat ≤ trl.length
  tpos_len : h.cur_vars.toNat ≤ tpos.length
  qs_len : h.cur_vars.toNat ≤ qs.length
  ftrl_len : h.max_vars.toNat + 1 ≤ ftrl.length
  hp_len : h.cur_vars.toNat ≤ hp.length
  ps_len : h.cur_vars.toNat ≤ ps.length
  sc_len : h.cur_vars.toNat ≤ sc.length

/-- Minimal `13`-array spatial footprint of `kissat_backtrack` and
`kissat_backtrack_after_conflict`. -/
abbrev BacktrackMem (p : BitVec 64) (h : FullHdr) (vals ptgt pbst : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆
    array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
    array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.q_stamp qs ⋆
    array (t := i32) h.frame_trail ftrl ⋆ array (t := i32) h.heap hp ⋆
    array (t := i32) h.pos ps ⋆ array64 h.score sc

/-- `FullHdr` update performed by `kissat_backtrack` and `kissat_backtrack_after_conflict`. -/
@[expose] noncomputable def backtrackHdrSet (h : FullHdr)
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64) : FullHdr :=
  ((backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' cl').set_target_assigned
    ta').set_best_assigned ba'

/-- Post-state invariants guaranteed by `kissat_backtrack` and `kissat_backtrack_after_conflict`
whenever `target_lvl.toNat < h.cur_level.toNat`. -/
@[expose] def BacktrackPost (h : FullHdr) (vals ptgt pbst : List (BitVec 8))
    (lvl rsns trl tpos ftrl hp ps : List (BitVec 32)) (target_lvl : BitVec 64)
    (hl' unass' qsi' qss' te' prop' : BitVec 64) (vals' ptgt' pbst' : List (BitVec 8))
    (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) : Prop :=
  ptgt'.length = ptgt.length ∧ pbst'.length = pbst.length ∧
  BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps target_lvl
    hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps'

end LeanQbe.T.Examples.Kissat.Spec.Backtrack
