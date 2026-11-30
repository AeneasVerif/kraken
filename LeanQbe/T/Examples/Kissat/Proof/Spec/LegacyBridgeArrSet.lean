/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.MemLemmas

/-!
# Kissat Legacy `FullArrs` / `hole` ↔ `Spec.ArrSet` Bridge (`Proof.Spec.LegacyBridgeArrSet`)

Bridges legacy `FullArrs c s`, `FullMem c s`, and `hole c s as` to `Spec.ArrSet`:
1. Exact bijection `ArrayField.toTag` / `ArrayFieldTag.toField` preserving `all`, `elemTy`,
   and `ptr`.
2. `toArrVals (s : FullState) : ArrVals` and `arrAtom_toTag_toArrVals`.
3. `fullArrs_eq_arrSet`, `fullMem_eq_arrSet`, `hole_eq_arrSet`, and `fullMem_carve_arrSet`
   so any `ArrSet`-based Wave 3b/4/5 specification adapts to `FullMem` in a 3-line shim.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-! ## 1. `ArrayField` ↔ `ArrayFieldTag` Bijection -/

/-- Map legacy `ArrayField` to new-tree `ArrayFieldTag`. -/
@[expose] public def _root_.LeanQbe.T.Examples.Kissat.Proof.Spec.ArrayField.toTag :
    ArrayField → ArrayFieldTag
  | .vals => .values
  | .lit_mark => .lit_mark
  | .mrk => .mark
  | .flags => .flags
  | .lvl => .level
  | .rsns => .reason
  | .trl => .trail
  | .trail_pos => .trail_pos
  | .tmp => .tmp_lits
  | .min_clr => .min_clr
  | .frame_trail => .frame_trail
  | .frame_dec => .frame_dec
  | .wvec => .watch_vec
  | .repr => .repr
  | .min_stk => .min_stk
  | .arena => .arena
  | .wstk => .watch_stk
  | .walk_vals => .walk_vals
  | .phases => .phases
  | .phases_target => .phases_target
  | .phases_best => .phases_best
  | .walk_best => .walk_best
  | .heap => .heap
  | .pos => .pos
  | .shrink_stk => .shrink_stk
  | .q_prev => .q_prev
  | .q_next => .q_next
  | .q_stamp => .q_stamp
  | .wsort => .wsort
  | .work_stk1 => .work_stk1
  | .work_stk2 => .work_stk2
  | .tarjan_mark => .tarjan_mark
  | .tarjan_reach => .tarjan_reach
  | .score => .score
  | .sim_sig => .sim_sig
  | .glue_used => .glue_used
  | .last_learned => .last_learned
  | .delayed => .delayed
  | .red_refs => .red_refs
  | .extend_stk => .extend_stk
  | .scratch_buf => .scratch_buf

/-- Map new-tree `ArrayFieldTag` back to legacy `ArrayField`. -/
@[expose] public def _root_.LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag.toField :
    ArrayFieldTag → ArrayField
  | .values => .vals
  | .lit_mark => .lit_mark
  | .mark => .mrk
  | .flags => .flags
  | .level => .lvl
  | .reason => .rsns
  | .trail => .trl
  | .trail_pos => .trail_pos
  | .tmp_lits => .tmp
  | .min_clr => .min_clr
  | .frame_trail => .frame_trail
  | .frame_dec => .frame_dec
  | .watch_vec => .wvec
  | .repr => .repr
  | .min_stk => .min_stk
  | .arena => .arena
  | .watch_stk => .wstk
  | .walk_vals => .walk_vals
  | .phases => .phases
  | .phases_target => .phases_target
  | .phases_best => .phases_best
  | .walk_best => .walk_best
  | .heap => .heap
  | .pos => .pos
  | .shrink_stk => .shrink_stk
  | .q_prev => .q_prev
  | .q_next => .q_next
  | .q_stamp => .q_stamp
  | .wsort => .wsort
  | .work_stk1 => .work_stk1
  | .work_stk2 => .work_stk2
  | .tarjan_mark => .tarjan_mark
  | .tarjan_reach => .tarjan_reach
  | .score => .score
  | .sim_sig => .sim_sig
  | .glue_used => .glue_used
  | .last_learned => .last_learned
  | .delayed => .delayed
  | .red_refs => .red_refs
  | .extend_stk => .extend_stk
  | .scratch_buf => .scratch_buf

public theorem toField_toTag (a : ArrayField) : a.toTag.toField = a := by
  cases a <;> rfl

public theorem toTag_toField (t : ArrayFieldTag) : t.toField.toTag = t := by
  cases t <;> rfl

public theorem toTag_inj {a b : ArrayField} : a.toTag = b.toTag ↔ a = b :=
  ⟨fun h => by rw [← toField_toTag a, h, toField_toTag], fun h => h ▸ rfl⟩

public theorem toField_inj {t₁ t₂ : ArrayFieldTag} : t₁.toField = t₂.toField ↔ t₁ = t₂ :=
  ⟨fun h => by rw [← toTag_toField t₁, h, toTag_toField], fun h => h ▸ rfl⟩

public theorem all_map_toTag : ArrayField.all.map ArrayField.toTag = ArrayFieldTag.all :=
  rfl

public theorem all_map_toField : ArrayFieldTag.all.map ArrayFieldTag.toField = ArrayField.all :=
  rfl

public theorem elemTy_toTag (a : ArrayField) : a.toTag.elemTy = a.elemTy := by
  cases a <;> rfl

public theorem ptr_toFullHdr (c : FullCfg) (s : FullState) (a : ArrayField) :
    ArrayFieldTag.ptr (toFullHdr c s) a.toTag = a.ptr c := by
  cases a <;> rfl

/-! ## 2. `toArrVals` & `FullArrs` / `hole` ↔ `ArrSet` -/

/-- Project all `41` array lists from legacy `FullState` into `ArrVals`. -/
@[expose] public def toArrVals (s : FullState) : ArrVals where
  values := s.core.vals
  lit_mark := s.core.lit_mark
  mark := s.core.mrk
  flags := s.core.flags
  level := s.core.lvl
  reason := s.core.rsns
  trail := s.core.trl
  trail_pos := s.core.trail_pos
  tmp_lits := s.core.tmp
  min_clr := s.core.min_clr
  frame_trail := s.core.frame_trail
  frame_dec := s.core.frame_dec
  watch_vec := s.core.wvec
  repr := s.core.repr
  min_stk := s.core.min_stk
  arena := s.core.arena
  watch_stk := s.core.wstk
  walk_vals := s.scratch.walk_vals
  phases := s.scratch.phases
  phases_target := s.scratch.phases_target
  phases_best := s.scratch.phases_best
  walk_best := s.scratch.walk_best
  heap := s.scratch.heap
  pos := s.scratch.pos
  shrink_stk := s.scratch.shrink_stk
  q_prev := s.scratch.q_prev
  q_next := s.scratch.q_next
  q_stamp := s.scratch.q_stamp
  wsort := s.scratch.wsort
  work_stk1 := s.scratch.work_stk1
  work_stk2 := s.scratch.work_stk2
  tarjan_mark := s.scratch.tarjan_mark
  tarjan_reach := s.scratch.tarjan_reach
  score := s.scratch.score
  sim_sig := s.scratch.sim_sig
  glue_used := s.scratch.glue_used
  last_learned := s.scratch.last_learned
  delayed := s.scratch.delayed
  red_refs := s.scratch.red_refs
  extend_stk := s.scratch.extend_stk
  scratch_buf := s.scratch.scratch_buf

@[simp] public theorem toArrVals_withHdr (s : FullState) (h : FullHdr) :
    toArrVals (s.withHdr h) = toArrVals s := rfl

public theorem arrSet_sepL_eq_sepL (xs : List (Mem 64 → Prop)) :
    ArrSet.sepL xs = sepL xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ArrSet.sepL, sepL, ih]

public theorem arrAtom_toTag_toArrVals (c : FullCfg) (s : FullState) (a : ArrayField) :
    arrAtom (toFullHdr c s) a.toTag (toArrVals s) = arrAt c s a := by
  cases a <;> first | rfl | exact array64_eq_array _ _

public theorem arrSet_map_toTag_eq_sepL (c : FullCfg) (s : FullState) (as : List ArrayField) :
    ArrSet (toFullHdr c s) (as.map ArrayField.toTag) (toArrVals s) =
      sepL (as.map (arrAt c s)) := by
  unfold ArrSet
  rw [arrSet_sepL_eq_sepL, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact arrAtom_toTag_toArrVals c s a

public theorem toArrVals_set_tag_ne {t : ArrayFieldTag} {a : ArrayField}
    (hne : t ≠ a.toTag) (s : FullState) (xs : List (Val a.elemTy)) :
    (toArrVals (a.set s xs)) t = (toArrVals s) t := by
  cases a <;> cases t <;> first | exact absurd rfl hne | rfl

/-- Exact equality between legacy `FullArrs c s` and `ArrSet` over `ArrayFieldTag.all`. -/
public theorem fullArrs_eq_arrSet (c : FullCfg) (s : FullState) :
    FullArrs c s = (ArrSet (toFullHdr c s) ArrayFieldTag.all (toArrVals s) ⋆ c.pad) := by
  rw [fullArrs_eq_sepL_all, ← all_map_toTag, arrSet_map_toTag_eq_sepL]

/-- Exact equality between legacy `FullMem c s` and `Eq ((toFullHdr c s).At c.hdr)` plus
`ArrSet` over `ArrayFieldTag.all`. -/
public theorem fullMem_eq_arrSet (c : FullCfg) (s : FullState) :
    FullMem c s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆
        ArrSet (toFullHdr c s) ArrayFieldTag.all (toArrVals s) ⋆ c.pad) := by
  rw [fullMem_eq_hdr, fullArrs_eq_arrSet, ← sep_assoc]

/-- Exact equality between legacy `hole c s as` and the filtered `ArrSet` remainder. -/
public theorem hole_eq_arrSet (c : FullCfg) (s : FullState) (as : List ArrayField) :
    hole c s as =
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as.map ArrayField.toTag))
        (toArrVals s) ⋆ c.pad) := by
  unfold hole
  rw [← all_map_toTag, List.filter_map, arrSet_map_toTag_eq_sepL]
  congr 2
  congr 1
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply, List.mem_map, toTag_inj]
  apply Bool.eq_iff_iff.mpr
  simp

/-- Carve any `Nodup` subset `sub` of `ArrayFieldTag` out of `FullArrs c s`. -/
public theorem fullArrs_carve_arrSet (c : FullCfg) (s : FullState)
    (sub : List ArrayFieldTag) (hnd : sub.Nodup) :
    FullArrs c s =
      (ArrSet (toFullHdr c s) sub (toArrVals s) ⋆
        ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad) := by
  rw [fullArrs_eq_arrSet,
    ArrSet.carve sub (fun a _ => ArrayFieldTag.mem_all a) ArrayFieldTag.all_nodup hnd,
    sep_assoc]

/-- Carve header + any `Nodup` subset `sub` of `ArrayFieldTag` out of `FullMem c s`. -/
public theorem fullMem_carve_arrSet (c : FullCfg) (s : FullState)
    (sub : List ArrayFieldTag) (hnd : sub.Nodup) :
    FullMem c s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) sub (toArrVals s) ⋆
        ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad) := by
  rw [fullMem_eq_hdr, fullArrs_carve_arrSet c s sub hnd]
  simp only [sep_assoc]

end LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
