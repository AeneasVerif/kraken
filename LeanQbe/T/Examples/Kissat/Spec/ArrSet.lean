/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Logic.MemLemmas

/-!
# Canonical List-Indexed Kissat Array Bundle (`Spec.ArrSet`)

Shared Wave 3b/4/5 small-footprint array bundle over `FullHdr` (`0` `Proof.*` imports,
`0` `Src.*` imports, `0` `FullMem`):
1. `ArrayFieldTag`: inductive over the `41` Kissat array fields (`17` core + `24` scratch),
   with `elemTy`, `ptr`, `coreArrays`, `scratchArrays`, and `all` (`41`, `Nodup`).
2. `ArrVals`: typed `41`-field record mapping each `ArrayFieldTag` to its exact element list
   (`List (BitVec 8)` / `List (BitVec 32)` / `List (BitVec 64)`), with `get`/`CoeFun`, `set`,
   and `ofFn`.
3. `arrAtom` and `ArrSet`: `ArrSet.sepL (as.map (arrAtom h · vs))` with `nil`, `cons`, `append`,
   `perm`, `carve`, `merge`, `extract`, `insert`, `congr_hdr`, `congr_vals`, and `set_of_not_mem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec

open Std.ExtHashMap
open LeanQbe.T

/-! ## 1. `ArrayFieldTag` (`41` Kissat Array Fields) -/

/-- Canonical tag for each of the `41` arrays addressed by `FullHdr` (`17` core + `24` scratch). -/
public inductive ArrayFieldTag where
  | values
  | lit_mark
  | mark
  | flags
  | level
  | reason
  | trail
  | trail_pos
  | tmp_lits
  | min_clr
  | frame_trail
  | frame_dec
  | watch_vec
  | repr
  | min_stk
  | arena
  | watch_stk
  | walk_vals
  | phases
  | phases_target
  | phases_best
  | walk_best
  | heap
  | pos
  | shrink_stk
  | q_prev
  | q_next
  | q_stamp
  | wsort
  | work_stk1
  | work_stk2
  | tarjan_mark
  | tarjan_reach
  | score
  | sim_sig
  | glue_used
  | last_learned
  | delayed
  | red_refs
  | extend_stk
  | scratch_buf
  deriving DecidableEq, Repr

namespace ArrayFieldTag

/-- Canonical `17` core array tags. -/
@[expose] public def coreArrays : List ArrayFieldTag :=
  [.values, .lit_mark, .mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits,
   .min_clr, .frame_trail, .frame_dec, .watch_vec, .repr, .min_stk, .arena, .watch_stk]

/-- Canonical `24` scratch array tags. -/
@[expose] public def scratchArrays : List ArrayFieldTag :=
  [.walk_vals, .phases, .phases_target, .phases_best, .walk_best, .heap, .pos, .shrink_stk,
   .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .work_stk2, .tarjan_mark, .tarjan_reach,
   .score, .sim_sig, .glue_used, .last_learned, .delayed, .red_refs, .extend_stk, .scratch_buf]

/-- Canonical `41`-element list of all `ArrayFieldTag`s (`coreArrays ++ scratchArrays`). -/
@[expose] public def all : List ArrayFieldTag :=
  coreArrays ++ scratchArrays

public theorem coreArrays_length : coreArrays.length = 17 := by decide
public theorem coreArrays_nodup : coreArrays.Nodup := by decide
public theorem scratchArrays_length : scratchArrays.length = 24 := by decide
public theorem scratchArrays_nodup : scratchArrays.Nodup := by decide
public theorem all_length : all.length = 41 := by decide
public theorem all_nodup : all.Nodup := by decide

public theorem mem_all (a : ArrayFieldTag) : a ∈ all := by
  cases a <;> decide

public theorem coreArrays_subset_all : coreArrays ⊆ all := by decide
public theorem scratchArrays_subset_all : scratchArrays ⊆ all := by decide

/-- C0 element type of each Kissat array (`i8`, `i32`, or `i64`). -/
@[expose] public def elemTy : ArrayFieldTag → Ty
  | .values | .lit_mark | .mark
  | .walk_vals | .phases | .phases_target | .phases_best | .walk_best => i8
  | .score | .sim_sig => i64
  | _ => i32

/-- Base pointer stored in `FullHdr` for each Kissat array. -/
@[expose] public def ptr (h : FullHdr) : ArrayFieldTag → BitVec 64
  | .values => h.values
  | .lit_mark => h.lit_mark
  | .mark => h.mark
  | .flags => h.flags
  | .level => h.level
  | .reason => h.reason
  | .trail => h.trail
  | .trail_pos => h.trail_pos
  | .tmp_lits => h.tmp_lits
  | .min_clr => h.min_clr
  | .frame_trail => h.frame_trail
  | .frame_dec => h.frame_dec
  | .watch_vec => h.watch_vec
  | .repr => h.repr
  | .min_stk => h.min_stk
  | .arena => h.arena
  | .watch_stk => h.watch_stk
  | .walk_vals => h.walk_vals
  | .phases => h.phases
  | .phases_target => h.phases_target
  | .phases_best => h.phases_best
  | .walk_best => h.walk_best
  | .heap => h.heap
  | .pos => h.pos
  | .shrink_stk => h.shrink_stk
  | .q_prev => h.q_prev
  | .q_next => h.q_next
  | .q_stamp => h.q_stamp
  | .wsort => h.wsort
  | .work_stk1 => h.work_stk1
  | .work_stk2 => h.work_stk2
  | .tarjan_mark => h.tarjan_mark
  | .tarjan_reach => h.tarjan_reach
  | .score => h.score
  | .sim_sig => h.sim_sig
  | .glue_used => h.glue_used
  | .last_learned => h.last_learned
  | .delayed => h.delayed
  | .red_refs => h.red_refs
  | .extend_stk => h.extend_stk
  | .scratch_buf => h.scratch_buf

public theorem ptr_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h') (a : ArrayFieldTag) :
    ptr h' a = ptr h a := by
  cases a
  · exact congrArg FullHdrCfg.values hc
  · exact congrArg FullHdrCfg.lit_mark hc
  · exact congrArg FullHdrCfg.mark hc
  · exact congrArg FullHdrCfg.flags hc
  · exact congrArg FullHdrCfg.level hc
  · exact congrArg FullHdrCfg.reason hc
  · exact congrArg FullHdrCfg.trail hc
  · exact congrArg FullHdrCfg.trail_pos hc
  · exact congrArg FullHdrCfg.tmp_lits hc
  · exact congrArg FullHdrCfg.min_clr hc
  · exact congrArg FullHdrCfg.frame_trail hc
  · exact congrArg FullHdrCfg.frame_dec hc
  · exact congrArg FullHdrCfg.watch_vec hc
  · exact congrArg FullHdrCfg.repr hc
  · exact congrArg FullHdrCfg.min_stk hc
  · exact congrArg FullHdrCfg.arena hc
  · exact congrArg FullHdrCfg.watch_stk hc
  · exact congrArg FullHdrCfg.walk_vals hc
  · exact congrArg FullHdrCfg.phases hc
  · exact congrArg FullHdrCfg.phases_target hc
  · exact congrArg FullHdrCfg.phases_best hc
  · exact congrArg FullHdrCfg.walk_best hc
  · exact congrArg FullHdrCfg.heap hc
  · exact congrArg FullHdrCfg.pos hc
  · exact congrArg FullHdrCfg.shrink_stk hc
  · exact congrArg FullHdrCfg.q_prev hc
  · exact congrArg FullHdrCfg.q_next hc
  · exact congrArg FullHdrCfg.q_stamp hc
  · exact congrArg FullHdrCfg.wsort hc
  · exact congrArg FullHdrCfg.work_stk1 hc
  · exact congrArg FullHdrCfg.work_stk2 hc
  · exact congrArg FullHdrCfg.tarjan_mark hc
  · exact congrArg FullHdrCfg.tarjan_reach hc
  · exact congrArg FullHdrCfg.score hc
  · exact congrArg FullHdrCfg.sim_sig hc
  · exact congrArg FullHdrCfg.glue_used hc
  · exact congrArg FullHdrCfg.last_learned hc
  · exact congrArg FullHdrCfg.delayed hc
  · exact congrArg FullHdrCfg.red_refs hc
  · exact congrArg FullHdrCfg.extend_stk hc
  · exact congrArg FullHdrCfg.scratch_buf hc

end ArrayFieldTag

/-! ## 2. Typed Array Value Bundle (`ArrVals`) -/

/-- Typed map assigning each of the `41` `ArrayFieldTag`s to its exact element list
(`List (BitVec 8)` / `List (BitVec 32)` / `List (BitVec 64)`). -/
public structure ArrVals where
  values : List (BitVec 8)
  lit_mark : List (BitVec 8)
  mark : List (BitVec 8)
  flags : List (BitVec 32)
  level : List (BitVec 32)
  reason : List (BitVec 32)
  trail : List (BitVec 32)
  trail_pos : List (BitVec 32)
  tmp_lits : List (BitVec 32)
  min_clr : List (BitVec 32)
  frame_trail : List (BitVec 32)
  frame_dec : List (BitVec 32)
  watch_vec : List (BitVec 32)
  repr : List (BitVec 32)
  min_stk : List (BitVec 32)
  arena : List (BitVec 32)
  watch_stk : List (BitVec 32)
  walk_vals : List (BitVec 8)
  phases : List (BitVec 8)
  phases_target : List (BitVec 8)
  phases_best : List (BitVec 8)
  walk_best : List (BitVec 8)
  heap : List (BitVec 32)
  pos : List (BitVec 32)
  shrink_stk : List (BitVec 32)
  q_prev : List (BitVec 32)
  q_next : List (BitVec 32)
  q_stamp : List (BitVec 32)
  wsort : List (BitVec 32)
  work_stk1 : List (BitVec 32)
  work_stk2 : List (BitVec 32)
  tarjan_mark : List (BitVec 32)
  tarjan_reach : List (BitVec 32)
  score : List (BitVec 64)
  sim_sig : List (BitVec 64)
  glue_used : List (BitVec 32)
  last_learned : List (BitVec 32)
  delayed : List (BitVec 32)
  red_refs : List (BitVec 32)
  extend_stk : List (BitVec 32)
  scratch_buf : List (BitVec 32)

namespace ArrVals

/-- Empty default `ArrVals` (`[]` for all `41` fields). -/
@[expose] public def empty : ArrVals where
  values := []
  lit_mark := []
  mark := []
  flags := []
  level := []
  reason := []
  trail := []
  trail_pos := []
  tmp_lits := []
  min_clr := []
  frame_trail := []
  frame_dec := []
  watch_vec := []
  repr := []
  min_stk := []
  arena := []
  watch_stk := []
  walk_vals := []
  phases := []
  phases_target := []
  phases_best := []
  walk_best := []
  heap := []
  pos := []
  shrink_stk := []
  q_prev := []
  q_next := []
  q_stamp := []
  wsort := []
  work_stk1 := []
  work_stk2 := []
  tarjan_mark := []
  tarjan_reach := []
  score := []
  sim_sig := []
  glue_used := []
  last_learned := []
  delayed := []
  red_refs := []
  extend_stk := []
  scratch_buf := []

/-- Look up the typed list for tag `a`. -/
@[expose] public def get (vs : ArrVals) (a : ArrayFieldTag) : List (Val a.elemTy) :=
  match a with
  | .values => vs.values
  | .lit_mark => vs.lit_mark
  | .mark => vs.mark
  | .flags => vs.flags
  | .level => vs.level
  | .reason => vs.reason
  | .trail => vs.trail
  | .trail_pos => vs.trail_pos
  | .tmp_lits => vs.tmp_lits
  | .min_clr => vs.min_clr
  | .frame_trail => vs.frame_trail
  | .frame_dec => vs.frame_dec
  | .watch_vec => vs.watch_vec
  | .repr => vs.repr
  | .min_stk => vs.min_stk
  | .arena => vs.arena
  | .watch_stk => vs.watch_stk
  | .walk_vals => vs.walk_vals
  | .phases => vs.phases
  | .phases_target => vs.phases_target
  | .phases_best => vs.phases_best
  | .walk_best => vs.walk_best
  | .heap => vs.heap
  | .pos => vs.pos
  | .shrink_stk => vs.shrink_stk
  | .q_prev => vs.q_prev
  | .q_next => vs.q_next
  | .q_stamp => vs.q_stamp
  | .wsort => vs.wsort
  | .work_stk1 => vs.work_stk1
  | .work_stk2 => vs.work_stk2
  | .tarjan_mark => vs.tarjan_mark
  | .tarjan_reach => vs.tarjan_reach
  | .score => vs.score
  | .sim_sig => vs.sim_sig
  | .glue_used => vs.glue_used
  | .last_learned => vs.last_learned
  | .delayed => vs.delayed
  | .red_refs => vs.red_refs
  | .extend_stk => vs.extend_stk
  | .scratch_buf => vs.scratch_buf

public instance : CoeFun ArrVals (fun _ => (a : ArrayFieldTag) → List (Val a.elemTy)) where
  coe := ArrVals.get

/-- Update field `a` in `vs` with `xs : List (Val a.elemTy)`. -/
@[expose] public def set (vs : ArrVals) (a : ArrayFieldTag) (xs : List (Val a.elemTy)) :
    ArrVals :=
  match a with
  | .values => { vs with values := xs }
  | .lit_mark => { vs with lit_mark := xs }
  | .mark => { vs with mark := xs }
  | .flags => { vs with flags := xs }
  | .level => { vs with level := xs }
  | .reason => { vs with reason := xs }
  | .trail => { vs with trail := xs }
  | .trail_pos => { vs with trail_pos := xs }
  | .tmp_lits => { vs with tmp_lits := xs }
  | .min_clr => { vs with min_clr := xs }
  | .frame_trail => { vs with frame_trail := xs }
  | .frame_dec => { vs with frame_dec := xs }
  | .watch_vec => { vs with watch_vec := xs }
  | .repr => { vs with repr := xs }
  | .min_stk => { vs with min_stk := xs }
  | .arena => { vs with arena := xs }
  | .watch_stk => { vs with watch_stk := xs }
  | .walk_vals => { vs with walk_vals := xs }
  | .phases => { vs with phases := xs }
  | .phases_target => { vs with phases_target := xs }
  | .phases_best => { vs with phases_best := xs }
  | .walk_best => { vs with walk_best := xs }
  | .heap => { vs with heap := xs }
  | .pos => { vs with pos := xs }
  | .shrink_stk => { vs with shrink_stk := xs }
  | .q_prev => { vs with q_prev := xs }
  | .q_next => { vs with q_next := xs }
  | .q_stamp => { vs with q_stamp := xs }
  | .wsort => { vs with wsort := xs }
  | .work_stk1 => { vs with work_stk1 := xs }
  | .work_stk2 => { vs with work_stk2 := xs }
  | .tarjan_mark => { vs with tarjan_mark := xs }
  | .tarjan_reach => { vs with tarjan_reach := xs }
  | .score => { vs with score := xs }
  | .sim_sig => { vs with sim_sig := xs }
  | .glue_used => { vs with glue_used := xs }
  | .last_learned => { vs with last_learned := xs }
  | .delayed => { vs with delayed := xs }
  | .red_refs => { vs with red_refs := xs }
  | .extend_stk => { vs with extend_stk := xs }
  | .scratch_buf => { vs with scratch_buf := xs }

/-- Build an `ArrVals` from a dependent function `(a : ArrayFieldTag) → List (Val a.elemTy)`. -/
@[expose] public def ofFn (f : (a : ArrayFieldTag) → List (Val a.elemTy)) : ArrVals where
  values := f .values
  lit_mark := f .lit_mark
  mark := f .mark
  flags := f .flags
  level := f .level
  reason := f .reason
  trail := f .trail
  trail_pos := f .trail_pos
  tmp_lits := f .tmp_lits
  min_clr := f .min_clr
  frame_trail := f .frame_trail
  frame_dec := f .frame_dec
  watch_vec := f .watch_vec
  repr := f .repr
  min_stk := f .min_stk
  arena := f .arena
  watch_stk := f .watch_stk
  walk_vals := f .walk_vals
  phases := f .phases
  phases_target := f .phases_target
  phases_best := f .phases_best
  walk_best := f .walk_best
  heap := f .heap
  pos := f .pos
  shrink_stk := f .shrink_stk
  q_prev := f .q_prev
  q_next := f .q_next
  q_stamp := f .q_stamp
  wsort := f .wsort
  work_stk1 := f .work_stk1
  work_stk2 := f .work_stk2
  tarjan_mark := f .tarjan_mark
  tarjan_reach := f .tarjan_reach
  score := f .score
  sim_sig := f .sim_sig
  glue_used := f .glue_used
  last_learned := f .last_learned
  delayed := f .delayed
  red_refs := f .red_refs
  extend_stk := f .extend_stk
  scratch_buf := f .scratch_buf

/-- Normalize `CoeFun` application `vs a` to canonical `vs.get a` in both `simp` and `dsimp`
(definitional `rfl`, so `dsimp` fires it automatically!). -/
@[simp, grind =] public theorem coe_eq_get (vs : ArrVals) (a : ArrayFieldTag) :
    vs a = vs.get a := rfl

@[simp, grind =] public theorem get_set_self_get (vs : ArrVals) (a : ArrayFieldTag)
    (xs : List (Val a.elemTy)) : (vs.set a xs).get a = xs := by cases a <;> rfl

@[simp, grind =] public theorem get_set_ne_get (vs : ArrVals) {a b : ArrayFieldTag} (hne : b ≠ a)
    (xs : List (Val a.elemTy)) : (vs.set a xs).get b = vs.get b := by
  cases a <;> cases b <;> first | exact absurd rfl hne | rfl

@[simp, grind =] public theorem get_ofFn_get (f : (a : ArrayFieldTag) → List (Val a.elemTy))
    (a : ArrayFieldTag) : (ofFn f).get a = f a := by cases a <;> rfl

-- Backwards-compatible non-`@[simp]` aliases (zero `simpNF` warnings, zero caller breakage):
public theorem get_set_self (vs : ArrVals) (a : ArrayFieldTag)
    (xs : List (Val a.elemTy)) : (vs.set a xs) a = xs := get_set_self_get vs a xs
public theorem get_set_ne (vs : ArrVals) {a b : ArrayFieldTag} (hne : b ≠ a)
    (xs : List (Val a.elemTy)) : (vs.set a xs) b = vs b := get_set_ne_get vs hne xs
public theorem get_ofFn (f : (a : ArrayFieldTag) → List (Val a.elemTy))
    (a : ArrayFieldTag) : (ofFn f) a = f a := get_ofFn_get f a

@[ext] public theorem ext {vs₁ vs₂ : ArrVals} (h : ∀ a, vs₁ a = vs₂ a) : vs₁ = vs₂ := by
  cases vs₁; cases vs₂
  congr 1
  · exact h .values
  · exact h .lit_mark
  · exact h .mark
  · exact h .flags
  · exact h .level
  · exact h .reason
  · exact h .trail
  · exact h .trail_pos
  · exact h .tmp_lits
  · exact h .min_clr
  · exact h .frame_trail
  · exact h .frame_dec
  · exact h .watch_vec
  · exact h .repr
  · exact h .min_stk
  · exact h .arena
  · exact h .watch_stk
  · exact h .walk_vals
  · exact h .phases
  · exact h .phases_target
  · exact h .phases_best
  · exact h .walk_best
  · exact h .heap
  · exact h .pos
  · exact h .shrink_stk
  · exact h .q_prev
  · exact h .q_next
  · exact h .q_stamp
  · exact h .wsort
  · exact h .work_stk1
  · exact h .work_stk2
  · exact h .tarjan_mark
  · exact h .tarjan_reach
  · exact h .score
  · exact h .sim_sig
  · exact h .glue_used
  · exact h .last_learned
  · exact h .delayed
  · exact h .red_refs
  · exact h .extend_stk
  · exact h .scratch_buf

end ArrVals

/-! ## 3. Spatial Atoms & `ArrSet` Combinators -/

/-- Spatial predicate for a single Kissat array `a`, using `array (t := i8/i32)` or `array64`. -/
@[expose] public def arrAtom (h : FullHdr) (a : ArrayFieldTag) (vs : ArrVals) : Mem 64 → Prop :=
  match a with
  | .values => array (t := i8) h.values vs.values
  | .lit_mark => array (t := i8) h.lit_mark vs.lit_mark
  | .mark => array (t := i8) h.mark vs.mark
  | .flags => array (t := i32) h.flags vs.flags
  | .level => array (t := i32) h.level vs.level
  | .reason => array (t := i32) h.reason vs.reason
  | .trail => array (t := i32) h.trail vs.trail
  | .trail_pos => array (t := i32) h.trail_pos vs.trail_pos
  | .tmp_lits => array (t := i32) h.tmp_lits vs.tmp_lits
  | .min_clr => array (t := i32) h.min_clr vs.min_clr
  | .frame_trail => array (t := i32) h.frame_trail vs.frame_trail
  | .frame_dec => array (t := i32) h.frame_dec vs.frame_dec
  | .watch_vec => array (t := i32) h.watch_vec vs.watch_vec
  | .repr => array (t := i32) h.repr vs.repr
  | .min_stk => array (t := i32) h.min_stk vs.min_stk
  | .arena => array (t := i32) h.arena vs.arena
  | .watch_stk => array (t := i32) h.watch_stk vs.watch_stk
  | .walk_vals => array (t := i8) h.walk_vals vs.walk_vals
  | .phases => array (t := i8) h.phases vs.phases
  | .phases_target => array (t := i8) h.phases_target vs.phases_target
  | .phases_best => array (t := i8) h.phases_best vs.phases_best
  | .walk_best => array (t := i8) h.walk_best vs.walk_best
  | .heap => array (t := i32) h.heap vs.heap
  | .pos => array (t := i32) h.pos vs.pos
  | .shrink_stk => array (t := i32) h.shrink_stk vs.shrink_stk
  | .q_prev => array (t := i32) h.q_prev vs.q_prev
  | .q_next => array (t := i32) h.q_next vs.q_next
  | .q_stamp => array (t := i32) h.q_stamp vs.q_stamp
  | .wsort => array (t := i32) h.wsort vs.wsort
  | .work_stk1 => array (t := i32) h.work_stk1 vs.work_stk1
  | .work_stk2 => array (t := i32) h.work_stk2 vs.work_stk2
  | .tarjan_mark => array (t := i32) h.tarjan_mark vs.tarjan_mark
  | .tarjan_reach => array (t := i32) h.tarjan_reach vs.tarjan_reach
  | .score => array64 h.score vs.score
  | .sim_sig => array64 h.sim_sig vs.sim_sig
  | .glue_used => array (t := i32) h.glue_used vs.glue_used
  | .last_learned => array (t := i32) h.last_learned vs.last_learned
  | .delayed => array (t := i32) h.delayed vs.delayed
  | .red_refs => array (t := i32) h.red_refs vs.red_refs
  | .extend_stk => array (t := i32) h.extend_stk vs.extend_stk
  | .scratch_buf => array (t := i32) h.scratch_buf vs.scratch_buf

public theorem arrAtom_eq_array (h : FullHdr) (a : ArrayFieldTag) (vs : ArrVals) :
    arrAtom h a vs = array (t := a.elemTy) (ArrayFieldTag.ptr h a) (vs a) := by
  cases a <;> first | rfl | exact array64_eq_array _ _

public theorem arrAtom_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h')
    (a : ArrayFieldTag) (vs : ArrVals) :
    arrAtom h' a vs = arrAtom h a vs := by
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr_congr_hdr hc a]

public theorem arrAtom_congr_vals {h : FullHdr} {a : ArrayFieldTag} {vs vs' : ArrVals}
    (heq : vs' a = vs a) :
    arrAtom h a vs' = arrAtom h a vs := by
  simp only [arrAtom_eq_array, heq]

/-- Right-fold separating conjunction of a list of heap predicates (namespaced under `ArrSet`). -/
@[expose] public def ArrSet.sepL : List (Mem 64 → Prop) → Mem 64 → Prop
  | [] => emp
  | p :: ps => p ⋆ ArrSet.sepL ps

/-- Separating conjunction of all `ArrayFieldTag` atoms in `as` under header `h` and values `vs`. -/
@[expose] public def ArrSet (h : FullHdr) (as : List ArrayFieldTag) (vs : ArrVals) :
    Mem 64 → Prop :=
  ArrSet.sepL (as.map (arrAtom h · vs))

namespace ArrSet

private theorem sepL_append (xs ys : List (Mem 64 → Prop)) :
    ArrSet.sepL (xs ++ ys) = (ArrSet.sepL xs ⋆ ArrSet.sepL ys) := by
  induction xs with
  | nil => simp only [List.nil_append, ArrSet.sepL, emp_sep]
  | cons x xs ih => simp only [List.cons_append, ArrSet.sepL, ih, sep_assoc]

private theorem sepL_perm {xs ys : List (Mem 64 → Prop)} (hp : xs.Perm ys) :
    ArrSet.sepL xs = ArrSet.sepL ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [ArrSet.sepL, ih]
  | swap x y l =>
    simp only [ArrSet.sepL]
    rw [← sep_assoc, sep_comm y x, sep_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_perm_filter_partition {α : Type _} (p : α → Bool) :
    ∀ (xs : List α), xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => by simp
  | x :: xs => by
    have ih := list_perm_filter_partition p xs
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact .cons x ih
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

private theorem list_perm_of_nodup_mem_iff {α : Type _} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a, a ∈ xs ↔ a ∈ ys) → xs.Perm ys
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, h => by
    have : y ∈ ([] : List α) := (h y).mpr List.mem_cons_self
    cases this
  | x :: xs, ys, hndx, hndy, h => by
    have hx_mem : x ∈ ys := (h x).mp List.mem_cons_self
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hndx).2
    have hx_nin : x ∉ xs := (List.nodup_cons.mp hndx).1
    have hnd_er : (ys.erase x).Nodup := hndy.erase x
    have hiff : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
      intro a
      rw [hndy.mem_erase_iff]
      constructor
      · intro ha
        have hne : a ≠ x := fun heq => hx_nin (heq ▸ ha)
        exact ⟨hne, (h a).mp (List.mem_cons_of_mem x ha)⟩
      · rintro ⟨hne, hay⟩
        rcases List.mem_cons.mp ((h a).mpr hay) with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
    have ih := list_perm_of_nodup_mem_iff hnd_xs hnd_er hiff
    exact (List.Perm.cons x ih).trans (List.perm_cons_erase hx_mem).symm

@[simp] public theorem nil (h : FullHdr) (vs : ArrVals) : ArrSet h [] vs = emp := rfl

@[simp] public theorem cons (h : FullHdr) (a : ArrayFieldTag) (as : List ArrayFieldTag)
    (vs : ArrVals) :
    ArrSet h (a :: as) vs = (arrAtom h a vs ⋆ ArrSet h as vs) := rfl

public theorem append (h : FullHdr) (as bs : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet h (as ++ bs) vs = (ArrSet h as vs ⋆ ArrSet h bs vs) := by
  unfold ArrSet
  rw [List.map_append, sepL_append]

public theorem perm {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hp : as.Perm bs) : ArrSet h as vs = ArrSet h bs vs :=
  sepL_perm (hp.map (arrAtom h · vs))

/-- Split any `Nodup` subset `sub ⊆ as` out of a `Nodup` list `as`. -/
public theorem carve {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup) :
    ArrSet h as vs = (ArrSet h sub vs ⋆ ArrSet h (as.filter (· ∉ sub)) vs) := by
  have hpart := list_perm_filter_partition (fun a => decide (a ∈ sub)) as
  have hfilt : (as.filter (fun a => decide (a ∈ sub))).Perm sub := by
    refine list_perm_of_nodup_mem_iff (hnd_as.filter _) hnd_sub ?_
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ha => ha.2, fun ha => ⟨hsub ha, ha⟩⟩
  have hperm : as.Perm (sub ++ as.filter (· ∉ sub)) := by
    refine hpart.trans (List.Perm.append hfilt ?_)
    have hnot : as.filter (fun x => !decide (x ∈ sub)) = as.filter (· ∉ sub) := by
      simp only [decide_not]
    rw [hnot]
  rw [perm hperm, append]

/-- Symmetric merge form of `ArrSet.carve`. -/
public theorem merge {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup) :
    (ArrSet h sub vs ⋆ ArrSet h (as.filter (· ∉ sub)) vs) = ArrSet h as vs :=
  (carve sub hsub hnd_as hnd_sub).symm

/-- Carve a single array tag `a ∈ as` out of `ArrSet h as vs`. -/
public theorem extract {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) :
    ArrSet h as vs = (arrAtom h a vs ⋆ ArrSet h (as.erase a) vs) :=
  perm (List.perm_cons_erase ha)

/-- Re-insert a single array tag `a ∈ as` back into `ArrSet h as vs`. -/
public theorem insert {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) :
    (arrAtom h a vs ⋆ ArrSet h (as.erase a) vs) = ArrSet h as vs :=
  (extract ha).symm

/-- Filter form of single-element extraction for `Nodup` lists. -/
public theorem extract_filter {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) (hnd : as.Nodup) :
    ArrSet h as vs = (arrAtom h a vs ⋆ ArrSet h (as.filter (· ≠ a)) vs) := by
  have hsub : [a] ⊆ as := by simp [ha]
  have hnd1 : ([a] : List ArrayFieldTag).Nodup := by simp
  have hc := carve (h := h) (as := as) (vs := vs) [a] hsub hnd hnd1
  simpa only [cons, nil, sep_emp, List.mem_singleton, decide_not] using hc

/-- Any `FullHdr.CfgEq`-preserving header update leaves `ArrSet` unchanged. -/
public theorem congr_hdr {h h' : FullHdr} (hc : h.CfgEq h')
    {as : List ArrayFieldTag} {vs : ArrVals} :
    ArrSet h as vs = ArrSet h' as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a _
  exact (arrAtom_congr_hdr hc a vs).symm

/-- `ArrSet h as` depends only on values of tags `a ∈ as`. -/
public theorem congr_vals {h : FullHdr} {as : List ArrayFieldTag} {vs vs' : ArrVals}
    (heq : ∀ a ∈ as, vs' a = vs a) :
    ArrSet h as vs' = ArrSet h as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a ha
  exact arrAtom_congr_vals (heq a ha)

/-- Setting a tag `a ∉ as` leaves `ArrSet h as` unchanged. -/
public theorem set_of_not_mem {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ as) (xs : List (Val a.elemTy)) :
    ArrSet h as (vs.set a xs) = ArrSet h as vs :=
  congr_vals fun b hb => ArrVals.get_set_ne vs (fun heq => ha (by subst heq; exact hb)) xs

/-- Split `ArrSet h ArrayFieldTag.all vs` into `coreArrays` and `scratchArrays`. -/
public theorem all_eq_core_sep_scratch (h : FullHdr) (vs : ArrVals) :
    ArrSet h ArrayFieldTag.all vs =
      (ArrSet h ArrayFieldTag.coreArrays vs ⋆ ArrSet h ArrayFieldTag.scratchArrays vs) :=
  append h ArrayFieldTag.coreArrays ArrayFieldTag.scratchArrays vs

end ArrSet

/-! ## 4. Sweep-Schedule Region (`swp_sched` at `h.arena - ub`) -/

/-- Aligned byte size of the `swp_sched` buffer `[h.arena - ub .. h.arena)` placed between
`last_learned` and `arena` (`ub = (((h.max_vars + 1) * 4 + 7) / 8) * 8`). -/
@[expose] public def swpSchedBytes (h : FullHdr) : Nat :=
  ((4 * (h.max_vars.toNat + 1) + 7) / 8) * 8

/-- Spatial ownership of the `[h.arena - swpSchedBytes h .. h.arena)` buffer used for the
variable-sweep schedule table (`Sweep`, `Compact`, `Reduce`, `Probe`, `Search`). -/
@[expose] public def swpSchedRegion (h : FullHdr) : Mem 64 → Prop :=
  region (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) (swpSchedBytes h)

public theorem swpSchedRegion_congr {h h' : FullHdr}
    (ha : h'.arena = h.arena) (hm : h'.max_vars = h.max_vars) :
    swpSchedRegion h' = swpSchedRegion h := by
  unfold swpSchedRegion swpSchedBytes
  rw [ha, hm]

public theorem swpSchedRegion_cfgEq {h h' : FullHdr} (hc : h.CfgEq h') :
    swpSchedRegion h' = swpSchedRegion h :=
  swpSchedRegion_congr (congrArg FullHdrCfg.arena hc) (congrArg FullHdrCfg.max_vars hc)

end LeanQbe.T.Examples.Kissat.Spec

namespace LeanQbe.T.Examples.Kissat.Spec.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Pointwise array-value update: takes `new` on tags in `arrs` and `old` elsewhere.
Unfolds to nested `ArrVals.set` for literal `arrs`. -/
@[expose] public def ArrVals.patch : List ArrayFieldTag → ArrVals → ArrVals → ArrVals
  | [], old, _ => old
  | a :: as, old, new => (ArrVals.patch as old new).set a (new a)

/-- Frame-stability predicate for caller extra frames `F`:
`F hp h` does not depend on mutable header fields. -/
@[expose] public def FrameCfgStable (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Prop :=
  ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2

/-- Canonical small-footprint `ArrSet` specification as data.
`G` is the type of ghost witnesses (`Unit` if none).
- `noop` captures read-only or early-return outcomes at the input memory `m` (defaults to `False`).
- `post` captures state-updating outcomes at the output memory `m'`.
By convention the first conjunct of `post` is `h.CfgEq h'`. -/
public structure ArrContract (as rs : List Ty) (G : Type) where
  hp   : Tup Val as → BitVec 64
  arrs : List ArrayFieldTag
  pre  : Tup Val as → G → FullHdr → ArrVals → Prop
  noop : Tup Val as → G → FullHdr → ArrVals → Tup Val rs → Prop := fun _ _ _ _ _ => False
  post : Tup Val as → G → FullHdr → ArrVals → Tup Val rs → FullHdr → ArrVals → Prop

/-- Expand an `ArrContract` into its canonical small-footprint exit-insensitive `Spec as rs`. -/
@[expose] public def ArrContract.toSpec {as rs G} (c : ArrContract as rs G) : Spec as rs :=
  fun args m Q _ =>
    ∃ (g : G) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      c.pre args g h vs ∧
      (Eq (h.At (c.hp args)) ⋆ ArrSet h c.arrs vs ⋆ R) m ∧
      (∀ (res : Tup Val rs), c.noop args g h vs res → Q res m) ∧
      ∀ (res : Tup Val rs) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        c.post args g h vs res h' vs' →
        (Eq (h'.At (c.hp args)) ⋆ ArrSet h' c.arrs vs' ⋆ R) m' → Q res m'

/-- Expand an `ArrContract` onto a caller footprint `big`, with caller frame `F` and extra
caller-side precondition `W`. Arrays in `big \ c.arrs` are preserved via `ArrVals.patch`. -/
@[expose] public def ArrContract.onFootprint {as rs G} (c : ArrContract as rs G)
    (big : List ArrayFieldTag) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → ArrVals → Prop) : Spec as rs :=
  fun args m Q _ =>
    ∃ (g : G) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      c.pre args g h vs ∧ W h vs ∧
      (Eq (h.At (c.hp args)) ⋆ ArrSet h big vs ⋆ F (c.hp args) h ⋆ R) m ∧
      (∀ (res : Tup Val rs), c.noop args g h vs res → Q res m) ∧
      ∀ (res : Tup Val rs) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        c.post args g h vs res h' vs' →
        (Eq (h'.At (c.hp args)) ⋆ ArrSet h' big (ArrVals.patch c.arrs vs vs') ⋆
          F (c.hp args) h' ⋆ R) m' → Q res m'

/-- Canonical `ArrSet` + `M6HdrExt` (`array64 (hp - 2304#64) ext`) specification as data.
By convention the first conjunct of `post` is `h.CfgEq h'`. -/
public structure M6ArrContract (as rs : List Ty) (G : Type) where
  hp   : Tup Val as → BitVec 64
  arrs : List ArrayFieldTag
  pre  : Tup Val as → G → FullHdr → List (BitVec 64) → ArrVals → Prop
  noop : Tup Val as → G → FullHdr → List (BitVec 64) → ArrVals → Tup Val rs → Prop :=
    fun _ _ _ _ _ _ => False
  post : Tup Val as → G → FullHdr → List (BitVec 64) → ArrVals →
    Tup Val rs → FullHdr → List (BitVec 64) → ArrVals → Prop

/-- Expand an `M6ArrContract` into its canonical small-footprint exit-insensitive `Spec as rs`. -/
@[expose] public def M6ArrContract.toSpec {as rs G} (c : M6ArrContract as rs G) : Spec as rs :=
  fun args m Q _ =>
    ∃ (g : G) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      c.pre args g h ext vs ∧
      (Eq (h.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext ⋆
        ArrSet h c.arrs vs ⋆ R) m ∧
      (∀ (res : Tup Val rs), c.noop args g h ext vs res → Q res m) ∧
      ∀ (res : Tup Val rs) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        c.post args g h ext vs res h' ext' vs' →
        (Eq (h'.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext' ⋆
          ArrSet h' c.arrs vs' ⋆ R) m' → Q res m'

/-- Expand an `M6ArrContract` onto a caller footprint `big`, with caller frame `F` and extra
caller-side precondition `W`. Arrays in `big \ c.arrs` are preserved via `ArrVals.patch`. -/
@[expose] public def M6ArrContract.onFootprint {as rs G} (c : M6ArrContract as rs G)
    (big : List ArrayFieldTag) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → List (BitVec 64) → ArrVals → Prop) : Spec as rs :=
  fun args m Q _ =>
    ∃ (g : G) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      c.pre args g h ext vs ∧ W h ext vs ∧
      (Eq (h.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext ⋆
        ArrSet h big vs ⋆ F (c.hp args) h ⋆ R) m ∧
      (∀ (res : Tup Val rs), c.noop args g h ext vs res → Q res m) ∧
      ∀ (res : Tup Val rs) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        c.post args g h ext vs res h' ext' vs' →
        (Eq (h'.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext' ⋆
          ArrSet h' big (ArrVals.patch c.arrs vs vs') ⋆ F (c.hp args) h' ⋆ R) m' → Q res m'

end LeanQbe.T.Examples.Kissat.Spec.Lib
