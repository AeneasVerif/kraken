/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Frontend.C0.RecordBytesElab

/-!
# Shared Kissat Core Specification Definitions (`Spec.Core`)

Pure shared Wave 0–5 definitions (`0` theorems, `0` `Proof.*` imports):
1. `KissatDimacs` and structural `FullHdr` generated via `c0_header_record_bytes!`.
2. `FullHdrCfg`, `FullHdr.cfg`, `FullHdr.CfgEq`, `M6Geom`, and `m6Magic`.
3. `ArrayFieldTag`, `ArrVals`, `arrAtom`, `ArrSet`, `swpSchedRegion`, `ArrContract`, and
   `M6ArrContract`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec

c0_header_record_bytes! [FullHdr] "kissat_internal.h"

end LeanQbe.T.Examples.Kissat.Spec

end

namespace LeanQbe.T.Examples.Kissat.Spec

open Std.ExtHashMap
open LeanQbe.T

/-! ## 1. `FullHdrCfg`, `FullHdr.cfg`, and `FullHdr.CfgEq` (`52` Immutable Words) -/

/-- Projection of the `52` immutable configuration and array-pointer words of `FullHdr`
(the image of legacy `FullCfg`). -/
public structure FullHdrCfg where
  mv : BitVec 64
  nc : BitVec 64
  arena_cap : BitVec 64
  wcap : BitVec 64
  values : BitVec 64
  mark : BitVec 64
  level : BitVec 64
  reason : BitVec 64
  trail : BitVec 64
  watch_vec : BitVec 64
  arena : BitVec 64
  watch_stk : BitVec 64
  delayed : BitVec 64
  tmp_lits : BitVec 64
  heap : BitVec 64
  pos : BitVec 64
  score : BitVec 64
  phases : BitVec 64
  min_stk : BitVec 64
  min_clr : BitVec 64
  min_depth : BitVec 64
  trail_pos : BitVec 64
  q_prev : BitVec 64
  q_next : BitVec 64
  q_stamp : BitVec 64
  phases_target : BitVec 64
  phases_best : BitVec 64
  wsort : BitVec 64
  shrink_stk : BitVec 64
  red_refs : BitVec 64
  glue_used : BitVec 64
  red_cap : BitVec 64
  delayed_cap : BitVec 64
  max_vars : BitVec 64
  bva_cap : BitVec 64
  flags : BitVec 64
  lit_mark : BitVec 64
  repr : BitVec 64
  sim_sig : BitVec 64
  frame_trail : BitVec 64
  frame_dec : BitVec 64
  work_stk1 : BitVec 64
  work_stk2 : BitVec 64
  tarjan_mark : BitVec 64
  tarjan_reach : BitVec 64
  walk_vals : BitVec 64
  walk_best : BitVec 64
  extend_stk : BitVec 64
  extend_cap : BitVec 64
  scratch_buf : BitVec 64
  scratch_cap : BitVec 64
  last_learned : BitVec 64

/-- Reducible view of the `52` immutable configuration and array-pointer words of `FullHdr`.
Preserved definitionally (`rfl`) under every mutable `FullHdr.set_*` setter. -/
@[expose, reducible] public def FullHdr.cfg (h : FullHdr) : FullHdrCfg :=
  ⟨h.d.mv, h.d.nc, h.arena_cap, h.wcap, h.values, h.mark, h.level, h.reason, h.trail, h.watch_vec,
   h.arena, h.watch_stk, h.delayed, h.tmp_lits, h.heap, h.pos, h.score, h.phases, h.min_stk,
   h.min_clr, h.min_depth, h.trail_pos, h.q_prev, h.q_next, h.q_stamp, h.phases_target,
   h.phases_best, h.wsort, h.shrink_stk, h.red_refs, h.glue_used, h.red_cap, h.delayed_cap,
   h.max_vars, h.bva_cap, h.flags, h.lit_mark, h.repr, h.sim_sig, h.frame_trail, h.frame_dec,
   h.work_stk1, h.work_stk2, h.tarjan_mark, h.tarjan_reach, h.walk_vals, h.walk_best, h.extend_stk,
   h.extend_cap, h.scratch_buf, h.scratch_cap, h.last_learned⟩

/-- Agreement on all `52` immutable configuration and array-pointer words of `FullHdr`. -/
public abbrev FullHdr.CfgEq (h h' : FullHdr) : Prop := h'.cfg = h.cfg


/-! ## 2. `M6Geom` & `m6Magic` (`2,304`-Byte `M6HdrExt` Prefix) -/

/-- M6 extension geometry (`2,304 ≤ hp.toNat` so `hp - 2304#64` does not underflow, and
`ext.length = 288`). Equivalent to legacy `FullM6HdrCfgOk ∧ M6HdrExtOk`. -/
public structure M6Geom (hp : BitVec 64) (ext : List (BitVec 64)) : Prop where
  cfg : 2304 ≤ hp.toNat
  len : ext.length = 288

/-- Initialization magic stored at `M6HdrExt` word `0` (`"M6HDREX1"`). -/
@[expose] public def m6Magic : BitVec 64 := 0x4D36484452455831#64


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


/-- Right-fold separating conjunction of a list of heap predicates (namespaced under `ArrSet`). -/
@[expose] public def ArrSet.sepL : List (Mem 64 → Prop) → Mem 64 → Prop
  | [] => emp
  | p :: ps => p ⋆ ArrSet.sepL ps

/-- Separating conjunction of all `ArrayFieldTag` atoms in `as` under header `h` and values `vs`. -/
@[expose] public def ArrSet (h : FullHdr) (as : List ArrayFieldTag) (vs : ArrVals) :
    Mem 64 → Prop :=
  ArrSet.sepL (as.map (arrAtom h · vs))


/-! ## 4. Sweep-Schedule Region (`swp_sched` at `h.arena - ub`) -/

/-- Aligned byte size of the `swp_sched` buffer `[h.arena - ub .. h.arena)` placed between
`last_learned` and `arena` (`ub = (((h.max_vars + 1) * 4 + 7) / 8) * 8`). -/
@[expose] public def swpSchedBytes (h : FullHdr) : Nat :=
  ((4 * (h.max_vars.toNat + 1) + 7) / 8) * 8

/-- Spatial ownership of the `[h.arena - swpSchedBytes h .. h.arena)` buffer used for the
variable-sweep schedule table (`Sweep`, `Compact`, `Reduce`, `Probe`, `Search`). -/
@[expose] public def swpSchedRegion (h : FullHdr) : Mem 64 → Prop :=
  region (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) (swpSchedBytes h)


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
