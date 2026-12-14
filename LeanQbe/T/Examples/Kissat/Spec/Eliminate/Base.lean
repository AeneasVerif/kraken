/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Bounded Variable Elimination Invariants & Footprints (`Spec.Eliminate.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), Option D header frame relations (`FullHdr.CfgEq`),
small-footprint bounds structures, BVE occurrence-entry predicates, and serialized resolvent-buffer
invariants shared by the `15` per-function specifications under `Spec/Eliminate/*.lean`, reusing
the canonical arena, watch, witness, literal-mark, `tarjan_mark`, and `Gates` BVE invariants from
`Spec.Dense.Base`, `Spec.Forward.Base`, `Spec.Gates.Base`, and `Spec.Definition.Base`.

Zero `Spec` function contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition


/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `11`-array footprint of `kissat_bve_collect_occurrences`
(`Gates.bveElimClauseArrs` + `work_stk2`). -/
@[expose] def bveCollectArrs : List ArrayFieldTag :=
  bveElimClauseArrs ++ [.work_stk2]

/-- Exact `13`-array footprint of `kissat_generate_resolvent_pair_lit`
(`Gates.bveGateM8Arrs` + `tmp_lits`, `work_stk2`). -/
@[expose] def bveResolvePairArrs : List ArrayFieldTag :=
  bveGateM8Arrs ++ [.tmp_lits, .work_stk2]

/-- Exact `20`-array footprint of `kissat_bve_flush_units_while_connected`
(`Dense.densePropArrs` + `work_stk1`, `work_stk2`, `sim_sig`, `scratch_buf`). -/
@[expose] def bveFlushArrs : List ArrayFieldTag :=
  densePropArrs ++ [.work_stk1, .work_stk2, .sim_sig, .scratch_buf]

/-- Exact `13`-array transitive footprint of `kissat_bve_weaken_clauses`. -/
@[expose] def bveWeakenArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .arena, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1,
   .work_stk2, .sim_sig, .extend_stk, .scratch_buf]

/-- Exact `12`-array transitive footprint of `kissat_bve_weaken_unit`. -/
@[expose] def bveWeakenUnitArrs : List ArrayFieldTag :=
  [.values, .flags, .arena, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2,
   .sim_sig, .extend_stk, .scratch_buf]

/-- Exact `26`-array transitive footprint of `kissat_bve_commit_resolvents`
(`Dense.denseUnitArrs` + `tmp_lits`, `wsort`, `glue_used`, `work_stk1`, `work_stk2`, `sim_sig`,
`scratch_buf`). -/
@[expose] def bveCommitArrs : List ArrayFieldTag :=
  denseUnitArrs ++
    [.tmp_lits, .wsort, .glue_used, .work_stk1, .work_stk2, .sim_sig, .scratch_buf]

/-- Exact `29`-array transitive footprint of `kissat_eliminate_variable`
(`Dense.denseUnitArrs` + `lit_mark`, `tmp_lits`, `wsort`, `scratch_buf`, `extend_stk`,
`tarjan_mark`, `glue_used`, `work_stk1`, `work_stk2`, `sim_sig`). Frames out `min_clr`,
`red_refs`, `last_learned`, `delayed`, and all non-BVE arrays. -/
@[expose] def elimVarArrs : List ArrayFieldTag :=
  denseUnitArrs ++
    [.lit_mark, .tmp_lits, .wsort, .scratch_buf, .extend_stk,
     .tarjan_mark, .glue_used, .work_stk1, .work_stk2, .sim_sig]

/-- Exact `32`-array transitive footprint of `kissat_eliminate_variables`
(`elimVarArrs` + `red_refs`, `min_clr`, `last_learned`). -/
@[expose] def elimVarsArrs : List ArrayFieldTag :=
  elimVarArrs ++ [.red_refs, .min_clr, .last_learned]

/-- Exact `33`-array transitive footprint of `kissat_eliminate`
(`elimVarsArrs` + `delayed`, paired with `M6HdrExt`). -/
@[expose] def eliminateArrs : List ArrayFieldTag :=
  elimVarsArrs ++ [.delayed]

/-! ## 2. Pure BVE Occurrence-Entry & Resolvent-Buffer Invariants -/

/-- Valid collected BVE occurrence entry for literal `lit`: either an entailed binary watch
`(w &&& 0x80000000 ≠ 0)` with other literal `< 2 * cur_vars`, or a non-garbage arena clause ref. -/
@[expose] def BveEntryOk (F_cur : List (List Nat)) (cur_vars alen : Nat)
    (ar : List (BitVec 32)) (lit : Nat) (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    let ot := (w &&& 0x7FFFFFFF#32).toNat
    ot < 2 * cur_vars ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, ot])
  else
    w.toNat ∈ arenaClauseRefs ar alen ∧ arenaClauseGarb ar w.toNat = false

/-- Weak structural BVE occurrence entry preserved across `PH_GARB` marking and binary watch
deletion (`kissat_bve_weaken_clauses`, `kissat_bve_weaken_unit`). -/
@[expose] def BveWeakItemOk (cur_vars alen : Nat) (ar : List (BitVec 32)) (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    (w &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars
  else
    w.toNat ∈ arenaClauseRefs ar alen

/-- Serialized entailed resolvent buffer `[sz, l_0, ..., l_{sz-1}, ...]` in
`scratch_buf[p ..< r_end)`. -/
inductive ResBufOk (F_cur : List (List Nat)) (cur_vars : Nat) (scr : List (BitVec 32))
    (r_end : Nat) : Nat → Prop where
  | nil : ResBufOk F_cur cur_vars scr r_end r_end
  | cons {p sz : Nat} :
      p + 1 + sz ≤ r_end →
      (scr[p]?.getD 0#32).toNat = sz →
      (∀ k < sz, (scr[p + 1 + k]?.getD 0#32).toNat < 2 * cur_vars) →
      ((List.range sz).map fun k => (scr[p + 1 + k]?.getD 0#32).toNat / 2).Nodup →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((List.range sz).map fun k => (scr[p + 1 + k]?.getD 0#32).toNat)) →
      ResBufOk F_cur cur_vars scr r_end (p + 1 + sz) →
      ResBufOk F_cur cur_vars scr r_end p

/-! ## 3. Small-Footprint & Capacity Bounds Structures -/

/-- Additional capacity & cursor bounds for BVE functions touching `scratch_buf`, `extend_stk`,
and `tmp_lits` (`kissat_eliminate_variable`). -/
structure ElimCapBounds (h : FullHdr) : Prop where
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat

/-- Additional capacity bounds for `kissat_eliminate_variables` (adds `red_refs` for forward
subsumption). -/
structure ElimVarsCapBounds (h : FullHdr) : Prop where
  elim : ElimCapBounds h
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound

/-- Additional capacity bounds for `kissat_eliminate` (adds `delayed` for dense/sparse
transitions). -/
structure ElimM6CapBounds (h : FullHdr) : Prop where
  vars : ElimVarsCapBounds h
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound

/-- Small-footprint `2`-array bounds for `kissat_bve_extend_need`. -/
structure BveExtNeedOk (h : FullHdr) (ar scr : List (BitVec 32)) : Prop where
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  ar_len : ar.length = h.arena_cap.toNat
  scr_len : scr.length = h.scratch_cap.toNat

/-- Small-footprint bounds for `kissat_bve_weaken_clauses` and `kissat_bve_weaken_unit`. -/
structure BveWeakenBounds (h : FullHdr) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_min : 1060 ≤ h.scratch_cap.toNat
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat

/-- Alias for `Gates.BveVarScoreOk`. -/
abbrev ElimVarScoreOk := BveVarScoreOk

/-- Alias for `Gates.BveHeapOk`. -/
abbrev ElimHeapOk := BveHeapOk

/-- Alias for `Gates.BveHeapPushOk`. -/
abbrev ElimHeapPushOk := BveHeapPushOk

/-- Small-footprint `2`-array read-only bounds for `kissat_has_elim_candidates`. -/
structure HasElimCandsOk (h : FullHdr) (fl : List (BitVec 32)) (vals : List (BitVec 8)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat

/-! ## 4. Option D Header Frame Relations (`FullHdr.CfgEq`) -/

/-- Header frame for `kissat_bve_weaken_clauses` and `kissat_bve_weaken_unit`: mutates only
`extend_len`, `wusable`, `num_binary`, and `arena_garbage`. -/
structure BveWeakenFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  arena_len : h'.arena_len = h.arena_len
  wlen : h'.wlen = h.wlen
  trail_end : h'.trail_end = h.trail_end
  propagated : h'.propagated = h.propagated
  cur_level : h'.cur_level = h.cur_level
  dense_mode : h'.dense_mode = h.dense_mode
  fuel : h'.fuel = h.fuel
  inconsistent : h'.inconsistent = h.inconsistent
  oom : h'.oom = h.oom
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val
  extend_len_le : h'.extend_len.toNat ≤ h'.extend_cap.toNat
  first_reducible : h'.first_reducible = h.first_reducible

/-- Header frame for `kissat_bve_commit_resolvents`: preserves `DenseHdrFrame`, `fuel`,
`dense_mode`, `cur_level = 0#64`, non-decreasing `arena_len`, and `first_reducible`. -/
structure BveCommitFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  fuel : h'.fuel = h.fuel
  dense_mode : h'.dense_mode = h.dense_mode
  cur_level_zero : h'.cur_level = 0#64
  arena_len_le : h.arena_len.toNat ≤ h'.arena_len.toNat
  first_reducible : h'.first_reducible = h.first_reducible

/-- Header frame for `kissat_bve_flush_units_while_connected`: preserves Option D `cfg`,
`cur_vars`, `arena_len`, `min_clr_len`, `delayed_len`, `extend_len`, `tmp_len`, `d`, `fuel`,
`dense_mode`, `cur_level = 0#64`, and `first_reducible`. -/
structure BveFlushFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  arena_len : h'.arena_len = h.arena_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  delayed_len : h'.delayed_len = h.delayed_len
  extend_len : h'.extend_len = h.extend_len
  tmp_len : h'.tmp_len = h.tmp_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val
  fuel : h'.fuel = h.fuel
  dense_mode : h'.dense_mode = h.dense_mode
  cur_level_zero : h'.cur_level = 0#64
  first_reducible : h'.first_reducible = h.first_reducible

/-- Header frame for `kissat_eliminate_variable`: preserves Option D `cfg`, `cur_vars`,
`min_clr_len`, `delayed_len`, `d`, `dense_mode`, `cur_level = 0#64`, non-increasing `fuel`,
bounded `extend_len` / `tmp_len`, and `first_reducible`. -/
structure ElimVarFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  min_clr_len : h'.min_clr_len = h.min_clr_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val
  extend_len_le : h'.extend_len.toNat ≤ h'.extend_cap.toNat
  tmp_len_le : h'.tmp_len.toNat ≤ h'.max_vars.toNat
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  dense_mode : h'.dense_mode = h.dense_mode
  cur_level_zero : h'.cur_level = 0#64
  first_reducible : h'.first_reducible = h.first_reducible

/-- Header frame for `kissat_eliminate_variables`: like `ElimVarFrame`, except
`kissat_dense_collect` may update `first_reducible`. -/
structure ElimVarsFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  min_clr_len : h'.min_clr_len = h.min_clr_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val
  extend_len_le : h'.extend_len.toNat ≤ h'.extend_cap.toNat
  tmp_len_le : h'.tmp_len.toNat ≤ h'.max_vars.toNat
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  dense_mode : h'.dense_mode = h.dense_mode
  cur_level_zero : h'.cur_level = 0#64

/-- Header frame for top-level `kissat_eliminate`: starts and ends in sparse mode
(`h'.dense_mode = 0#64`, `h'.cur_level = 0#64`) with non-increasing `fuel` and bounded
`extend_len` / `tmp_len`. -/
structure EliminateFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  min_clr_len : h'.min_clr_len = h.min_clr_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val
  extend_len_le : h'.extend_len.toNat ≤ h'.extend_cap.toNat
  tmp_len_le : h'.tmp_len.toNat ≤ h'.max_vars.toNat
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  dense_mode_zero : h'.dense_mode = 0#64
  cur_level_zero : h'.cur_level = 0#64

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
