/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Eliminate` (`Spec.Eliminate`)

Coalesced specification module defining `Eliminate` contracts and `specs` matching
`Src.Eliminate.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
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

/-- Small-footprint `2`-array read-only specification of `kissat_has_elim_candidates(h)`:
scans `flags` and `values` over `0 ..< h.cur_vars` without mutating memory. -/
@[expose] def hasElimCandidatesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (vals : List (BitVec 8)) (R : Mem 64 → Prop),
      HasElimCandsOk h fl vals ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆ R) m ∧
      ∀ ok : Bool, Q (ok, ()) m

/-- Small-footprint `7`-array specification of `kissat_elim_heap_update(h, hlen, v)`:
if `v` is currently in the BVE heap (`hp[mv + v] < hlen`), recomputes `v`'s priority key in
`sim_sig` and restores the max-heap invariant in `work_stk1` via `elim_heap_{up,down}`. -/
@[expose] def elimHeapUpdateSpec : Spec [i64, i64, i32] [] :=
  fun (hp, _hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs ws1 ws2 : List (BitVec 32)) (sc ss : List (BitVec 64))
      (R : Mem 64 → Prop),
      BveHeapPushOk h wvec wstk qs ws1 sc ss ∧
      ws2.length = 2 * h.max_vars.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.work_stk2 ws2 ⋆ array64 h.sim_sig ss ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (ss' : List (BitVec 64)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        ss'.length = h.max_vars.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
          array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
          array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array (t := i32) h.work_stk2 ws2 ⋆ array64 h.sim_sig ss' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`12`-array) specification of
`kissat_generate_resolvent_pair_lit(h, l0, pc, nc)`: resolves `pc` (containing `l0`) with `nc`
(containing `l0 ^^^ 1`), returning `0#32` (tautology/satisfied, possibly eliminating satisfied `nc`
via `PH_GARB` + BVE heap push), `1#32`, or `2#32` (non-tautological entailed unit from `pc`). -/
@[expose] def generateResolventPairLitSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (hp, l0, pc, nc, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ 1060 ≤ h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveResolvePairArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      Level0ValsSound F_cur h.cur_vars.toNat vs.values ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      l0.toNat < 2 * h.cur_vars.toNat ∧
      (if (pc &&& 0x80000000#32) ≠ 0#32 then
        let ot := (pc &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, ot])
      else
        pc.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        (∀ l ∈ arenaClauseLits vs.arena pc.toNat, l < 2 * h.cur_vars.toNat) ∧
        ((arenaClauseLits vs.arena pc.toNat).map (· / 2)).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits vs.arena pc.toNat))) ∧
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc ∧
      (if (pc &&& 0x80000000#32) ≠ 0#32 then
        vs.values[(pc &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8
      else
        ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
          vs.values[l]?.getD 0#8 ≠ 1#8) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveResolvePairArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (ag' ni' nr' tl' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := (((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr').set_tmp_len
          tl'
        ArrLensOk h' bveResolvePairArrs vs' →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        LitMarksClear h.max_vars.toNat vs'.lit_mark →
        BveFlagsRel vs.values vs.flags vs'.flags →
        GateClausesMarkedGarb (fun i => (nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat)
          vs.arena vs'.arena →
        ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
        (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
        tl'.toNat ≤ h.cur_vars.toNat →
        (r = 0#32 ∨ r = 1#32 ∨ r = 2#32) →
        (r = 1#32 → tl' = 1#64 →
          if (pc &&& 0x80000000#32) ≠ 0#32 then
            (vs'.tmp_lits[0]?.getD 0#32).toNat ≠ (pc &&& 0x7FFFFFFF#32).toNat
          else
            ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
              l ≠ (vs'.tmp_lits[0]?.getD 0#32).toNat) →
        (r ≠ 0#32 →
          (∀ k < tl'.toNat, (vs'.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          ((vs'.tmp_lits.take tl'.toNat).map fun x => x.toNat / 2).Nodup ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((vs'.tmp_lits.take tl'.toNat).map BitVec.toNat))) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveResolvePairArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`15`-array) specification of
`kissat_bve_flush_units_while_connected(h, has_heap)`: propagates pending level-0 units in dense
mode while the occurrence lists are connected, removes satisfied clauses from occurrence watches
(marking them `PH_GARB`, updating `flags` and optionally the BVE heap when
`has_heap && 2048 ≤ h.scratch_cap`), and returns `false` iff `F0.Unsat`. -/
@[expose] def bveFlushUnitsWhileConnectedSpec : Spec [i64, .bool] [.bool] :=
  fun (hp, has_heap, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveFlushArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (has_heap = true → 2048 ≤ h.scratch_cap.toNat →
        (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveFlushArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveFlushFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' bveFlushArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        vs'.frame_trail = vs.frame_trail →
        (has_heap = false → vs'.scratch_buf = vs.scratch_buf) →
        (has_heap = true → 2048 ≤ h.scratch_cap.toNat →
          ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) ∧
          (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveFlushArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`10`-array) specification of
`kissat_bve_collect_occurrences(h, lit, out, cap)`: scans dense occurrence watches of `lit`
(pruning satisfied binary watches from `watch_stk`, marking `FL_ELIM_C`, and pushing onto the BVE
heap when `2048 ≤ h.scratch_cap`), and writes up to `cap` active binary / irredundant large entries
into `scratch_buf[out_off ..< out_off + cap)` (returning `0xFFFFFFFF#32` on overflow). -/
@[expose] def bveCollectOccurrencesSpec : Spec [i64, i32, i64, i32] [i32] :=
  fun (hp, lit, out_ptr, cap, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (out_off : Nat)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveCollectArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      out_ptr = h.scratch_buf + BitVec.ofNat 64 (4 * out_off) ∧
      out_off + cap.toNat ≤ h.scratch_cap.toNat ∧
      (2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h) ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧
      (2048 ≤ h.scratch_cap.toNat →
        (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveCollectArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (wu' nb' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := (h.set_wusable wu').set_num_binary nb'
        ArrLensOk h' bveCollectArrs vs' →
        vs'.values = vs.values → vs'.arena = vs.arena →
        vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
        BveFlagsRel vs.values vs.flags vs'.flags →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        (∀ i < h.scratch_cap.toNat,
          (i < out_off ∨ out_off + cap.toNat ≤ i) →
          (2048 ≤ h.scratch_cap.toNat → i ≠ bveHeapIdx h) →
          vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (2048 ≤ h.scratch_cap.toNat →
          (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) →
        (r = 0xFFFFFFFF#32 ∨
          (r.toNat ≤ cap.toNat ∧
            ∀ i < r.toNat,
              BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena lit.toNat
                (vs'.scratch_buf[out_off + i]?.getD 0#32))) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`12` arrays) specification of
`kissat_bve_weaken_clauses(h, blk_lit, off, cnt)`: pushes each binary/large occurrence in
`scratch_buf[off ..< off + cnt)` to the extension stack, deletes/marks-garbage the clause, sets
`FL_ELIM_C` in `flags`, and pushes active unassigned neighbors onto the BVE heap. -/
@[expose] def bveWeakenClausesSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, blk_lit, off, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      BveWeakenBounds h ∧ ArrLensOk h bveWeakenArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      blk_lit.toNat < 2 * h.cur_vars.toNat ∧
      off.toNat + cnt.toNat ≤ h.scratch_cap.toNat ∧
      off.toNat + cnt.toNat ≤ bveHeapIdx h ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (∀ i < cnt.toNat,
        BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveWeakenArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveWeakenFrame h h' →
        ArrLensOk h' bveWeakenArrs vs' →
        vs'.values = vs.values →
        vs'.level = vs.level →
        vs'.q_stamp = vs.q_stamp →
        vs'.score = vs.score →
        ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
        Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`23` arrays) specification of
`kissat_bve_commit_resolvents(h, r_off, r_end)`: commits serialized entailed resolvents in
`scratch_buf[r_off ..< r_end)` (filtering against level-0 `values` via `tmp_lits`) as empty
(`20`), unit, binary, or newly allocated arena clauses with dense watches and BVE heap updates,
returning `1#64` (ok), `2#64` (OOM), or `20#64` (`F0.Unsat`). -/
@[expose] def bveCommitResolventsSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, r_off, r_end, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ 1060 ≤ h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveCommitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      r_off.toNat ≤ r_end.toNat ∧ r_end.toNat ≤ h.scratch_cap.toNat ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      ResBufOk F_cur h.cur_vars.toNat vs.scratch_buf r_end.toNat r_off.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveCommitArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveCommitFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' bveCommitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        vs'.scratch_buf = vs.scratch_buf →
        (∀ cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' bveCommitArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `2`-array read-only specification of `kissat_bve_extend_need(h, off, cnt)`:
computes the extension-stack word budget needed to weaken `scratch_buf[off ..< off + cnt)` without
mutating memory. -/
@[expose] def bveExtendNeedSpec : Spec [i64, i32, i32] [i64] :=
  fun (hp, off, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (ar scr : List (BitVec 32)) (R : Mem 64 → Prop),
      BveExtNeedOk h ar scr ∧
      off.toNat + cnt.toNat ≤ h.scratch_cap.toNat ∧
      (∀ i < cnt.toNat,
        let w := scr[off.toNat + i]?.getD 0#32
        (w &&& 0x80000000#32) ≠ 0#32 ∨ w.toNat + 2 < h.arena_cap.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

/-- Small-footprint `ArrSet` (`11` arrays) specification of
`kissat_bve_weaken_unit(h, blk_lit, off, cnt)`: deletes binary occurrences, marks large occurrences
garbage, sets `FL_ELIM_C` in `flags`, pushes active unassigned neighbors onto the BVE heap, and
pushes the unit witness `(blk_lit & PW_LIT_MASK) | EXT_BLK_FLAG` to `extend_stk`. -/
@[expose] def bveWeakenUnitSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, blk_lit, off, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      BveWeakenBounds h ∧ ArrLensOk h bveWeakenUnitArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      blk_lit.toNat < 2 * h.cur_vars.toNat ∧
      off.toNat + cnt.toNat ≤ h.scratch_cap.toNat ∧
      off.toNat + cnt.toNat ≤ bveHeapIdx h ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (∀ i < cnt.toNat,
        BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveWeakenUnitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveWeakenFrame h h' →
        ArrLensOk h' bveWeakenUnitArrs vs' →
        vs'.values = vs.values →
        vs'.q_stamp = vs.q_stamp →
        vs'.score = vs.score →
        ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
        Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenUnitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`28` arrays) specification of `kissat_eliminate_variable(h, v)`:
performs dense-mode BVE (pure-literal, gate-restricted resolution, weakening, commitment, and BVE
heap updates) on variable `v < h.cur_vars`, returning `1#64`, `2#64` (OOM), or `20#64`
(`F0.Unsat`) while framing `work_stk2`, `min_clr`, `red_refs`, `last_learned`, and `delayed`. -/
@[expose] def eliminateVariableSpec : Spec [i64, i32] [i64] :=
  fun (hp, v, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ElimCapBounds h ∧ ArrLensOk h elimVarArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      v.toNat < h.cur_vars.toNat ∧
      vs.values[2 * v.toNat]?.getD 0#8 = 0#8 ∧
      (2048 ≤ h.scratch_cap.toNat →
        (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ElimVarFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' elimVarArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        (2048 ≤ h'.scratch_cap.toNat →
          (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
        (∀ cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `2`-array specification of `kissat_elim_heap_pop(h, hlen)`:
pops the maximum-priority variable from `work_stk1` (keyed by `sim_sig`) and sifts the replacement
down, updating only `work_stk1` while preserving its length `2 * h.max_vars`. -/
@[expose] def elimHeapPopSpec : Spec [i64, i64] [i32] :=
  fun (hp, _hlen, ()) m Q _ =>
    ∃ (h : FullHdr) (ws1 : List (BitVec 32)) (ss : List (BitVec 64)) (R : Mem 64 → Prop),
      ElimHeapOk h ws1 ss ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array64 h.sim_sig ss ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`32` arrays) specification of
`kissat_eliminate_variables(h, res_lim)`: runs up to `2` rounds of dense forward subsumption,
connected unit flushing, priority-heap BVE elimination, large-watch flushing, and dense arena
collection, returning `1#64` or `20#64` (`F0.Unsat`) while preserving `CoreWitnessInv`,
`LitMarksClear`, `TmkZeroArr`, `ArenaVarsNodup`, and `LastLearnedWf`. -/
@[expose] def eliminateVariablesSpec : Spec [i64, i64] [i64] :=
  fun (hp, _res_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ElimVarsCapBounds h ∧ ArrLensOk h elimVarsArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ElimVarsFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' elimVarsArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint M6 + `ArrSet` (`33` arrays) specification of `kissat_eliminate(h, initial)`:
runs top-level bounded variable elimination (scheduling, dense-mode entry, forward subsumption,
BVE rounds, sparse-mode resumption, and `bigbig` classification), returning `1#64` or `20#64`
(`F0.Unsat`) in sparse level-0 mode. -/
@[expose] def eliminateSpec : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ElimM6CapBounds h ∧
      ArrLensOk h eliminateArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h eliminateArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        EliminateFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' eliminateArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' eliminateArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `SpecEntry` table matching `Src.Eliminate.fns` 1-to-1 (`13` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_elim_heap_update", [i64, i64, i32], [],
      elimHeapUpdateSpec, true⟩
  , ⟨"kissat_generate_resolvent_pair_lit", [i64, i32, i32, i32], [i32],
      generateResolventPairLitSpec, true⟩
  , ⟨"kissat_bve_flush_units_while_connected", [i64, .bool], [.bool],
      bveFlushUnitsWhileConnectedSpec, true⟩
  , ⟨"kissat_bve_collect_occurrences", [i64, i32, i64, i32], [i32],
      bveCollectOccurrencesSpec, true⟩
  , ⟨"kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool],
      bveWeakenClausesSpec, true⟩
  , ⟨"kissat_bve_commit_resolvents", [i64, i64, i64], [i64],
      bveCommitResolventsSpec, true⟩
  , ⟨"kissat_bve_extend_need", [i64, i32, i32], [i64],
      bveExtendNeedSpec, true⟩
  , ⟨"kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool],
      bveWeakenUnitSpec, true⟩
  , ⟨"kissat_eliminate_variable", [i64, i32], [i64],
      eliminateVariableSpec, true⟩
  , ⟨"kissat_elim_heap_pop", [i64, i64], [i32],
      elimHeapPopSpec, true⟩
  , ⟨"kissat_eliminate_variables", [i64, i64], [i64],
      eliminateVariablesSpec, true⟩
  , ⟨"kissat_has_elim_candidates", [i64], [.bool],
      hasElimCandidatesSpec, true⟩
  , ⟨"kissat_eliminate", [i64, .bool], [i64],
      eliminateSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
