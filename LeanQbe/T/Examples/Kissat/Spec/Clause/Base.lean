/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared Clause-Creation Invariants, Footprints & Frame Helpers (`Spec.Clause.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), deterministic `FullHdr` updaters, trail/watch
invariants, and factored pre/post bundles shared by the `5` per-function specifications under
`Spec/Clause/*.lean` (`0` `: Spec` definitions, `0` theorems, `0` `Src.*` / `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `7`-array footprint of `kissat_new_clause` (`flags`, `watch_vec`, `arena`, `watch_stk`,
`wsort`, `tmp_lits`, `glue_used`). -/
@[expose] def newClauseArrs : List ArrayFieldTag :=
  [.flags, .watch_vec, .arena, .watch_stk, .wsort, .tmp_lits, .glue_used]

/-- Exact `17`-array transitive footprint of `kissat_new_binary_clause_impl` and
`kissat_new_binary_clause` (`values`, `flags`, `level`, `reason`, `trail`, `trail_pos`,
`watch_vec`, `watch_stk`, `phases`, `wsort`, `glue_used`, `q_prev`, `q_next`, `q_stamp`,
`heap`, `pos`, `score`). -/
@[expose] def addBinArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk, .phases,
   .wsort, .glue_used, .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

/-- Exact `5`-array transitive footprint of `kissat_new_binary_clause_raw`
(`flags`, `watch_vec`, `watch_stk`, `wsort`, `glue_used`). -/
@[expose] def addBinRawArrs : List ArrayFieldTag :=
  [.flags, .watch_vec, .watch_stk, .wsort, .glue_used]

/-- Exact `16`-array transitive footprint of `kissat_assign_unit` (`Backtrack.kissat_backtrack` +
`Backtrack.kissat_assign_at_level`). -/
@[expose] def assignUnitArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score, .q_prev, .q_next]

/-! ## 2. Exact `FullHdr` Updaters (Preserve `FullHdr.cfg` by `rfl`) -/

/-- Exact `FullHdr` update of `kissat_new_clause` on the `len = 2` binary path. -/
@[expose] noncomputable def newClauseBinHdr (h : FullHdr)
    (wlen' wu' nb' : BitVec 64) : FullHdr :=
  ((h.set_wlen wlen').set_wusable wu').set_num_binary nb'

/-- Exact `FullHdr` update of `kissat_new_clause` on the `len ≥ 3` large-clause path. -/
@[expose] noncomputable def newClauseLargeHdr (h : FullHdr)
    (alen' wlen' wu' fred' ni' nr' : BitVec 64) : FullHdr :=
  (((((h.set_arena_len alen').set_wlen wlen').set_wusable wu').set_first_reducible
    fred').set_num_irred ni').set_num_redundant nr'

/-- Exact `FullHdr` update of `kissat_new_binary_clause_impl` / `kissat_new_binary_clause`. -/
@[expose] noncomputable def addBinHdr (h : FullHdr)
    (te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64) : FullHdr :=
  ((((((((((((h.set_trail_end te').set_unassigned unass').set_unflushed unfl').set_wlen
    wlen').set_wusable wu').set_num_binary nb').set_oom oom').set_inconsistent
      inc').set_q_search_idx
    qsi').set_q_search_stamp qss').set_q_first qf').set_q_last ql').set_heap_len hl'

/-- Exact `FullHdr` update of `kissat_new_binary_clause_raw`. -/
@[expose] noncomputable def addBinRawHdr (h : FullHdr)
    (wlen' wu' nb' oom' : BitVec 64) : FullHdr :=
  (((h.set_wlen wlen').set_wusable wu').set_num_binary nb').set_oom oom'

/-- Exact `FullHdr` update of `kissat_assign_unit`. -/
@[expose] noncomputable def assignUnitHdr (h : FullHdr)
    (te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64) : FullHdr :=
  ((((((((((((h.set_trail_end te').set_propagated prop').set_cur_level cl').set_unassigned
    unass').set_unflushed unfl').set_inconsistent inc').set_target_assigned ta').set_best_assigned
    ba').set_heap_len hl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first
    qf').set_q_last ql'

/-! ## 3. Small-Footprint Trail & Watch Invariants -/

/-- Trail, assignment, level-0 soundness, and `frame_trail` invariant over `(h, vs)`
independent of `arena`, `watch_vec`, and `watch_stk`. -/
structure ClauseTrailOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  cur_level_le : h.cur_level.toNat ≤ h.trail_end.toNat
  trail_lits_lt : ∀ i < h.trail_end.toNat,
    (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  trail_vars_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j
  vals_domain : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8
  vals_neg_iff : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 0xFF#8 ↔ vs.values[l ^^^ 1]?.getD 0#8 = 1#8
  trail_vals_true : ∀ i < h.trail_end.toNat,
    vs.values[(vs.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
  vals_pos_on_trail : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    0 < (vs.level[l / 2]?.getD 0#32).toNat →
    ∃ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat = l
  vals_lvl_le : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
  dec_earliest : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
    (0 < (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) →
    j ≤ i
  levels_inhabited : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    ∃ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L
  vals_level0_sound : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  trail_pos_inv : ∀ i < h.trail_end.toNat,
    (vs.trail_pos[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i
  vals_level0_rsn_none : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    vs.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
  frame_trail_lt : ∀ L ≤ h.cur_level.toNat,
    (if L = 0 then 0 else (vs.frame_trail[L]?.getD 0#32).toNat) ≤ h.trail_end.toNat
  frame_trail_mono : ∀ L1 L2, L1 ≤ L2 → L2 ≤ h.cur_level.toNat →
    (if L1 = 0 then 0 else (vs.frame_trail[L1]?.getD 0#32).toNat) ≤
    (if L2 = 0 then 0 else (vs.frame_trail[L2]?.getD 0#32).toNat)
  frame_trail_before_lt : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    ∀ i < (vs.frame_trail[L]?.getD 0#32).toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < L

theorem ClauseTrailOk.lvl_le {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat :=
  ht.vals_lvl_le _ (ht.trail_lits_lt i hi) (ht.trail_vals_true i hi)

theorem ClauseTrailOk.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  ht.vals_level0_sound _ (ht.trail_lits_lt i hi) (ht.trail_vals_true i hi) hl0

theorem ClauseTrailOk.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  ht.vals_level0_rsn_none _ (ht.trail_lits_lt i hi) (ht.trail_vals_true i hi) hl0

/-- Every newly appended watch entry on literal `l < 2 * h.cur_vars` is a valid entailed binary
watch, and existing watch prefixes are preserved (`kissat_new_binary_clause_impl`). -/
@[expose] def WatchBinExtendOk (F_cur : List (List Nat)) (h : FullHdr)
    (vs vs' : ArrVals) : Prop :=
  ∀ l < 2 * h.cur_vars.toNat,
    watchSize vs.watch_vec l ≤ watchSize vs'.watch_vec l ∧
    (∀ k < watchSize vs.watch_vec l,
      vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
        vs.watch_stk[watchOff vs.watch_vec l + k]?) ∧
    ∀ k, watchSize vs.watch_vec l ≤ k → k < watchSize vs'.watch_vec l →
      ∃ w0 : BitVec 32,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat])

/-! ## 4. Factored Pre/Post Packages (`kissat_new_clause`, `addBin`, `assignUnit`) -/

/-- Bounds and sparse 2WL invariants for `kissat_new_clause` (`6` arrays). -/
structure NewClauseOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  dense_zero : h.dense_mode = 0#64
  arr_lens : ArrLensOk h newClauseArrs vs
  arena : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  watches : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    vs.arena vs.watch_vec vs.watch_stk

/-- Input clause assumptions on `vs.tmp_lits.take len` for `kissat_new_clause`. -/
structure NewClauseTmpOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (len : BitVec 32) : Prop where
  len_le : len.toNat ≤ h.max_vars.toNat
  on_ge2 : 2 ≤ len.toNat →
    (∀ l ∈ (vs.tmp_lits.take len.toNat).map BitVec.toNat, l < 2 * h.cur_vars.toNat) ∧
    ((vs.tmp_lits.take len.toNat).map fun x => x.toNat / 2).Nodup ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take len.toNat).map BitVec.toNat))

/-- Postcondition package for `kissat_new_clause` when `len = 2`. -/
structure NewClauseBinPost (F_cur : List (List Nat)) (h h' : FullHdr)
    (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  ret : r = 0xFFFFFFFF#64 ∨ r = 0xFFFFFFFE#64
  ok : NewClauseOk F_cur h' vs'
  unowned_eq : ∀ a, a ∉ newClauseArrs → vs' a = vs a
  arena_eq : vs'.arena = vs.arena
  tmp_eq : vs'.tmp_lits = vs.tmp_lits
  watch_ext : WatchBinExtendOk F_cur h vs vs'
  glue_used_23_eq : vs'.glue_used[23]? = vs.glue_used[23]?

/-- Postcondition package for `kissat_new_clause` when `len ≥ 3`. -/
structure NewClauseLargePost (F_cur : List (List Nat)) (h h' : FullHdr)
    (vs vs' : ArrVals) (len : BitVec 32) (red : Bool) (r : BitVec 64) : Prop where
  ret : r = 0xFFFFFFFF#64 ∨ r = h.arena_len
  ok : NewClauseOk F_cur h' vs'
  unowned_eq : ∀ a, a ∉ newClauseArrs → vs' a = vs a
  flags_eq_red : red = true → vs'.flags = vs.flags ∧ vs'.glue_used = vs.glue_used
  flags_active_eq : ∀ v < h.cur_vars.toNat,
    (vs'.flags[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)
  on_fail_flags : r = 0xFFFFFFFF#64 → vs'.flags = vs.flags ∧ vs'.glue_used = vs.glue_used
  tmp_eq : vs'.tmp_lits = vs.tmp_lits
  arena_prefix : ∀ k < h.arena_len.toNat, vs'.arena[k]? = vs.arena[k]?
  on_fail_alen : r = 0xFFFFFFFF#64 → h'.arena_len = h.arena_len
  old_refs : ∀ ref ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
    ref ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
    arenaClauseGarb vs'.arena ref = arenaClauseGarb vs.arena ref ∧
    arenaClauseLits vs'.arena ref = arenaClauseLits vs.arena ref
  nodup_pres : ArenaVarsNodup h.arena_len.toNat vs.arena →
    ArenaVarsNodup h'.arena_len.toNat vs'.arena
  first_red_pres : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena →
    FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena
  on_ok : r = h.arena_len →
    h'.arena_len.toNat = h.arena_len.toNat + 3 + len.toNat ∧
    h.arena_len.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
    arenaClauseGarb vs'.arena h.arena_len.toNat = false ∧
    arenaClauseLits vs'.arena h.arena_len.toNat =
      (vs.tmp_lits.take len.toNat).map BitVec.toNat
  on_fail_watches : r = 0xFFFFFFFF#64 → ∀ l < 2 * h.cur_vars.toNat,
    watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
    ∀ idx < watchSize vs.watch_vec l,
      vs'.watch_stk[watchOff vs'.watch_vec l + idx]? =
        vs.watch_stk[watchOff vs.watch_vec l + idx]?
  on_ok_srch : r = h.arena_len →
    (vs'.arena[h.arena_len.toNat + 1]?.getD 0#32).toNat = 2
  on_ok_watches : r = h.arena_len →
    let a := vs.tmp_lits[0]?.getD 0#32
    let b := vs.tmp_lits[1]?.getD 0#32
    let c32 := BitVec.setWidth 32 h.arena_len
    watchSize vs'.watch_vec a.toNat = watchSize vs.watch_vec a.toNat + 2 ∧
    (∀ i < watchSize vs.watch_vec a.toNat,
      vs'.watch_stk[watchOff vs'.watch_vec a.toNat + i]? =
        vs.watch_stk[watchOff vs.watch_vec a.toNat + i]?) ∧
    vs'.watch_stk[watchOff vs'.watch_vec a.toNat + watchSize vs.watch_vec a.toNat]? =
      some (b &&& 0x7FFFFFFF#32) ∧
    vs'.watch_stk[watchOff vs'.watch_vec a.toNat + watchSize vs.watch_vec a.toNat + 1]? =
      some c32 ∧
    watchSize vs'.watch_vec b.toNat = watchSize vs.watch_vec b.toNat + 2 ∧
    (∀ i < watchSize vs.watch_vec b.toNat,
      vs'.watch_stk[watchOff vs'.watch_vec b.toNat + i]? =
        vs.watch_stk[watchOff vs.watch_vec b.toNat + i]?) ∧
    vs'.watch_stk[watchOff vs'.watch_vec b.toNat + watchSize vs.watch_vec b.toNat]? =
      some (a &&& 0x7FFFFFFF#32) ∧
    vs'.watch_stk[watchOff vs'.watch_vec b.toNat + watchSize vs.watch_vec b.toNat + 1]? =
      some c32 ∧
    ∀ l < 2 * h.cur_vars.toNat, l ≠ a.toNat → l ≠ b.toNat →
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ i < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + i]? =
          vs.watch_stk[watchOff vs.watch_vec l + i]?
  glue_used_23_eq : vs'.glue_used[23]? = vs.glue_used[23]?

/-- Bounds, level-0 trail soundness, and watch-stack layout for `kissat_new_binary_clause*`. -/
structure AddBinOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  cur_level_zero : h.cur_level = 0#64
  arr_lens : ArrLensOk h addBinArrs vs
  trail_ok : ClauseTrailOk F0 F_cur h vs
  layout : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk

/-- Postcondition package for `kissat_new_binary_clause*`. -/
structure AddBinPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  ret : r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64
  ok : AddBinOk F0 F_cur h' vs'
  unowned_eq : ∀ a, a ∉ addBinArrs → vs' a = vs a
  watch_ext : WatchBinExtendOk F_cur h vs vs'
  oom_zero : h'.oom = 0#64 → h.oom = 0#64
  on_20 : r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64
  on_2 : r = 2#64 → h'.oom ≠ 0#64
  glue_used_23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  gu_other : ∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs.glue_used[i]?
  inconsistent_eq : r ≠ 20#64 → h'.inconsistent = h.inconsistent

/-- Bounds and trail soundness for `kissat_assign_unit` (`14` arrays). -/
structure AssignUnitOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  cur_level_lt : h.cur_level.toNat < 2 ^ 64
  arr_lens : ArrLensOk h assignUnitArrs vs
  trail_ok : ClauseTrailOk F0 F_cur h vs

/-- Postcondition package for `kissat_assign_unit`. -/
structure AssignUnitPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (lit : BitVec 32) (ok : Bool) : Prop where
  ok_post : AssignUnitOk F0 F_cur h' vs'
  cur_level_zero : h'.cur_level = 0#64
  unowned_eq : ∀ a, a ∉ assignUnitArrs → vs' a = vs a
  on_false_lt : lit.toNat < 2 * h.cur_vars.toNat → ok = false →
    F0.Unsat ∧ h'.inconsistent ≠ 0#64
  on_false : ok = false →
    2 * h.cur_vars.toNat ≤ lit.toNat ∨ (F0.Unsat ∧ h'.inconsistent ≠ 0#64)

/-- Bounds and watch-stack layout for `kissat_new_binary_clause_raw` (`5` arrays). -/
structure AddBinRawOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  arr_lens : ArrLensOk h addBinRawArrs vs
  layout : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk

/-- Postcondition package for `kissat_new_binary_clause_raw`. -/
structure AddBinRawPost (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  ret : r = 0#64 ∨ r = 1#64 ∨ r = 2#64
  ok : AddBinRawOk h' vs'
  unowned_eq : ∀ a, a ∉ addBinRawArrs → vs' a = vs a
  watch_ext : WatchBinExtendOk F_cur h vs vs'
  oom_zero : h'.oom = 0#64 → h.oom = 0#64
  on_2 : r = 2#64 → h'.oom ≠ 0#64
  glue_used_23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  gu_other : ∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs.glue_used[i]?

end LeanQbe.T.Examples.Kissat.Spec.Clause
