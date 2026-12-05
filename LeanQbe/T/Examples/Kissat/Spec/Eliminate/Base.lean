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

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `10`-array footprint of `kissat_bve_collect_occurrences`
(`= Gates.bveElimClauseArrs`). -/
@[expose] def bveCollectArrs : List ArrayFieldTag :=
  bveElimClauseArrs

/-- Exact `12`-array footprint of `kissat_generate_resolvent_pair_lit` and
`kissat_generate_resolvent_pair` (`Gates.bveGateM8Arrs` + `tmp_lits`). -/
@[expose] def bveResolvePairArrs : List ArrayFieldTag :=
  bveGateM8Arrs ++ [.tmp_lits]

/-- Exact `15`-array footprint of `kissat_bve_flush_units_while_connected`
(`Dense.densePropArrs` + `q_stamp`, `score`, `work_stk1`, `sim_sig`, `scratch_buf`). -/
@[expose] def bveFlushArrs : List ArrayFieldTag :=
  densePropArrs ++ [.q_stamp, .score, .work_stk1, .sim_sig, .scratch_buf]

/-- Exact `12`-array transitive footprint of `kissat_bve_weaken_clauses`. -/
@[expose] def bveWeakenArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .arena, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1,
   .sim_sig, .extend_stk, .scratch_buf]

/-- Exact `11`-array transitive footprint of `kissat_bve_weaken_unit`. -/
@[expose] def bveWeakenUnitArrs : List ArrayFieldTag :=
  [.values, .flags, .arena, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig,
   .extend_stk, .scratch_buf]

/-- Exact `25`-array transitive footprint of `kissat_bve_commit_resolvents`
(`Dense.denseUnitArrs` + `tmp_lits`, `wsort`, `glue_used`, `work_stk1`, `sim_sig`, `scratch_buf`,
`q_prev`, `q_next`). -/
@[expose] def bveCommitArrs : List ArrayFieldTag :=
  denseUnitArrs ++
    [.tmp_lits, .wsort, .glue_used, .work_stk1, .sim_sig, .scratch_buf, .q_prev, .q_next]

/-- Exact `28`-array transitive footprint of `kissat_eliminate_variable`
(`Dense.denseUnitArrs` + `lit_mark`, `tmp_lits`, `wsort`, `scratch_buf`, `extend_stk`, `q_prev`,
`q_next`, `tarjan_mark`, `glue_used`, `work_stk1`, `sim_sig`). Frames out `work_stk2`, `min_clr`,
`red_refs`, `last_learned`, `delayed`, and all non-BVE arrays. -/
@[expose] def elimVarArrs : List ArrayFieldTag :=
  denseUnitArrs ++
    [.lit_mark, .tmp_lits, .wsort, .scratch_buf, .extend_stk, .q_prev, .q_next,
     .tarjan_mark, .glue_used, .work_stk1, .sim_sig]

/-- Exact `32`-array transitive footprint of `kissat_eliminate_variables`
(`elimVarArrs` + `red_refs`, `min_clr`, `work_stk2`, `last_learned`). -/
@[expose] def elimVarsArrs : List ArrayFieldTag :=
  elimVarArrs ++ [.red_refs, .min_clr, .work_stk2, .last_learned]

/-- Exact `33`-array transitive footprint of `kissat_eliminate`
(`elimVarsArrs` + `delayed`, paired with `M6HdrExt`). -/
@[expose] def eliminateArrs : List ArrayFieldTag :=
  elimVarsArrs ++ [.delayed]

theorem bveCollectArrs_length : bveCollectArrs.length = 10 := by decide
theorem bveCollectArrs_nodup : bveCollectArrs.Nodup := by decide
theorem bveResolvePairArrs_length : bveResolvePairArrs.length = 12 := by decide
theorem bveResolvePairArrs_nodup : bveResolvePairArrs.Nodup := by decide
theorem bveFlushArrs_length : bveFlushArrs.length = 15 := by decide
theorem bveFlushArrs_nodup : bveFlushArrs.Nodup := by decide
theorem bveWeakenArrs_length : bveWeakenArrs.length = 12 := by decide
theorem bveWeakenArrs_nodup : bveWeakenArrs.Nodup := by decide
theorem bveWeakenUnitArrs_length : bveWeakenUnitArrs.length = 11 := by decide
theorem bveWeakenUnitArrs_nodup : bveWeakenUnitArrs.Nodup := by decide
theorem bveCommitArrs_length : bveCommitArrs.length = 25 := by decide
theorem bveCommitArrs_nodup : bveCommitArrs.Nodup := by decide
theorem elimVarArrs_length : elimVarArrs.length = 28 := by decide
theorem elimVarArrs_nodup : elimVarArrs.Nodup := by decide
theorem elimVarsArrs_length : elimVarsArrs.length = 32 := by decide
theorem elimVarsArrs_nodup : elimVarsArrs.Nodup := by decide
theorem eliminateArrs_length : eliminateArrs.length = 33 := by decide
theorem eliminateArrs_nodup : eliminateArrs.Nodup := by decide

theorem bveCollectArrs_subset_elimVarArrs : bveCollectArrs ⊆ elimVarArrs := by decide
theorem bveResolvePairArrs_subset_elimVarArrs : bveResolvePairArrs ⊆ elimVarArrs := by decide
theorem bveFlushArrs_subset_elimVarArrs : bveFlushArrs ⊆ elimVarArrs := by decide
theorem bveWeakenArrs_subset_elimVarArrs : bveWeakenArrs ⊆ elimVarArrs := by decide
theorem bveWeakenUnitArrs_subset_elimVarArrs : bveWeakenUnitArrs ⊆ elimVarArrs := by decide
theorem bveCommitArrs_subset_elimVarArrs : bveCommitArrs ⊆ elimVarArrs := by decide
theorem defGatesArrs_subset_elimVarArrs : defGatesArrs ⊆ elimVarArrs := by decide
theorem defGatesM8Arrs_subset_elimVarArrs : defGatesM8Arrs ⊆ elimVarArrs := by decide
theorem denseUnitArrs_subset_elimVarArrs : denseUnitArrs ⊆ elimVarArrs := by decide
theorem elimVarArrs_subset_elimVarsArrs : elimVarArrs ⊆ elimVarsArrs := by decide
theorem forwardSubArrs_subset_elimVarsArrs : forwardSubArrs ⊆ elimVarsArrs := by decide
theorem collectDenseArrs_subset_elimVarsArrs : collectDenseArrs ⊆ elimVarsArrs := by decide
theorem elimVarsArrs_subset_eliminateArrs : elimVarsArrs ⊆ eliminateArrs := by decide
theorem enterDenseArrs_subset_eliminateArrs : enterDenseArrs ⊆ eliminateArrs := by decide
theorem resumeSparseArrs_subset_eliminateArrs : resumeSparseArrs ⊆ eliminateArrs := by decide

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

theorem bveWeakItemOk_of_entryOk {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (h : BveEntryOk F_cur cur_vars alen ar lit w) :
    BveWeakItemOk cur_vars alen ar w := by
  unfold BveEntryOk at h
  unfold BveWeakItemOk
  split at h <;> simp_all

theorem bveWeakItemOk_congr_refs {cur_vars alen : Nat} {ar ar' : List (BitVec 32)} {w : BitVec 32}
    (hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen)
    (h : BveWeakItemOk cur_vars alen ar w) :
    BveWeakItemOk cur_vars alen ar' w := by
  unfold BveWeakItemOk at h ⊢
  split at h <;> simp_all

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

/-- Small-footprint `5`-array bounds for `kissat_bve_collect_occurrences`. -/
structure BveCollectOk (h : FullHdr) (vals : List (BitVec 8))
    (ar wvec wstk scr : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  scr_len : scr.length = h.scratch_cap.toNat

/-- Small-footprint `4`-array bounds for `kissat_generate_resolvent_pair`. -/
structure BveResolvePairOk (h : FullHdr) (vals lm : List (BitVec 8))
    (tmp ar : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  lm_len : lm.length = 2 * h.max_vars.toNat
  tmp_len : tmp.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat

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

/-- Small-footprint `7`-array bounds for `kissat_elim_collect_neighbors`. -/
structure ElimCollectNbrsOk (h : FullHdr) (vals : List (BitVec 8))
    (fl ar wvec wstk mclr ws2 : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  mclr_len : mclr.length = h.max_vars.toNat
  ws2_len : ws2.length = 2 * h.max_vars.toNat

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

namespace BveWeakenFrame

theorem refl {h : FullHdr} (hel : h.extend_len.toNat ≤ h.extend_cap.toNat) :
    BveWeakenFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hel⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : BveWeakenFrame h₁ h₂) (h₂₃ : BveWeakenFrame h₂ h₃) :
    BveWeakenFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.wlen.trans h₁₂.wlen, h₂₃.trail_end.trans h₁₂.trail_end,
   h₂₃.propagated.trans h₁₂.propagated, h₂₃.cur_level.trans h₁₂.cur_level,
   h₂₃.dense_mode.trans h₁₂.dense_mode, h₂₃.fuel.trans h₁₂.fuel,
   h₂₃.inconsistent.trans h₁₂.inconsistent, h₂₃.oom.trans h₁₂.oom,
   h₂₃.tmp_len.trans h₁₂.tmp_len, h₂₃.min_clr_len.trans h₁₂.min_clr_len,
   h₂₃.delayed_len.trans h₁₂.delayed_len, h₂₃.d_cur.trans h₁₂.d_cur,
   h₂₃.d_val.trans h₁₂.d_val, h₂₃.extend_len_le⟩

end BveWeakenFrame

/-- Header frame for `kissat_bve_commit_resolvents`: preserves `DenseHdrFrame`, `fuel`,
`dense_mode`, `cur_level = 0#64`, and non-decreasing `arena_len`. -/
structure BveCommitFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  fuel : h'.fuel = h.fuel
  dense_mode : h'.dense_mode = h.dense_mode
  cur_level_zero : h'.cur_level = 0#64
  arena_len_le : h.arena_len.toNat ≤ h'.arena_len.toNat

namespace BveCommitFrame

theorem refl {h : FullHdr} (hl0 : h.cur_level = 0#64) : BveCommitFrame h h :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, hl0, Nat.le_refl _⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : BveCommitFrame h₁ h₂) (h₂₃ : BveCommitFrame h₂ h₃) :
    BveCommitFrame h₁ h₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.fuel.trans h₁₂.fuel, h₂₃.dense_mode.trans h₁₂.dense_mode,
   h₂₃.cur_level_zero, Nat.le_trans h₁₂.arena_len_le h₂₃.arena_len_le⟩

end BveCommitFrame

/-- Header frame for `kissat_bve_flush_units_while_connected`: preserves Option D `cfg`,
`cur_vars`, `arena_len`, `min_clr_len`, `delayed_len`, `extend_len`, `tmp_len`, `d`, `fuel`,
`dense_mode`, and `cur_level = 0#64`. -/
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

/-- Header frame for `kissat_eliminate_variable` and `kissat_eliminate_variables`: preserves
Option D `cfg`, `cur_vars`, `min_clr_len`, `delayed_len`, `d`, `dense_mode`, `cur_level = 0#64`,
non-increasing `fuel`, and bounded `extend_len` / `tmp_len`. -/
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

namespace ElimVarFrame

theorem refl {h : FullHdr} (hel : h.extend_len.toNat ≤ h.extend_cap.toNat)
    (htl : h.tmp_len.toNat ≤ h.max_vars.toNat) (hl0 : h.cur_level = 0#64) :
    ElimVarFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hel, htl, Nat.le_refl _, rfl, hl0⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : ElimVarFrame h₁ h₂) (h₂₃ : ElimVarFrame h₂ h₃) :
    ElimVarFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars,
   h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.delayed_len.trans h₁₂.delayed_len,
   h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val,
   h₂₃.extend_len_le, h₂₃.tmp_len_le, Nat.le_trans h₂₃.fuel_le h₁₂.fuel_le,
   h₂₃.dense_mode.trans h₁₂.dense_mode, h₂₃.cur_level_zero⟩

end ElimVarFrame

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
