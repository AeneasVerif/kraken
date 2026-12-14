/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared Learn Invariants, Footprints & Frame Helpers (`Spec.Learn.Base`)

Pure domain definitions, `Spec.ArrSet` footprint bundles, Option D `FullHdr.CfgEq` frame helpers,
eager-subsumption arena-transition relation, OTFS / cut-OTFS / sparse CDCL witness invariants, and
factored pre/post packages for the `4` C0 functions in `Learn` (small-footprint, zero `: Spec`
contracts, zero `Proof.*` / `Src.*` / `FullMem` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Learn

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-! ## 1. Pure Helpers for `kissat_determine_new_level` -/

/-- Pure chronological / non-chronological backtrack target level computed by
`kissat_determine_new_level(h, jump)`. -/
@[expose] def detNewLevel (curLevel chronoLevels jump : BitVec 64) : BitVec 64 :=
  if curLevel = 0#64 then 0#64
  else
    let back := curLevel - 1#64
    if back ≤ jump then jump
    else if chronoLevels < back - jump then back
    else jump

theorem detNewLevel_zero (chronoLevels jump : BitVec 64) :
    detNewLevel 0#64 chronoLevels jump = 0#64 := rfl

theorem detNewLevel_bounds {curLevel chronoLevels jump : BitVec 64}
    (hpos : 0 < curLevel.toNat) (hlt : jump.toNat < curLevel.toNat) :
    jump.toNat ≤ (detNewLevel curLevel chronoLevels jump).toNat ∧
    (detNewLevel curLevel chronoLevels jump).toNat < curLevel.toNat := by
  have hne : curLevel ≠ 0#64 := fun h => by subst h; simp at hpos
  have hback : (curLevel - 1#64).toNat = curLevel.toNat - 1 := by
    have := curLevel.isLt; bv_omega
  unfold detNewLevel
  simp only [hne, ↓reduceIte]
  split
  · exact ⟨Nat.le_refl _, hlt⟩
  · split
    · rw [hback]; omega
    · exact ⟨Nat.le_refl _, hlt⟩

/-! ## 2. Narrow `7`-Array Helpers for `kissat_eagerly_subsume_last_learned` -/

/-- Exact `FullHdr` update performed by `kissat_eagerly_subsume_last_learned`: modifies only
`arena_garbage`, `num_redundant`, and `eager_sub_cnt` (preserving `FullHdr.cfg` by `rfl`). -/
@[expose] noncomputable def eagerSubsumeHdr (h : FullHdr)
    (ag nr es : BitVec 64) : FullHdr :=
  ((h.set_arena_garbage ag).set_num_redundant nr).set_eager_sub_cnt es

theorem eagerSubsumeHdr_cfgEq (h : FullHdr) (ag nr es : BitVec 64) :
    h.CfgEq (eagerSubsumeHdr h ag nr es) := rfl

/-- All literal marks `lit_mark[0 ..< 2 * h.max_vars)` are cleared to `0#8`. -/
@[expose] def LitMarkZero (h : FullHdr) (lm : List (BitVec 8)) : Prop :=
  ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 = 0#8

/-- Structural (`F_cur`-free) arena well-formedness required by
`kissat_eagerly_subsume_last_learned`. -/
structure ArenaStructInv (h : FullHdr) (ar : List (BitVec 32)) : Prop where
  len_ok : h.arena_len.toNat = 0 ∨ 3 ≤ h.arena_len.toNat
  refs_wf : ∀ r ∈ arenaClauseRefs h ar,
    r + 3 ≤ h.arena_len.toNat ∧ 3 ≤ arenaClauseSize ar r ∧
    r + 3 + arenaClauseSize ar r ≤ arenaNextOff ar h.arena_len.toNat r ∧
    arenaNextOff ar h.arena_len.toNat r ≤ h.arena_len.toNat ∧
    (arenaNextOff ar h.arena_len.toNat r = h.arena_len.toNat ∨
      arenaNextOff ar h.arena_len.toNat r + 3 ≤ h.arena_len.toNat)
  shrk_term : ∀ r ∈ arenaClauseRefs h ar,
    (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 →
    ∃ t, r + 3 + arenaClauseSize ar r ≤ t ∧ t < h.arena_len.toNat ∧
      ar[t]? = some 0xFFFFFFFF#32
  lits_lt : ∀ r ∈ arenaClauseRefs h ar, arenaClauseGarb ar r = false →
    ∀ l ∈ arenaClauseLits ar r, l < 2 * h.cur_vars.toNat

theorem ArenaClausesInv.toStruct {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur h ar) : ArenaStructInv h ar :=
  ⟨ha.len_ok, ha.refs_wf, ha.shrk_term, ha.lits_lt⟩

/-- Minimal `7`-array spatial footprint of `kissat_eagerly_subsume_last_learned`. -/
abbrev EagerSubsumeMem (hp : BitVec 64) (h : FullHdr)
    (lm vals : List (BitVec 8)) (tmp ar ll lvl rsns : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.tmp_lits tmp ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.last_learned ll ⋆
    array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.reason rsns

/-- Precondition package for `kissat_eagerly_subsume_last_learned(h, new_ref)` over its exact
`7`-array footprint. -/
structure EagerSubsumePre (h : FullHdr) (new_ref : BitVec 64)
    (lm vals : List (BitVec 8)) (tmp ar ll lvl rsns : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  lm_len : lm.length = 2 * h.max_vars.toNat
  tmp_len_arr : tmp.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  ll_len : ll.length = 16
  vals_len : vals.length = 2 * h.max_vars.toNat
  lvl_len : lvl.length = h.max_vars.toNat
  rsns_len : rsns.length = h.max_vars.toNat
  lm_zero : LitMarkZero h lm
  tmp_lits_lt : ∀ k < h.tmp_len.toNat, (tmp[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat
  arena_struct : ArenaStructInv h ar
  last_learned_wf : LastLearnedWf h ar ll
  new_ref_ok : new_ref.toNat < 0x80000000 → new_ref.toNat ∈ arenaClauseRefs h ar

/-- Pure arena-transition relation for `kissat_eagerly_subsume_last_learned`: preserves clause
offsets, `PH_SHRK` layout, sizes, literals, and active positive-level reason clauses while only
monotonically setting `PH_GARB`. -/
structure EagerSubsumeArenaRel (h : FullHdr) (vals : List (BitVec 8))
    (lvl rsns ar ar' : List (BitVec 32)) : Prop where
  ar_len : ar'.length = ar.length
  refs_eq : arenaClauseRefs h ar' = arenaClauseRefs h ar
  shrk_eq : ∀ r ∈ arenaClauseRefs h ar,
    (arenaHdr ar' r &&& 0x00800000#32) = (arenaHdr ar r &&& 0x00800000#32)
  next_eq : ∀ r ∈ arenaClauseRefs h ar,
    arenaNextOff ar' h.arena_len.toNat r = arenaNextOff ar h.arena_len.toNat r
  srch_eq : ∀ r ∈ arenaClauseRefs h ar, ar'[r + 1]? = ar[r + 1]?
  size_eq : ∀ r ∈ arenaClauseRefs h ar,
    arenaClauseSize ar' r = arenaClauseSize ar r
  lits_eq : ∀ r ∈ arenaClauseRefs h ar,
    arenaClauseLits ar' r = arenaClauseLits ar r
  shrk_term_pres : ∀ t < h.arena_len.toNat,
    ar[t]? = some 0xFFFFFFFF#32 → ar'[t]? = some 0xFFFFFFFF#32
  garb_mono : ∀ r ∈ arenaClauseRefs h ar,
    arenaClauseGarb ar' r = false → arenaClauseGarb ar r = false
  active_rsn_live : ∀ r ∈ arenaClauseRefs h ar,
    arenaClauseGarb ar r = false →
    (∃ l ∈ arenaClauseLits ar r,
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 1#8 ∧
      0 < (lvl[l / 2]?.getD 0#32).toNat ∧
      (rsns[l / 2]?.getD 0xFFFFFFFF#32).toNat = r) →
    arenaClauseGarb ar' r = false

namespace EagerSubsumeArenaRel

theorem refl (h : FullHdr) (vals : List (BitVec 8)) (lvl rsns ar : List (BitVec 32)) :
    EagerSubsumeArenaRel h vals lvl rsns ar ar :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ ht => ht, fun _ _ hg => hg, fun _ _ hg _ => hg⟩

theorem trans {h : FullHdr} {vals : List (BitVec 8)} {lvl rsns a1 a2 a3 : List (BitVec 32)}
    (h12 : EagerSubsumeArenaRel h vals lvl rsns a1 a2)
    (h23 : EagerSubsumeArenaRel h vals lvl rsns a2 a3) :
    EagerSubsumeArenaRel h vals lvl rsns a1 a3 where
  ar_len := h23.ar_len.trans h12.ar_len
  refs_eq := h23.refs_eq.trans h12.refs_eq
  shrk_eq r hr := (h23.shrk_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.shrk_eq r hr)
  next_eq r hr := (h23.next_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.next_eq r hr)
  srch_eq r hr := (h23.srch_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.srch_eq r hr)
  size_eq r hr := (h23.size_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.size_eq r hr)
  lits_eq r hr := (h23.lits_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.lits_eq r hr)
  shrk_term_pres t ht hEq := h23.shrk_term_pres t ht (h12.shrk_term_pres t ht hEq)
  garb_mono r hr hg := h12.garb_mono r hr (h23.garb_mono r (h12.refs_eq.symm ▸ hr) hg)
  active_rsn_live r hr hg hex :=
    h23.active_rsn_live r (h12.refs_eq.symm ▸ hr) (h12.active_rsn_live r hr hg hex)
      (h12.lits_eq r hr ▸ hex)

theorem preserve_arenaClausesInv {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns ar ar' : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur h ar) (hr : EagerSubsumeArenaRel h vals lvl rsns ar ar') :
    ArenaClausesInv F_cur h ar' where
  len_ok := ha.len_ok
  refs_wf r hrm := by
    rw [hr.refs_eq] at hrm
    rw [hr.size_eq r hrm, hr.next_eq r hrm]
    exact ha.refs_wf r hrm
  shrk_term r hrm hsh := by
    rw [hr.refs_eq] at hrm
    rw [hr.shrk_eq r hrm] at hsh
    obtain ⟨t, ht1, ht2, ht3⟩ := ha.shrk_term r hrm hsh
    exact ⟨t, hr.size_eq r hrm ▸ ht1, ht2, hr.shrk_term_pres t ht2 ht3⟩
  lits_lt r hrm hng := by
    rw [hr.refs_eq] at hrm
    rw [hr.lits_eq r hrm]
    exact ha.lits_lt r hrm (hr.garb_mono r hrm hng)
  entails r hrm hng := by
    rw [hr.refs_eq] at hrm
    rw [hr.lits_eq r hrm]
    exact ha.entails r hrm (hr.garb_mono r hrm hng)

theorem preserve_arenaVarsNodup {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns ar ar' : List (BitVec 32)}
    (hnd : ArenaVarsNodup h ar) (hr : EagerSubsumeArenaRel h vals lvl rsns ar ar') :
    ArenaVarsNodup h ar' := by
  intro r hrm hng
  rw [hr.refs_eq] at hrm
  rw [hr.lits_eq r hrm]
  exact hnd r hrm (hr.garb_mono r hrm hng)

end EagerSubsumeArenaRel

/-! ## 3. Wide `ArrSet` Footprints (`oneLitArrays` / `learnClauseArrays`) -/

/-- Exact `20`-array transitive footprint of `kissat_one_literal_on_conflict_level`
(`Backtrack.{backtrack_after_conflict,assign_at_level}` + `Watch.{defrag,push,unwatch}` +
arena/level/reason). -/
@[expose] def oneLitArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec, .arena,
   .watch_stk, .phases, .phases_target, .phases_best, .heap, .pos, .q_prev, .q_next, .q_stamp,
   .wsort, .score]

/-- Exact `32`-array transitive footprint of `kissat_learn_clause`
(`reduceArrays` + `.lit_mark`, `.tmp_lits`). -/
@[expose] def learnClauseArrays : List ArrayFieldTag :=
  reduceArrays ++ [.lit_mark, .tmp_lits]

theorem oneLitArrays_length : oneLitArrays.length = 20 := by decide
theorem oneLitArrays_nodup : oneLitArrays.Nodup := by decide
theorem learnClauseArrays_length : learnClauseArrays.length = 32 := by decide
theorem learnClauseArrays_nodup : learnClauseArrays.Nodup := by decide
theorem oneLitArrays_subset_reducePurge : oneLitArrays ⊆ reducePurgeArrays := by decide
theorem reduceArrays_subset_learnClause : reduceArrays ⊆ learnClauseArrays := by decide

/-- Spatial footprint of `kissat_one_literal_on_conflict_level`: `FullHdr` and the `18` arrays
in `oneLitArrays` (no `M6HdrExt`). -/
abbrev OneLitMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h oneLitArrays vs

/-- Spatial footprint of `kissat_learn_clause`: `FullHdr`, `2,304`-byte `M6HdrExt` prefix, and
the `31` arrays in `learnClauseArrays`. -/
abbrev LearnClauseMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h learnClauseArrays vs

/-! ## 4. Small-Footprint Lengths & OTFS / Cut / Sparse Witness Invariants -/

/-- Capacity and array-length bounds for the `20` arrays owned by
`kissat_one_literal_on_conflict_level`. -/
structure OneLitLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  frame_trail_len : vs.frame_trail.length = h.max_vars.toNat + 1
  watch_vec_len : vs.watch_vec.length = 4 * h.max_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat
  watch_stk_len : vs.watch_stk.length = h.wcap.toNat
  phases_len : vs.phases.length = h.max_vars.toNat
  phases_target_len : vs.phases_target.length = h.max_vars.toNat
  phases_best_len : vs.phases_best.length = h.max_vars.toNat
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat
  q_prev_len : vs.q_prev.length = h.max_vars.toNat
  q_next_len : vs.q_next.length = h.max_vars.toNat

/-- Capacity and array-length bounds for all `31` arrays owned by `kissat_learn_clause`
(extends `ReduceLengthsOk` with `tmp_len_le`, `lit_mark_len`, `tmp_lits_len`). -/
structure LearnClauseLengthsOk (h : FullHdr) (vs : ArrVals) : Prop extends
    ReduceLengthsOk h vs where
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  lit_mark_len : vs.lit_mark.length = 2 * h.max_vars.toNat
  tmp_lits_len : vs.tmp_lits.length = h.max_vars.toNat

/-- Witnessed OTFS-relaxed sparse-mode CDCL invariant depending ONLY on `FullHdr` and the `9`
core arrays inside `oneLitArrays` (`reason_inv`/`reason_lit_mem` hold strictly below
`cur_level`; omits `last_learned` and `frame_dec`). -/
structure LearnOtfsCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  dense_zero : h.dense_mode = 0#64
  arena : ArenaClausesInv F_cur h vs.arena
  arena_nodup : ArenaVarsNodup h vs.arena
  watches : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk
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
  reason_inv_below : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat → rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = p ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat
  reason_lit_mem_below : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat →
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs.arena rsn.toNat

/-- Cut-strengthened OTFS sparse invariant over `oneLitArrays`: `reason_inv`/`reason_lit_mem`
also hold on `[0 ..< cut)`. -/
structure LearnCutCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop extends LearnOtfsCoreInvW F0 F_cur h vs where
  cut_le : cut ≤ h.trail_end.toNat
  reason_inv_cut : ∀ idx < cut,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = p ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat
  reason_lit_mem_cut : ∀ idx < cut,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs.arena rsn.toNat

/-- Full sparse-mode core invariant over `oneLitArrays` (omits `last_learned` and `frame_dec`). -/
structure LearnSparseCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop extends LearnOtfsCoreInvW F0 F_cur h vs where
  reason_inv : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = p ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat
  reason_lit_mem : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs.arena rsn.toNat

theorem LearnSparseCoreInvW.toReduce {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hc : LearnSparseCoreInvW F0 F_cur h vs) (hll : LastLearnedWf h vs.arena vs.last_learned) :
    ReduceSparseCoreInvW F0 F_cur h vs :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.arena_nodup, hc.watches, hll,
   hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain, hc.vals_neg_iff,
   hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
   hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
   hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt,
   hc.reason_inv, hc.reason_lit_mem⟩

theorem ReduceSparseCoreInvW.toLearnSparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs) :
    LearnSparseCoreInvW F0 F_cur h vs :=
  { ext_sound := hc.ext_sound
    inconsistent_sound := hc.inconsistent_sound
    dense_zero := hc.dense_zero
    arena := hc.arena
    arena_nodup := hc.arena_nodup
    watches := hc.watches
    cur_level_le := hc.cur_level_le
    trail_lits_lt := hc.trail_lits_lt
    trail_vars_nodup := hc.trail_vars_nodup
    vals_domain := hc.vals_domain
    vals_neg_iff := hc.vals_neg_iff
    trail_vals_true := hc.trail_vals_true
    vals_pos_on_trail := hc.vals_pos_on_trail
    vals_lvl_le := hc.vals_lvl_le
    dec_earliest := hc.dec_earliest
    levels_inhabited := hc.levels_inhabited
    vals_level0_sound := hc.vals_level0_sound
    trail_pos_inv := hc.trail_pos_inv
    vals_level0_rsn_none := hc.vals_level0_rsn_none
    frame_trail_lt := hc.frame_trail_lt
    frame_trail_mono := hc.frame_trail_mono
    frame_trail_before_lt := hc.frame_trail_before_lt
    reason_inv_below := fun idx hi _ hne => hc.reason_inv idx hi hne
    reason_lit_mem_below := fun idx hi _ hne hlg => hc.reason_lit_mem idx hi hne hlg
    reason_inv := hc.reason_inv
    reason_lit_mem := hc.reason_lit_mem }

/-! ## 5. Conflict Witness & Factored Pre / Post Packages -/

/-- Explicit-witness conflict predicate over `(h, vs)` (`values`, `arena`). -/
@[expose] def LearnConflictOkW (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) : Prop :=
  (h.confl_type = 1#64 ∧
    h.confl_lit0.toNat < 2 * h.cur_vars.toNat ∧
    h.confl_lit1.toNat < 2 * h.cur_vars.toNat ∧
    vs.values[h.confl_lit0.toNat]?.getD 0#8 = 0xFF#8 ∧
    vs.values[h.confl_lit1.toNat]?.getD 0#8 = 0xFF#8 ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [h.confl_lit0.toNat, h.confl_lit1.toNat])) ∨
  (h.confl_type = 2#64 ∧
    h.confl_ref.toNat ∈ arenaClauseRefs h vs.arena ∧
    arenaClauseGarb vs.arena h.confl_ref.toNat = false ∧
    ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)

/-- Conflict witness whose current-level literals all have trail position `< cut`. -/
@[expose] def LearnConflictOkCut (F_cur : List (List Nat)) (cut : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop :=
  LearnConflictOkW F_cur h vs ∧
  (if h.confl_type = 1#64 then
    ((vs.level[h.confl_lit0.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat = h.confl_lit0.toNat ^^^ 1) ∧
    ((vs.level[h.confl_lit1.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat = h.confl_lit1.toNat ^^^ 1)
   else
    ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat,
      (vs.level[l / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1)

/-- Postcondition package for `kissat_one_literal_on_conflict_level` over `oneLitArrays`
(`work_stk1`/`work_stk2`/`mark`/`lit_mark`/`last_learned`/`frame_dec` sit untouched in `R`). -/
structure OneLitConflPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  lengths : OneLitLengthsOk h' vs'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  arena_len_eq : h'.arena_len = h.arena_len
  fuel_eq : h'.fuel = h.fuel
  probing_eq : h'.probing = h.probing
  tmp_len_eq : h'.tmp_len = h.tmp_len
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  extend_len_eq : h'.extend_len = h.extend_len
  cur_level_le : h'.cur_level.toNat ≤ h.cur_level.toNat
  arena_refs_eq : arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena
  first_reducible_eq : h'.first_reducible = h.first_reducible
  on_20 : r = 20#64 → F0.Unsat ∧ LearnOtfsCoreInvW F0 F_cur h' vs' ∧
    h'.dense_mode = h.dense_mode
  on_1 : r = 1#64 → LearnSparseCoreInvW F0 F_cur h' vs' ∧
    h'.cur_level.toNat < h.cur_level.toNat
  on_2 : r = 2#64 → LearnOtfsCoreInvW F0 F_cur h' vs'
  on_0 : r = 0#64 → ∃ cut' ≤ h'.trail_end.toNat,
    LearnCutCoreInvW F0 F_cur cut' h' vs' ∧ 0 < h'.cur_level.toNat ∧
    LearnConflictOkCut F_cur cut' h' vs' ∧
    (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs')

/-- Complete witnessed OTFS invariant for `kissat_learn_clause` over `learnClauseArrays` + M6. -/
structure LearnClauseOtfsInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : LearnClauseLengthsOk h vs
  core : LearnOtfsCoreInvW F0 F_cur h vs
  last_learned : LastLearnedWf h vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h vs.arena
  frame_dec_ok : FrameDecOk h vs.frame_dec
  lit_mark_zero : LitMarkZero h vs.lit_mark

/-- Complete witnessed sparse invariant for `kissat_learn_clause` over `learnClauseArrays` + M6
(projects directly to `Spec.Reduce.ReduceInvW`). -/
structure LearnClauseSparseInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : LearnClauseLengthsOk h vs
  core : ReduceSparseCoreInvW F0 F_cur h vs
  first_red_ok : FirstReducibleOk h vs.arena
  frame_dec_ok : FrameDecOk h vs.frame_dec
  lit_mark_zero : LitMarkZero h vs.lit_mark

theorem LearnClauseSparseInvW.toReduceInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs) :
    ReduceInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths.toReduceLengthsOk, hi.core, hi.frame_dec_ok, hi.first_red_ok⟩

/-- Precondition package for `kissat_learn_clause` (`7` fields). -/
structure LearnClausePre (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  otfs_inv : LearnClauseOtfsInvW F0 F_cur hp h ext vs
  level_pos : 0 < h.cur_level.toNat
  tmp_len_bounds : 1 ≤ h.tmp_len.toNat ∧ h.tmp_len.toNat ≤ h.cur_vars.toNat
  vars_nodup : ((vs.tmp_lits.take h.tmp_len.toNat).map fun x => x.toNat / 2).Nodup
  lits_falsified : ∀ k < h.tmp_len.toNat,
    let l := (vs.tmp_lits[k]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8
  tail_levels : ∀ k, 1 ≤ k → k < h.tmp_len.toNat →
    let lv := (vs.level[(vs.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
    0 < lv ∧ lv < h.cur_level.toNat
  entails : (cnfOfClauses F_cur).EntailsClause
    (cnfClause ((vs.tmp_lits.take h.tmp_len.toNat).map BitVec.toNat))

/-- Postcondition package for `kissat_learn_clause` over `learnClauseArrays` + M6 (`mark` sits
untouched in `R`). -/
structure LearnClausePost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  work_stk1_eq : vs'.work_stk1 = vs.work_stk1
  work_stk2_eq : vs'.work_stk2 = vs.work_stk2
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  on_20 : r = 20#64 → F0.Unsat ∧ LearnClauseSparseInvW F0 F_cur hp h' ext' vs' ∧
    h'.cur_level.toNat < h.cur_level.toNat
  on_0 : r = 0#64 → LearnClauseSparseInvW F0 F_cur hp h' ext' vs'
  on_1 : r = 1#64 → LearnClauseSparseInvW F0 F_cur hp h' ext' vs' ∧
    h'.cur_level.toNat < h.cur_level.toNat

theorem LearnClausePost.sparseInvW {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h' : FullHdr} {ext' : List (BitVec 64)} {vs vs' : ArrVals} {r : BitVec 64}
    (hpst : LearnClausePost F0 F_cur hp h h' ext' vs vs' r) :
    LearnClauseSparseInvW F0 F_cur hp h' ext' vs' := by
  rcases hpst.ret_cases with rfl | rfl | rfl
  · exact hpst.on_0 rfl
  · exact (hpst.on_1 rfl).1
  · exact (hpst.on_20 rfl).2.1

end LeanQbe.T.Examples.Kissat.Spec.Learn
