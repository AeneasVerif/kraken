/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared Analyze Invariants, Footprints & Frame Helpers (`Spec.Analyze.Base`)

Pure domain definitions, `Spec.ArrSet` footprint bundles, Option D `FullHdr.CfgEq` /
`CoreHdrExceptMcl` frame helpers, M6 W2a non-interference predicates, and factored pre/post
packages for the `5` C0 functions in `Analyze` (small-footprint, zero `: Spec` contracts,
zero `Proof.*` / `Src.*` / `FullMem` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Analyze

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. Variable-Mark Predicate & M6 W2a Frame Relations -/

/-- All variable marks `mark[0 ..< h.max_vars)` are cleared to `0#8`. -/
@[expose] def MrkZero (h : FullHdr) (mrk : List (BitVec 8)) : Prop :=
  ∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8

/-- Initialized `M6HdrExt` invariant: length `288` and word `0` equals `m6Magic`. -/
@[expose] def M6ExtInitOk (ext : List (BitVec 64)) : Prop :=
  ext.length = 288 ∧ ext[0]? = some m6Magic

/-- Decision-rate non-interference inside `M6HdrExt`: words `1..7` untouched. -/
@[expose] def M6ExtW2bPres (ext ext' : List (BitVec 64)) : Prop :=
  ∀ k, 1 ≤ k → k < 8 → ext'[k]? = ext[k]?

/-- Combined M6 W2a extension frame relation (`M6ExtInitOk` + words `1..7` preserved). -/
@[expose] def M6ExtW2aRel (ext ext' : List (BitVec 64)) : Prop :=
  M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext'

theorem M6ExtW2aRel.refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

theorem M6ExtW2aRel.trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : M6ExtW2aRel e1 e2) (h23 : M6ExtW2aRel e2 e3) : M6ExtW2aRel e1 e3 := by
  intro hi
  obtain ⟨hi2, hp12⟩ := h12 hi
  obtain ⟨hi3, hp23⟩ := h23 hi2
  exact ⟨hi3, fun k h1 h8 => (hp23 k h1 h8).trans (hp12 k h1 h8)⟩

/-! ## 2. Option D Core-Header Frame (`CoreHdrExceptMcl`) & Exact `analyzeReasonsHdr` -/

/-- Projection of the `28` core scalar words of `FullHdr` excluding `min_clr_len`.
Preserved definitionally (`rfl`) under `set_min_clr_len` and every scratch-scalar setter. -/
structure CoreHdrExceptMcl where
  d_cur : BitVec 64
  d_val : BitVec 64
  cur_vars : BitVec 64
  unassigned : BitVec 64
  arena_len : BitVec 64
  wlen : BitVec 64
  wusable : BitVec 64
  arena_garbage : BitVec 64
  first_reducible : BitVec 64
  num_irred : BitVec 64
  num_redundant : BitVec 64
  num_binary : BitVec 64
  unflushed : BitVec 64
  probing : BitVec 64
  trail_end : BitVec 64
  propagated : BitVec 64
  cur_level : BitVec 64
  fuel : BitVec 64
  confl_ref : BitVec 64
  confl_type : BitVec 64
  confl_lit0 : BitVec 64
  confl_lit1 : BitVec 64
  tmp_cnt : BitVec 64
  tmp_len : BitVec 64
  min_clr_full : BitVec 64
  oom : BitVec 64
  dense_mode : BitVec 64
  inconsistent : BitVec 64

/-- Reducible view of all `28` core scalar words of `FullHdr` except `min_clr_len`. -/
@[expose, reducible] def coreHdrExceptMcl (h : FullHdr) : CoreHdrExceptMcl :=
  ⟨h.d.cur, h.d.val, h.cur_vars, h.unassigned, h.arena_len, h.wlen, h.wusable, h.arena_garbage,
   h.first_reducible, h.num_irred, h.num_redundant, h.num_binary, h.unflushed, h.probing,
   h.trail_end, h.propagated, h.cur_level, h.fuel, h.confl_ref, h.confl_type, h.confl_lit0,
   h.confl_lit1, h.tmp_cnt, h.tmp_len, h.min_clr_full, h.oom, h.dense_mode, h.inconsistent⟩

/-- Option D header frame preserved by `kissat_restore_bump_analyzed_mode`: `FullHdr.CfgEq`,
all `28` core scalars except `min_clr_len`, and `extend_len`. -/
structure RestoreBumpHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  core : coreHdrExceptMcl h' = coreHdrExceptMcl h
  extend_len : h'.extend_len = h.extend_len

namespace RestoreBumpHdrFrame

theorem refl (h : FullHdr) : RestoreBumpHdrFrame h h := ⟨rfl, rfl, rfl⟩

theorem trans {h1 h2 h3 : FullHdr}
    (h12 : RestoreBumpHdrFrame h1 h2) (h23 : RestoreBumpHdrFrame h2 h3) :
    RestoreBumpHdrFrame h1 h3 :=
  ⟨h12.cfg.trans h23.cfg, h23.core.trans h12.core, h23.extend_len.trans h12.extend_len⟩

end RestoreBumpHdrFrame

/-- Exact `FullHdr` update performed by `kissat_analyze_reason_side_literals`: modifies only
`min_clr_len` and `search_ticks` (preserving `FullHdr.cfg` and `coreHdrExceptMcl` by `rfl`). -/
@[expose] noncomputable def analyzeReasonsHdr (h : FullHdr)
    (mcl ticks : BitVec 64) : FullHdr :=
  (h.set_min_clr_len mcl).set_search_ticks ticks

theorem analyzeReasonsHdr_cfgEq (h : FullHdr) (mcl ticks : BitVec 64) :
    h.CfgEq (analyzeReasonsHdr h mcl ticks) := rfl

theorem analyzeReasonsHdr_coreExceptMcl (h : FullHdr) (mcl ticks : BitVec 64) :
    coreHdrExceptMcl (analyzeReasonsHdr h mcl ticks) = coreHdrExceptMcl h := rfl

/-! ## 3. Exact Transitive `ArrSet` Footprint Lists (`17`, `24`, `35` Arrays) -/

/-- Exact `17`-array transitive footprint of `kissat_restore_bump_analyzed_mode`
(`Bump.bump_analyzed` + `Deduce.reset_analyzed` + direct `mark`/`level`/`tmp_lits`/`work_stk1`). -/
@[expose] def restoreBumpArrays : List ArrayFieldTag :=
  [.values, .mark, .flags, .level, .reason, .tmp_lits, .repr, .arena, .heap, .pos,
   .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .score, .scratch_buf]

/-- Exact `24`-array transitive footprint of `kissat_analyze_failed_literal`
(`restoreBumpArrays` + `trail`, `trail_pos`, `frame_trail`, `frame_dec`, `phases`,
`phases_target`, `phases_best` via `Backtrack.{backtrack_after_conflict,assign_at_level}`). -/
@[expose] def failedLitArrays : List ArrayFieldTag :=
  restoreBumpArrays ++
    [.trail, .trail_pos, .frame_trail, .frame_dec, .phases, .phases_target, .phases_best]

/-- Exact `36`-array transitive footprint of `kissat_analyze_core` and `kissat_analyze`
(`learnClauseArrays` + `mark`, `min_clr`, `repr`, `shrink_stk`). -/
@[expose] def analyzeArrays : List ArrayFieldTag :=
  learnClauseArrays ++ [.mark, .min_clr, .repr, .shrink_stk]

theorem restoreBumpArrays_length : restoreBumpArrays.length = 17 := by decide
theorem restoreBumpArrays_nodup : restoreBumpArrays.Nodup := by decide
theorem failedLitArrays_length : failedLitArrays.length = 24 := by decide
theorem failedLitArrays_nodup : failedLitArrays.Nodup := by decide
theorem analyzeArrays_length : analyzeArrays.length = 36 := by decide
theorem analyzeArrays_nodup : analyzeArrays.Nodup := by decide
theorem restoreBumpArrays_subset_failedLit : restoreBumpArrays ⊆ failedLitArrays := by decide
theorem failedLitArrays_subset_analyze : failedLitArrays ⊆ analyzeArrays := by decide
theorem oneLitArrays_subset_analyze : oneLitArrays ⊆ analyzeArrays := by decide
theorem learnClauseArrays_subset_analyze : learnClauseArrays ⊆ analyzeArrays := by decide

/-! ## 4. Spatial Footprint Bundles -/

/-- Minimal `6`-array + `M6HdrExt` spatial footprint of `kissat_analyze_reason_side_literals`
(`mark` and `work_stk1` mutable; `level`, `reason`, `tmp_lits`, `arena` read-only). -/
abbrev AnalyzeReasonsMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (mrk : List (BitVec 8)) (lvl rsns tmp ar ws1 : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.reason rsns ⋆ array (t := i32) h.tmp_lits tmp ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1

/-- Spatial footprint of `kissat_restore_bump_analyzed_mode`: `FullHdr`, `2,304`-byte `M6HdrExt`,
and the `17` arrays in `restoreBumpArrays`. -/
abbrev RestoreBumpMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h restoreBumpArrays vs

/-- Spatial footprint of `kissat_analyze_failed_literal`: `FullHdr`, `2,304`-byte `M6HdrExt`,
and the `24` arrays in `failedLitArrays`. -/
abbrev FailedLitMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitArrays vs

/-- Spatial footprint of `kissat_analyze_core` and `kissat_analyze`: `FullHdr`, `2,304`-byte
`M6HdrExt`, and the `35` arrays in `analyzeArrays`. -/
abbrev AnalyzeMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeArrays vs

/-! ## 5. Small-Footprint Length Packages -/

/-- Capacity and array-length bounds for the `17` arrays owned by
`kissat_restore_bump_analyzed_mode`. -/
structure RestoreBumpLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  mark_len : vs.mark.length = h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  tmp_lits_len : vs.tmp_lits.length = h.max_vars.toNat
  repr_len : vs.repr.length = 2 * h.max_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  q_prev_len : vs.q_prev.length = h.max_vars.toNat
  q_next_len : vs.q_next.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  work_stk1_len : vs.work_stk1.length = 2 * h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat
  scratch_buf_len : vs.scratch_buf.length = h.scratch_cap.toNat

/-- Capacity and array-length bounds for the `24` arrays owned by
`kissat_analyze_failed_literal`. -/
structure FailedLitLengthsOk (h : FullHdr) (vs : ArrVals) : Prop extends
    RestoreBumpLengthsOk h vs where
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  frame_trail_len : vs.frame_trail.length = h.max_vars.toNat + 1
  frame_dec_len : vs.frame_dec.length = h.max_vars.toNat + 1
  phases_len : vs.phases.length = h.max_vars.toNat
  phases_target_len : vs.phases_target.length = h.max_vars.toNat
  phases_best_len : vs.phases_best.length = h.max_vars.toNat

/-- Capacity and array-length bounds for all `35` arrays owned by `kissat_analyze_core` and
`kissat_analyze`. -/
structure AnalyzeLengthsOk (h : FullHdr) (vs : ArrVals) : Prop extends
    LearnClauseLengthsOk h vs where
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mark_len : vs.mark.length = h.max_vars.toNat
  min_clr_len_arr : vs.min_clr.length = h.max_vars.toNat
  repr_len : vs.repr.length = 2 * h.max_vars.toNat
  shrink_stk_len : vs.shrink_stk.length = h.max_vars.toNat

theorem AnalyzeLengthsOk.toFailedLit {h : FullHdr} {vs : ArrVals}
    (hl : AnalyzeLengthsOk h vs) : FailedLitLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt
    arena_cap_lt := hl.arena_cap_lt
    scratch_cap_lt := hl.scratch_cap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le
    tmp_len_le := hl.tmp_len_le
    min_clr_len_le := hl.min_clr_len_le
    values_len := hl.values_len
    mark_len := hl.mark_len
    flags_len := hl.flags_len
    level_len := hl.level_len
    reason_len := hl.reason_len
    tmp_lits_len := hl.tmp_lits_len
    repr_len := hl.repr_len
    arena_len_arr := hl.arena_len_arr
    heap_len_arr := hl.heap_len_arr
    pos_len := hl.pos_len
    q_prev_len := hl.q_prev_len
    q_next_len := hl.q_next_len
    q_stamp_len := hl.q_stamp_len
    wsort_len := hl.wsort_len
    work_stk1_len := hl.work_stk1_len
    score_len := hl.score_len
    scratch_buf_len := hl.scratch_buf_len
    trail_end_le := hl.trail_end_le
    propagated_le := hl.propagated_le
    trail_len := hl.trail_len
    trail_pos_len := hl.trail_pos_len
    frame_trail_len := hl.frame_trail_len
    frame_dec_len := hl.frame_dec_len
    phases_len := hl.phases_len
    phases_target_len := hl.phases_target_len
    phases_best_len := hl.phases_best_len }

/-! ## 6. Watch-Free Trail/Arena Witness Invariants (`FailedLit*`) & Complete `Analyze*InvW` -/

/-- Watch-free OTFS trail/arena CDCL invariant depending ONLY on `FullHdr` and the `7` core arrays
inside `failedLitArrays` (`values`, `level`, `reason`, `trail`, `trail_pos`, `frame_trail`,
`arena`; omits `watch_vec`, `watch_stk`, `last_learned`, `lit_mark`). -/
structure FailedLitOtfsCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  dense_zero : h.dense_mode = 0#64
  arena : ArenaClausesInv F_cur h vs.arena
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

/-- Cut-strengthened watch-free trail/arena CDCL invariant over `failedLitArrays`. -/
structure FailedLitCutCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop extends FailedLitOtfsCoreInvW F0 F_cur h vs where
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

/-- Full watch-free sparse trail/arena CDCL invariant over `failedLitArrays`. -/
structure FailedLitSparseCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop extends FailedLitOtfsCoreInvW F0 F_cur h vs where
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

theorem FailedLitOtfsCoreInvW.toLearn {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hc : FailedLitOtfsCoreInvW F0 F_cur h vs)
    (hnd : ArenaVarsNodup h vs.arena)
    (hw : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk) :
    LearnOtfsCoreInvW F0 F_cur h vs :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hnd, hw, hc.cur_level_le,
   hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain, hc.vals_neg_iff, hc.trail_vals_true,
   hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest, hc.levels_inhabited, hc.vals_level0_sound,
   hc.trail_pos_inv, hc.vals_level0_rsn_none, hc.frame_trail_lt, hc.frame_trail_mono,
   hc.frame_trail_before_lt, hc.reason_inv_below, hc.reason_lit_mem_below⟩

theorem FailedLitSparseCoreInvW.toLearn {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hc : FailedLitSparseCoreInvW F0 F_cur h vs)
    (hnd : ArenaVarsNodup h vs.arena)
    (hw : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk) :
    LearnSparseCoreInvW F0 F_cur h vs :=
  ⟨hc.toFailedLitOtfsCoreInvW.toLearn hnd hw, hc.reason_inv, hc.reason_lit_mem⟩

theorem LearnCutCoreInvW.toFailedLit {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hc : LearnCutCoreInvW F0 F_cur cut h vs) :
    FailedLitCutCoreInvW F0 F_cur cut h vs :=
  ⟨⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.cur_level_le,
    hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain, hc.vals_neg_iff, hc.trail_vals_true,
    hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest, hc.levels_inhabited,
    hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none, hc.frame_trail_lt,
    hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv_below, hc.reason_lit_mem_below⟩,
   hc.cut_le, hc.reason_inv_cut, hc.reason_lit_mem_cut⟩

/-- Complete witnessed OTFS invariant for `kissat_analyze_core` / `kissat_analyze` over
`analyzeArrays` (`35` arrays) + `M6HdrExt`. -/
structure AnalyzeOtfsInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : AnalyzeLengthsOk h vs
  core : LearnOtfsCoreInvW F0 F_cur h vs
  last_learned : LastLearnedWf h vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h vs.arena
  frame_dec_ok : FrameDecOk h vs.frame_dec
  mrk_zero : MrkZero h vs.mark
  lit_mark_zero : LitMarkZero h vs.lit_mark

/-- Complete witnessed sparse invariant for `kissat_analyze_core` / `kissat_analyze` over
`analyzeArrays` (`35` arrays) + `M6HdrExt`. -/
structure AnalyzeSparseInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : AnalyzeLengthsOk h vs
  core : ReduceSparseCoreInvW F0 F_cur h vs
  first_red_ok : FirstReducibleOk h vs.arena
  frame_dec_ok : FrameDecOk h vs.frame_dec
  mrk_zero : MrkZero h vs.mark
  lit_mark_zero : LitMarkZero h vs.lit_mark

theorem AnalyzeOtfsInvW.toLearnClause {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeOtfsInvW F0 F_cur hp h ext vs) :
    LearnClauseOtfsInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths.toLearnClauseLengthsOk, hi.core, hi.last_learned, hi.first_red_ok,
   hi.frame_dec_ok, hi.lit_mark_zero⟩

theorem AnalyzeSparseInvW.toLearnClause {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeSparseInvW F0 F_cur hp h ext vs) :
    LearnClauseSparseInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths.toLearnClauseLengthsOk, hi.core, hi.first_red_ok, hi.frame_dec_ok,
   hi.lit_mark_zero⟩

theorem AnalyzeSparseInvW.toOtfs {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeSparseInvW F0 F_cur hp h ext vs) :
    AnalyzeOtfsInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths, (ReduceSparseCoreInvW.toLearnSparse hi.core).toLearnOtfsCoreInvW,
   hi.core.last_learned, hi.first_red_ok, hi.frame_dec_ok, hi.mrk_zero, hi.lit_mark_zero⟩

/-! ## 7. Factored Pre / Post Packages for All `5` Functions -/

/-- Precondition package for `kissat_analyze_failed_literal` over `failedLitArrays` + `M6HdrExt`. -/
structure FailedLitPre (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : FailedLitLengthsOk h vs
  core : FailedLitCutCoreInvW F0 F_cur cut h vs
  frame_dec_ok : FrameDecOk h vs.frame_dec
  mrk_zero : MrkZero h vs.mark
  level_pos : 0 < h.cur_level.toNat
  conflict_ok : LearnConflictOkCut F_cur cut h vs

/-- Postcondition package for `kissat_analyze_failed_literal` over `failedLitArrays` + `M6HdrExt`
(`watch_vec`/`watch_stk`/`lit_mark`/`last_learned`/`work_stk2` sit untouched in `R`). -/
structure FailedLitPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  m6 : M6Geom hp ext'
  ext_w2a : M6ExtW2aRel ext ext'
  lengths : FailedLitLengthsOk h' vs'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  arena_len_eq : h'.arena_len = h.arena_len
  wlen_eq : h'.wlen = h.wlen
  fuel_eq : h'.fuel = h.fuel
  probing_eq : h'.probing = h.probing
  dense_mode_eq : h'.dense_mode = h.dense_mode
  oom_eq : h'.oom = h.oom
  extend_len_eq : h'.extend_len = h.extend_len
  first_reducible_eq : h'.first_reducible = h.first_reducible
  arena_eq : vs'.arena = vs.arena
  frame_dec_eq : vs'.frame_dec = vs.frame_dec
  mrk_zero : MrkZero h' vs'.mark
  cur_level_le : h'.cur_level.toNat ≤ h.cur_level.toNat
  on_20 : r = 20#64 → F0.Unsat ∧ FailedLitOtfsCoreInvW F0 F_cur h' vs'
  on_0 : r = 0#64 → FailedLitOtfsCoreInvW F0 F_cur h' vs'
  on_1 : r = 1#64 → FailedLitSparseCoreInvW F0 F_cur h' vs' ∧
    h'.cur_level.toNat < h.cur_level.toNat

/-- Precondition package for `kissat_restore_bump_analyzed_mode` over `restoreBumpArrays` +
`M6HdrExt`. -/
structure RestoreBumpPre (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : RestoreBumpLengthsOk h vs
  mrk_zero : MrkZero h vs.mark

/-- Postcondition package for `kissat_restore_bump_analyzed_mode` over `restoreBumpArrays` +
`M6HdrExt` (`last_learned` and `work_stk2` sit untouched in `R`). -/
structure RestoreBumpPost (hp : BitVec 64) (h h' : FullHdr)
    (ext ext' : List (BitVec 64)) (vs vs' : ArrVals) : Prop where
  hdr : RestoreBumpHdrFrame h h'
  m6 : M6Geom hp ext'
  ext_w2a : M6ExtW2aRel ext ext'
  lengths : RestoreBumpLengthsOk h' vs'
  values_eq : vs'.values = vs.values
  flags_eq : vs'.flags = vs.flags
  level_eq : vs'.level = vs.level
  reason_eq : vs'.reason = vs.reason
  tmp_lits_eq : vs'.tmp_lits = vs.tmp_lits
  arena_eq : vs'.arena = vs.arena
  mrk_zero : MrkZero h' vs'.mark
  probing_zero : h.probing = 0#64 → h'.min_clr_len = 0#64
  probing_nz : h.probing ≠ 0#64 → h'.min_clr_len = h.min_clr_len

/-- Precondition package for `kissat_analyze_reason_side_literals` over its exact `6`-array +
`M6HdrExt` footprint. -/
structure AnalyzeReasonsPre (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (mrk : List (BitVec 8)) (lvl rsns tmp ar ws1 : List (BitVec 32)) : Prop where
  m6 : M6Geom hp ext
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mrk_len : mrk.length = h.max_vars.toNat
  lvl_len : lvl.length = h.max_vars.toNat
  rsns_len : rsns.length = h.max_vars.toNat
  tmp_len_arr : tmp.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat
  mrk_zero : MrkZero h mrk

/-- Postcondition package for `kissat_analyze_reason_side_literals` over its exact `6`-array +
`M6HdrExt` footprint. -/
structure AnalyzeReasonsPost (hp : BitVec 64) (h : FullHdr)
    (ext ext' : List (BitVec 64)) (mrk mrk' : List (BitVec 8))
    (ws1 ws1' : List (BitVec 32)) (mcl' : BitVec 64) : Prop where
  m6 : M6Geom hp ext'
  ext_w2a : M6ExtW2aRel ext ext'
  mrk_len : mrk'.length = mrk.length
  ws1_len : ws1'.length = ws1.length
  mcl_le : mcl'.toNat ≤ h.max_vars.toNat
  mrk_zero : MrkZero h mrk'
  probing_zero : h.probing = 0#64 → mcl'.toNat ≤ h.cur_vars.toNat ∧
    ∀ k < mcl'.toNat, (ws1'[k]?.getD 0#32).toNat < h.cur_vars.toNat
  probing_nz : h.probing ≠ 0#64 → mcl' = h.min_clr_len

/-- Precondition package for `kissat_analyze_core` and `kissat_analyze`. -/
structure AnalyzePre (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  oom_zero : h.oom = 0#64
  sparse_inv : AnalyzeSparseInvW F0 F_cur hp h ext vs
  conflict_ok : LearnConflictOkW F_cur h vs

/-- Postcondition package for `kissat_analyze_core` and `kissat_analyze` over `analyzeArrays`
(`35` arrays) + `M6HdrExt`. -/
structure AnalyzePost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  on_20 : r = 20#64 → F0.Unsat ∧ AnalyzeOtfsInvW F0 F_cur hp h' ext' vs' ∧
    h'.cur_level.toNat ≤ h.cur_level.toNat ∧ h'.dense_mode = h.dense_mode
  on_0 : r = 0#64 → AnalyzeOtfsInvW F0 F_cur hp h' ext' vs'
  on_1 : r = 1#64 → AnalyzeSparseInvW F0 F_cur hp h' ext' vs' ∧
    h'.cur_level.toNat < h.cur_level.toNat

theorem AnalyzePost.otfsInvW {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h' : FullHdr} {ext' : List (BitVec 64)} {vs vs' : ArrVals} {r : BitVec 64}
    (hpst : AnalyzePost F0 F_cur hp h h' ext' vs vs' r) :
    AnalyzeOtfsInvW F0 F_cur hp h' ext' vs' := by
  rcases hpst.ret_cases with rfl | rfl | rfl
  · exact hpst.on_0 rfl
  · exact (hpst.on_1 rfl).1.toOtfs
  · exact (hpst.on_20 rfl).2.1

end LeanQbe.T.Examples.Kissat.Spec.Analyze
