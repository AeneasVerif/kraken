/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Sat.CNF.Basic

/-!
# Shared Vivification Invariants, Footprints & Frame Helpers (`Spec.Vivify.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), Option D header frame relations (`FullHdr.CfgEq`),
capacity bounds, non-active reason and literal-mark predicates, and arena-header preservation
relations shared by all `28` per-function specifications under `Spec/Vivify/*.lean` (`0` `: Spec`
contracts, `0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `13`-array footprint of `kissat_vivify_unreason` (`Backtrack.kissat_backtrack`). -/
@[expose] def vivUnreasonArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases_target, .phases_best, .heap, .pos, .q_stamp, .score]

/-- Exact `2`-array header footprint of `kissat_vivify_best_watch_slice` (plus external slice). -/
@[expose] def vivBestWatchSliceArrs : List ArrayFieldTag :=
  [.values, .level]

/-- Exact `14`-array footprint of `kissat_vivify_mark_garbage` (`unreason` + `arena`). -/
@[expose] def vivMarkGarbArrs : List ArrayFieldTag :=
  vivUnreasonArrs ++ [.arena]

/-- Exact `3`-array read-only footprint of `kissat_vivify_subsumes_binary`. -/
@[expose] def vivSubsumesBinArrs : List ArrayFieldTag :=
  [.lit_mark, .values, .level]

/-- Exact `4`-array read-only footprint of `kissat_vivify_subsumes_clause`. -/
@[expose] def vivSubsumesClArrs : List ArrayFieldTag :=
  [.arena, .lit_mark, .values, .level]

/-- Exact `4`-array footprint of `kissat_recompute_and_promote`. -/
@[expose] def vivRecomputeArrs : List ArrayFieldTag :=
  [.arena, .level, .frame_trail, .min_clr]

/-- Exact `3`-array read-only footprint of `kissat_vivify_best_implied`. -/
@[expose] def vivBestImpliedArrs : List ArrayFieldTag :=
  [.tmp_lits, .values, .trail_pos]

/-- Exact `14`-array footprint of `kissat_vivify_reestablish` (`unreason` + `arena`). -/
@[expose] def vivReestablishArrs : List ArrayFieldTag :=
  vivUnreasonArrs ++ [.arena]

/-- Exact `3`-array footprint of `kissat_vivify_instantiate_check`. -/
@[expose] def vivInstCheckArrs : List ArrayFieldTag :=
  [.tmp_lits, .work_stk2, .lit_mark]

/-- Exact `2`-array footprint of `kissat_vivify_sift_counts` and `kissat_vivify_sort_by_counts`. -/
@[expose] def vivSiftCountsArrs : List ArrayFieldTag :=
  [.tmp_lits, .tarjan_reach]

/-- Exact `21`-array transitive footprint of `kissat_vivify_simplify` and
`kissat_vivify_root_simplify`. -/
@[expose] def vivSimplifyArrs : List ArrayFieldTag :=
  vivUnreasonArrs ++
    [.arena, .watch_vec, .watch_stk, .phases, .wsort, .glue_used, .q_prev, .q_next]

/-- Exact `23`-array footprint of `kissat_vivify_collect`. -/
@[expose] def vivCollectArrs : List ArrayFieldTag :=
  vivSimplifyArrs ++ [.tarjan_reach, .red_refs]

/-- Exact `4`-array footprint of `kissat_vivify_sort_schedule`. -/
@[expose] def vivSortScheduleArrs : List ArrayFieldTag :=
  [.arena, .red_refs, .tarjan_reach, .scratch_buf]

/-- Exact `5`-array footprint of `kissat_vivify_sort_sift`. -/
@[expose] def vivSortSiftArrs : List ArrayFieldTag :=
  [.arena, .tmp_lits, .tarjan_reach, .red_refs, .scratch_buf]

/-- Exact `23`-array transitive footprint of `kissat_vivify_commit`. -/
@[expose] def vivCommitArrs : List ArrayFieldTag :=
  vivSimplifyArrs ++ [.work_stk2, .delayed]

/-- Exact `13`-array footprint of `kissat_vivify_deduce`. -/
@[expose] def vivDeduceArrs : List ArrayFieldTag :=
  [.arena, .mark, .lit_mark, .tmp_lits, .level, .reason, .trail, .trail_pos, .frame_trail,
   .min_clr, .values, .work_stk1, .work_stk2]

/-- Exact `3`-array read-only footprint of `kissat_vivify_has_root_lit`. -/
@[expose] def vivHasL0Arrs : List ArrayFieldTag :=
  [.arena, .values, .level]

/-- Exact `15`-array footprint of `kissat_vivify_reuse_prefix`. -/
@[expose] def vivReusePrefixArrs : List ArrayFieldTag :=
  vivUnreasonArrs ++ [.tmp_lits, .frame_dec]

/-- Exact `32`-array transitive footprint of V2 vivification orchestrators (`instantiate`,
`finish`, `clause`, `tier`, `vivify`). -/
@[expose] def vivFullArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits,
   .min_clr, .frame_trail, .frame_dec, .watch_vec, .arena, .watch_stk, .phases,
   .phases_target, .phases_best, .heap, .pos, .q_prev, .q_next, .q_stamp, .wsort,
   .work_stk1, .work_stk2, .tarjan_reach, .score, .glue_used, .delayed, .red_refs,
   .scratch_buf]

theorem vivUnreasonArrs_nodup : vivUnreasonArrs.Nodup := by decide
theorem vivBestWatchSliceArrs_nodup : vivBestWatchSliceArrs.Nodup := by decide
theorem vivMarkGarbArrs_nodup : vivMarkGarbArrs.Nodup := by decide
theorem vivSubsumesBinArrs_nodup : vivSubsumesBinArrs.Nodup := by decide
theorem vivSubsumesClArrs_nodup : vivSubsumesClArrs.Nodup := by decide
theorem vivRecomputeArrs_nodup : vivRecomputeArrs.Nodup := by decide
theorem vivBestImpliedArrs_nodup : vivBestImpliedArrs.Nodup := by decide
theorem vivReestablishArrs_nodup : vivReestablishArrs.Nodup := by decide
theorem vivInstCheckArrs_nodup : vivInstCheckArrs.Nodup := by decide
theorem vivSiftCountsArrs_nodup : vivSiftCountsArrs.Nodup := by decide
theorem vivCollectArrs_nodup : vivCollectArrs.Nodup := by decide
theorem vivSortScheduleArrs_nodup : vivSortScheduleArrs.Nodup := by decide
theorem vivSortSiftArrs_nodup : vivSortSiftArrs.Nodup := by decide
theorem vivSimplifyArrs_nodup : vivSimplifyArrs.Nodup := by decide
theorem vivCommitArrs_nodup : vivCommitArrs.Nodup := by decide
theorem vivDeduceArrs_nodup : vivDeduceArrs.Nodup := by decide
theorem vivHasL0Arrs_nodup : vivHasL0Arrs.Nodup := by decide
theorem vivReusePrefixArrs_nodup : vivReusePrefixArrs.Nodup := by decide
theorem vivFullArrs_nodup : vivFullArrs.Nodup := by decide

/-! ## 2. Pure Vivification Predicates & Capacity Bounds -/

/-- No active trail literal currently uses large arena clause `cref` as its reason. -/
@[expose] def NonActiveReason (h : FullHdr) (vs : ArrVals) (cref : Nat) : Prop :=
  ∀ idx < h.trail_end.toNat,
    let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 → rsn.toNat ≠ cref

/-- Every level-0 trail literal has `reason = 0xFFFFFFFF#32`. -/
@[expose] def Level0RsnNone (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ idx < h.trail_end.toNat,
    let v := (vs.trail[idx]?.getD 0#32).toNat / 2
    (vs.level[v]?.getD 0#32).toNat = 0 → vs.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32

/-- Every literal in `0 ..< 2 * cur_vars` has value in `{0, 1, 0xFF}`. -/
@[expose] def VivValsDomain (cur_vars : Nat) (vals : List (BitVec 8)) : Prop :=
  ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8

/-- All literal marks `lit_mark[0 ..< 2 * max_vars)` are cleared to `0#8`. -/
@[expose] def VivLitMarksClear (max_vars : Nat) (lm : List (BitVec 8)) : Prop :=
  ∀ l < 2 * max_vars, lm[l]?.getD 0#8 = 0#8

/-- All variable marks `mark[0 ..< max_vars)` are cleared to `0#8`. -/
@[expose] def VivMrkZero (max_vars : Nat) (mrk : List (BitVec 8)) : Prop :=
  ∀ v < max_vars, mrk[v]?.getD 0#8 = 0#8

/-- Additional scratch/buffer capacity bounds for `Vivify` sorting, collection, and propagation. -/
structure VivCapBounds (h : FullHdr) : Prop where
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound

/-- Decision literals cached in `frame_dec[1 ..= cur_level]` match valid level-`L` decision
literals (`reason = -1`) on the trail. -/
@[expose] def VivFrameDecOk (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    let dl := (vs.frame_dec[L]?.getD 0#32).toNat
    dl < 2 * h.cur_vars.toNat ∧
    vs.values[dl]?.getD 0#8 = 1#8 ∧
    (vs.level[dl / 2]?.getD 0#32).toNat = L ∧
    vs.reason[dl / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32

/-- Valid conflict witness on entry to `kissat_vivify_deduce` when `implied = 0xFFFFFFFF#32`
and `confl_type ≠ 0#64` (`1`: binary conflict; `2`: live arena clause `confl_ref`). -/
@[expose] def VivConflictOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) : Prop :=
  (h.confl_type = 1#64 ∧
    h.confl_lit0.toNat < 2 * h.cur_vars.toNat ∧
    h.confl_lit1.toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [h.confl_lit0.toNat, h.confl_lit1.toNat]) ∧
    vs.values[h.confl_lit0.toNat]?.getD 0#8 = 0xFF#8 ∧
    vs.values[h.confl_lit1.toNat]?.getD 0#8 = 0xFF#8) ∨
  (h.confl_type = 2#64 ∧
    h.confl_ref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    arenaClauseGarb vs.arena h.confl_ref.toNat = false ∧
    ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat,
      vs.values[l]?.getD 0#8 = 0xFF#8)

/-- Subsumption witness stored in `h->ant_sz` by `kissat_vivify_deduce`: none (`-1`), binary
(`-2`), or an arena clause ref in `arenaClauseRefs`. -/
@[expose] def VivSubRefOk (h : FullHdr) (vs : ArrVals) (sub_ref : BitVec 64) : Prop :=
  sub_ref = 0xFFFFFFFFFFFFFFFF#64 ∨ sub_ref = 0xFFFFFFFFFFFFFFFE#64 ∨
  sub_ref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat

/-- Semantic subsuming-clause witness returned by `kissat_vivify_deduce` when `ant_sz ≠ -1`. -/
@[expose] def VivDeduceSubWitness (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (sz : Nat) : Prop :=
  ∃ sub : List Nat, (cnfOfClauses F_cur).EntailsClause (cnfClause sub) ∧
    ∀ l ∈ sub, l < 2 * h.cur_vars.toNat ∧
      (((∃ k < sz, (vs.tmp_lits[k]?.getD 0#32).toNat = l) ∧
        (vs.values[l]?.getD 0#8 ≠ 1#8 ∨
          vs.reason[l / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) ∨
       (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0))

/-! ## 3. Option D Header & Arena Preservation Relations -/

/-- Common header metadata preserved across backtrack, unreason, mark-garbage, and reestablish. -/
structure VivMetaPres (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  arena_len : h'.arena_len = h.arena_len
  probing : h'.probing = h.probing
  fuel : h'.fuel = h.fuel
  dense_mode : h'.dense_mode = h.dense_mode
  wlen : h'.wlen = h.wlen
  inconsistent : h'.inconsistent = h.inconsistent
  oom : h'.oom = h.oom
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  extend_len : h'.extend_len = h.extend_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val

namespace VivMetaPres

theorem refl (h : FullHdr) : VivMetaPres h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trans {h₁ h₂ h₃ : FullHdr} (h₁₂ : VivMetaPres h₁ h₂) (h₂₃ : VivMetaPres h₂ h₃) :
    VivMetaPres h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.probing.trans h₁₂.probing, h₂₃.fuel.trans h₁₂.fuel, h₂₃.dense_mode.trans h₁₂.dense_mode,
   h₂₃.wlen.trans h₁₂.wlen, h₂₃.inconsistent.trans h₁₂.inconsistent, h₂₃.oom.trans h₁₂.oom,
   h₂₃.tmp_len.trans h₁₂.tmp_len, h₂₃.min_clr_len.trans h₁₂.min_clr_len,
   h₂₃.extend_len.trans h₁₂.extend_len, h₂₃.delayed_len.trans h₁₂.delayed_len,
   h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val⟩

end VivMetaPres

/-- Arena preservation for `kissat_recompute_and_promote`: preserves `arenaClauseRefs`, clause
garb/size/lits, and all non-glue header bits
(`PH_GARB`, `PH_RED`, `PH_RSN`, `PH_SHRK`, `PH_VIV`). -/
@[expose] def VivArenaGluePres (alen : Nat) (ar ar' : List (BitVec 32)) : Prop :=
  arenaClauseRefs ar' alen = arenaClauseRefs ar alen ∧
  ∀ r ∈ arenaClauseRefs ar alen,
    arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
    arenaClauseSize ar' r = arenaClauseSize ar r ∧
    arenaClauseLits ar' r = arenaClauseLits ar r ∧
    (arenaHdr ar' r &&& 0x00400000#32) = (arenaHdr ar r &&& 0x00400000#32) ∧
    (arenaHdr ar' r &&& 0x00200000#32) = (arenaHdr ar r &&& 0x00200000#32) ∧
    (arenaHdr ar' r &&& 0x00800000#32) = (arenaHdr ar r &&& 0x00800000#32) ∧
    (arenaHdr ar' r &&& 0x01000000#32) = (arenaHdr ar r &&& 0x01000000#32) ∧
    ar'[r + 1]?.getD 0#32 = ar[r + 1]?.getD 0#32

/-- Arena preservation for `kissat_vivify_{clear_tier,collect}`: preserves `arenaClauseRefs`,
clause garb/size/lits, and all non-`PH_VIV` header bits (`PH_SHRK`, `PH_RED`, `PH_RSN`, glue). -/
@[expose] def VivArenaVivPres (alen : Nat) (ar ar' : List (BitVec 32)) : Prop :=
  arenaClauseRefs ar' alen = arenaClauseRefs ar alen ∧
  ∀ r ∈ arenaClauseRefs ar alen,
    arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
    arenaClauseSize ar' r = arenaClauseSize ar r ∧
    arenaClauseLits ar' r = arenaClauseLits ar r ∧
    (arenaHdr ar' r &&& 0x00800000#32) = (arenaHdr ar r &&& 0x00800000#32) ∧
    (arenaHdr ar' r &&& 0x00400000#32) = (arenaHdr ar r &&& 0x00400000#32) ∧
    (arenaHdr ar' r &&& 0x00200000#32) = (arenaHdr ar r &&& 0x00200000#32) ∧
    (arenaHdr ar' r &&& 0x0007FFFF#32) = (arenaHdr ar r &&& 0x0007FFFF#32) ∧
    ar'[r + 1]?.getD 0#32 = ar[r + 1]?.getD 0#32

/-- Small-footprint trail-only witness invariant for `kissat_vivify_deduce` (identical to
`CoreWitnessInv` except `watches` is omitted because `deduce` frames out
`watch_vec`/`watch_stk`). -/
structure VivDeduceCoreOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  arena : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  cur_level_le : h.cur_level.toNat ≤ h.trail_end.toNat
  trail_lits_lt : ∀ i < h.trail_end.toNat,
    (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  trail_vars_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j
  vals_domain : VivValsDomain h.cur_vars.toNat vs.values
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
    ∃ i < h.trail_end.toNat, (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L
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
  reason_inv : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = p ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat
  reason_lit_mem : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs.arena rsn.toNat
  srch_ok : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena

/-- Project `VivDeduceCoreOk` from `CoreWitnessInv`. -/
theorem vivDeduceCoreOk_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    VivDeduceCoreOk F0 F_cur h vs :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := hw.arena
    cur_level_le := hw.cur_level_le
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_pos_on_trail := hw.vals_pos_on_trail
    vals_lvl_le := hw.vals_lvl_le
    dec_earliest := hw.dec_earliest
    levels_inhabited := hw.levels_inhabited
    vals_level0_sound := hw.vals_level0_sound
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none
    frame_trail_lt := hw.frame_trail_lt
    frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := hw.frame_trail_before_lt
    reason_inv := hw.reason_inv
    reason_lit_mem := hw.reason_lit_mem
    srch_ok := hw.srch_ok }

/-- Rebuild `CoreWitnessInv` from `VivDeduceCoreOk` and `ModeWatchesInv`. -/
theorem coreWitnessInv_of_vivDeduceCoreOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : VivDeduceCoreOk F0 F_cur h vs)
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk) :
    CoreWitnessInv F0 F_cur h vs :=
  { ext_sound := hd.ext_sound
    inconsistent_sound := hd.inconsistent_sound
    arena := hd.arena
    watches := hw
    cur_level_le := hd.cur_level_le
    trail_lits_lt := hd.trail_lits_lt
    trail_vars_nodup := hd.trail_vars_nodup
    vals_domain := hd.vals_domain
    vals_neg_iff := hd.vals_neg_iff
    trail_vals_true := hd.trail_vals_true
    vals_pos_on_trail := hd.vals_pos_on_trail
    vals_lvl_le := hd.vals_lvl_le
    dec_earliest := hd.dec_earliest
    levels_inhabited := hd.levels_inhabited
    vals_level0_sound := hd.vals_level0_sound
    trail_pos_inv := hd.trail_pos_inv
    vals_level0_rsn_none := hd.vals_level0_rsn_none
    frame_trail_lt := hd.frame_trail_lt
    frame_trail_mono := hd.frame_trail_mono
    frame_trail_before_lt := hd.frame_trail_before_lt
    reason_inv := hd.reason_inv
    reason_lit_mem := hd.reason_lit_mem
    srch_ok := hd.srch_ok }

end LeanQbe.T.Examples.Kissat.Spec.Vivify
