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
public import Std.Internal.Sat.CNF.Basic

/-!
# Canonical Upward-Only Specification Module for `Vivify` (`Spec.Vivify`)

Coalesced specification module defining all `Vivify` invariants, `22` function contracts, and
`specs` matching `Src.Vivify.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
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

/-- Exact `2`-array footprint of `kissat_vivify_sift_counts` and `kissat_vivify_sort_by_counts`. -/
@[expose] def vivSiftCountsArrs : List ArrayFieldTag :=
  [.tmp_lits, .tarjan_reach]

/-- Exact `21`-array transitive footprint of `kissat_vivify_simplify`. -/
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

/-- Exact `32`-array transitive footprint of V2 vivification orchestrators (`instantiate`,
`finish`, `clause`, `tier`, `vivify`). -/
@[expose] def vivFullArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits,
   .min_clr, .frame_trail, .frame_dec, .watch_vec, .arena, .watch_stk, .phases,
   .phases_target, .phases_best, .heap, .pos, .q_prev, .q_next, .q_stamp, .wsort,
   .work_stk1, .work_stk2, .tarjan_reach, .score, .glue_used, .delayed, .red_refs,
   .scratch_buf]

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
  first_reducible : h'.first_reducible = h.first_reducible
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

/-- Small-footprint `ArrSet` (`13` arrays) specification of `kissat_vivify_unreason(h, cref)`:
backtracks to level `0` if any active trail literal uses arena clause `cref` as its reason,
guaranteeing `NonActiveReason h' vs' cref.toNat`. -/
@[expose] def vivUnreasonSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧
      h.cur_level.toNat ≤ h.trail_end.toNat ∧
      ArrLensOk h vivUnreasonArrs vs ∧
      BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail ∧
      Level0RsnNone h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h vivUnreasonArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivMetaPres h h' →
        ArrLensOk h' vivUnreasonArrs vs' →
        NonActiveReason h' vs' cref.toNat →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (h.cur_level = 0#64 → h' = h ∧ vs' = vs) →
        vs'.frame_trail = vs.frame_trail →
        (∀ a, a ∉ vivUnreasonArrs → vs' a = vs a) →
        ((h' = h ∧ vs' = vs) ∨
          (h'.cur_level = 0#64 ∧ 0 < h.cur_level.toNat ∧
            BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
              vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos 0#64 h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
              vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail
              vs'.trail_pos vs'.heap vs'.pos ∧
            h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end
              h'.propagated 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivUnreasonArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`2` header arrays + explicit `lits` slice) specification of
`kissat_vivify_best_watch_slice(h, lits, start, len)`: swaps the highest-rank watch literal in
`lits[start ..< len)` into `lits[start]`, preserving `lits[0 ..< start)` and
`lits[len ..< lits.length)`. -/
@[expose] def vivBestWatchSliceSpec : Spec [i64, i64, i32, i32] [] :=
  fun (hp, lits_ptr, start, len, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (lits : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      start.toNat < len.toNat ∧
      len.toNat ≤ lits.length ∧
      lits.length < 2 * dimacsBound ∧
      ArrLensOk h vivBestWatchSliceArrs vs ∧
      (∀ k, start.toNat ≤ k → k < len.toNat →
        (lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
        array (t := i32) lits_ptr lits ⋆ R) m ∧
      ∀ (lits' : List (BitVec 32)) (m' : Mem 64),
        lits'.length = lits.length →
        (lits'.take len.toNat).Perm (lits.take len.toNat) →
        (∀ k < start.toNat, lits'[k]? = lits[k]?) →
        (∀ k, len.toNat ≤ k → k < lits.length → lits'[k]? = lits[k]?) →
        (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
          array (t := i32) lits_ptr lits' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`21` arrays) specification of `kissat_vivify_simplify(h, cref)`:
level-0 simplification (satisfied drop, unit via `assign_unit`, binary via
`new_binary_clause_impl`, or in-place arena shrink with glue lowering). Returns `0`, `1`, `2`
(OOM), or `20` (UNSAT). -/
@[expose] def vivSimplifySpec : Spec [i64, i32] [i64] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h vivSimplifyArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      h.cur_level = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSimplifyArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        DenseHdrBounds h' →
        ArrLensOk h' vivSimplifyArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.probing = h.probing →
        h'.fuel = h.fuel →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (r = 0#64 → h'.oom = h.oom) →
        (r = 2#64 → h'.oom ≠ 0#64) →
        (BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
          BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (∀ a, a ∉ vivSimplifyArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (r = 0#64 →
          cref.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
          arenaClauseGarb vs'.arena cref.toNat = false) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivSimplifyArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`23` arrays + `M6HdrExt`) specification of
`kissat_vivify_commit(h, cref, olen, implied)`: prefix-preserving commit of
`work_stk2[0 ..< olen)` entailed by `F_cur` at any `cur_level` (with `mark_added_literal` and
`propagate_ignore` on unit commits), preserving `CoreWitnessInv` and `arenaClauseRefs`. -/
@[expose] def vivCommitSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (hp, cref, olen, _implied, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivCommitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      DenseWatchLargeOk h vs ∧
      h.dense_mode = 0#64 ∧
      h.oom = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      olen.toNat ≤ h.max_vars.toNat ∧
      (olen.toNat < arenaClauseSize vs.arena cref.toNat →
        (∀ i < olen.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        ((vs.work_stk2.take olen.toNat).map fun x => x.toNat / 2).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs.work_stk2.take olen.toNat).map BitVec.toNat))) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivCommitArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' →
        M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext') →
        DenseHdrBounds h' →
        ArrLensOk h' vivCommitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`14` arrays) specification of `kissat_vivify_mark_garbage(h, cref)`:
unreasons `cref`, sets `PH_GARB`, updates `arena_garbage`/`num_*`, and marks `FL_ELIM_C` flags on
irredundant literals while preserving `VivDeduceCoreOk`, `arenaClauseRefs`, and all other
clauses. -/
@[expose] def vivMarkGarbSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h vivMarkGarbArrs vs ∧
      VivDeduceCoreOk F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h vivMarkGarbArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivMetaPres h h' →
        DenseHdrBounds h' →
        ArrLensOk h' vivMarkGarbArrs vs' →
        VivDeduceCoreOk F0 F_cur h' vs' →
        (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        arenaClauseGarb vs'.arena cref.toNat = true →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref.toNat →
          arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
          arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
          arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r) →
        (∀ a, a ∉ vivMarkGarbArrs → vs' a = vs a) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivMarkGarbArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`3` arrays) read-only specification of
`kissat_vivify_subsumes_binary(h, a, b)`: checks whether binary clause `(a, b)` is subsumed by
marked literals (`lit_mark`) and level-0 falsified literals (`values`, `level`). -/
@[expose] def vivSubsumesBinSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      a.toNat < 2 * h.cur_vars.toNat ∧
      b.toNat < 2 * h.cur_vars.toNat ∧
      ArrLensOk h vivSubsumesBinArrs vs ∧
      VivValsDomain h.cur_vars.toNat vs.values ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSubsumesBinArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          (vs.lit_mark[a.toNat]?.getD 0#8 ≠ 0#8 ∨
            (vs.values[a.toNat]?.getD 0#8 = 0xFF#8 ∧
              (vs.level[a.toNat / 2]?.getD 0#32).toNat = 0)) ∧
          (vs.lit_mark[b.toNat]?.getD 0#8 ≠ 0#8 ∨
            (vs.values[b.toNat]?.getD 0#8 = 0xFF#8 ∧
              (vs.level[b.toNat / 2]?.getD 0#32).toNat = 0))) →
        Q (ok, ()) m

/-- Small-footprint `ArrSet` (`4` arrays) read-only specification of
`kissat_vivify_subsumes_clause(h, rcr, skip_fixed)`: checks whether arena clause `rcr` is subsumed
by marked literals (`lit_mark`) and, when `skip_fixed = true`, level-0 falsified literals
(`values`, `level`). -/
@[expose] def vivSubsumesClSpec : Spec [i64, i32, .bool] [.bool] :=
  fun (hp, rcr, skip_fixed, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h vivSubsumesClArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      VivValsDomain h.cur_vars.toNat vs.values ∧
      rcr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena rcr.toNat = false ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSubsumesClArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true → ∀ l ∈ arenaClauseLits vs.arena rcr.toNat,
          l < 2 * h.cur_vars.toNat ∧
          (vs.lit_mark[l]?.getD 0#8 ≠ 0#8 ∨
            (skip_fixed = true ∧ vs.values[l]?.getD 0#8 = 0xFF#8 ∧
              (vs.level[l / 2]?.getD 0#32).toNat = 0))) →
        Q (ok, ()) m

/-- Small-footprint `ArrSet` (`4` arrays) specification of `kissat_recompute_and_promote(h, cref)`:
recomputes clause LBD/glue using `frame_trail` high-bit marks and `min_clr`, restores
`frame_trail`, and lowers the stored glue in place while preserving `ArenaClausesInv`,
`ArenaVarsNodup`, `arenaClauseRefs`, and all non-glue clause header bits. -/
@[expose] def vivRecomputePromoteSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      h.cur_level.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h vivRecomputeArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      (Eq (h.At hp) ⋆ ArrSet h vivRecomputeArrs vs ⋆ R) m ∧
      ∀ (ar' mclr' : List (BitVec 32)) (m' : Mem 64),
        let vs' : ArrVals := { vs with arena := ar', min_clr := mclr' }
        ar'.length = h.arena_cap.toNat →
        mclr'.length = h.max_vars.toNat →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        VivArenaGluePres h.arena_len.toNat vs.arena ar' →
        (Eq (h.At hp) ⋆ ArrSet h vivRecomputeArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`13` arrays) specification of
`kissat_vivify_deduce(h, cref, sz, implied)`: backward unit/reason BFS with binary/large
subsumption (`VivSubRefOk` in `ant_sz`), glue promotion, `mark`/`lit_mark` restoration, and
entailed `work_stk2[0 ..< olen)` (`ant_sz = -1`) or subsuming witness (`ant_sz ≠ -1`). -/
@[expose] def vivDeduceSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (hp, cref, sz, implied, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h vivDeduceArrs vs ∧
      VivDeduceCoreOk F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (implied = 0xFFFFFFFF#32 →
        VivConflictOk F_cur h vs ∨
        h.confl_type = 0#64 ∧
          ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (implied ≠ 0xFFFFFFFF#32 →
        implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivDeduceArrs vs ⋆ R) m ∧
      ∀ (olen : BitVec 32) (ar' mclr' ws1' ws2' : List (BitVec 32))
        (mrk' lm' : List (BitVec 8)) (asz' rsz' : BitVec 64) (m' : Mem 64),
        let h' := (h.set_ant_sz asz').set_res_sz rsz'
        let vs' : ArrVals :=
          { vs with
            arena := ar', min_clr := mclr', mark := mrk', lit_mark := lm',
            work_stk1 := ws1', work_stk2 := ws2' }
        ArrLensOk h' vivDeduceArrs vs' →
        VivDeduceCoreOk F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat ar' →
        VivLitMarksClear h.max_vars.toNat lm' →
        VivMrkZero h.max_vars.toNat mrk' →
        VivSubRefOk h' vs' asz' →
        (asz' ≠ 0xFFFFFFFFFFFFFFFF#64 → asz' ≠ 0xFFFFFFFFFFFFFFFE#64 →
          asz'.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat ∧
          arenaClauseGarb ar' asz'.toNat = false) →
        VivArenaGluePres h.arena_len.toNat vs.arena ar' →
        (asz' = 0xFFFFFFFFFFFFFFFF#64 → olen ≠ 0xFFFFFFFF#32 →
          olen.toNat ≤ h.cur_vars.toNat ∧
          (∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          ((ws2'.take olen.toNat).map fun x => x.toNat / 2).Nodup ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((ws2'.take olen.toNat).map BitVec.toNat))) →
        (asz' ≠ 0xFFFFFFFFFFFFFFFF#64 → olen ≠ 0xFFFFFFFF#32 →
          olen.toNat ≤ h.cur_vars.toNat ∧
          (∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          VivDeduceSubWitness F_cur h vs sz.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivDeduceArrs vs' ⋆ R) m' →
        Q (olen, ()) m'

/-- Small-footprint `ArrSet` (`3` arrays) read-only specification of
`kissat_vivify_best_implied(h, sz)`: returns the earliest-assigned (`min trail_pos`) satisfied
literal in `tmp_lits[0 ..< sz)`, or `0xFFFFFFFF#32` if none is satisfied. -/
@[expose] def vivBestImpliedSpec : Spec [i64, i32] [i32] :=
  fun (hp, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h vivBestImpliedArrs vs ∧
      VivValsDomain h.cur_vars.toNat vs.values ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivBestImpliedArrs vs ⋆ R) m ∧
      ∀ r : BitVec 32,
        (r ≠ 0xFFFFFFFF#32 →
          r.toNat < 2 * h.cur_vars.toNat ∧ vs.values[r.toNat]?.getD 0#8 = 1#8) →
        Q (r, ()) m

/-- Small-footprint `ArrSet` (`14` arrays) specification of `kissat_vivify_reestablish(h, cref)`:
backtracks if needed to restore the 2WL watch invariant on `cref` after literal strengthening,
returning either an unchanged state or a `BacktrackPost` witness (`arena`/`flags` unchanged). -/
@[expose] def vivReestablishSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧
      h.cur_level.toNat ≤ h.trail_end.toNat ∧
      ArrLensOk h vivReestablishArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h vivReestablishArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivMetaPres h h' →
        ArrLensOk h' vivReestablishArrs vs' →
        vs'.arena = vs.arena →
        vs'.flags = vs.flags →
        vs'.frame_trail = vs.frame_trail →
        (∀ a, a ∉ vivReestablishArrs → vs' a = vs a) →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        ((h' = h ∧ vs' = vs) ∨
          ∃ target_lvl : BitVec 64,
            target_lvl.toNat < h.cur_level.toNat ∧
            BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
              vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
              vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail
              vs'.trail_pos vs'.heap vs'.pos ∧
            h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
              target_lvl) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivReestablishArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`32` arrays + `M6HdrExt`) specification of
`kissat_vivify_instantiate(h, cref, nsz)`: instantiation strengthening dropping `tmp_lits[nsz - 1]`
and level-0 falsified literals via `kissat_propagate_ignore` + `kissat_vivify_best_watch_slice`. -/
@[expose] def vivInstSpec : Spec [i64, i32, i32] [i64] :=
  fun (hp, cref, nsz, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivFullArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      VivFrameDecOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      DenseWatchLargeOk h vs ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      h.dense_mode = 0#64 ∧
      h.oom = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      nsz.toNat ≤ arenaClauseSize vs.arena cref.toNat ∧
      nsz.toNat ≤ h.max_vars.toNat ∧
      ((vs.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
      (∀ l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat,
        l ∈ arenaClauseLits vs.arena cref.toNat) ∧
      (∀ l ∈ arenaClauseLits vs.arena cref.toNat,
        l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
        (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0)) ∧
      (h.cur_level.toNat = nsz.toNat →
        ∀ i < h.trail_end.toNat,
          let p := (vs.trail[i]?.getD 0#32).toNat
          0 < (vs.level[p / 2]?.getD 0#32).toNat →
          (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat →
          vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
          p ^^^ 1 ∈ arenaClauseLits vs.arena cref.toNat) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' →
        M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext') →
        DenseHdrBounds h' →
        ArrLensOk h' vivFullArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        VivFrameDecOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        VivMrkZero h'.max_vars.toNat vs'.mark →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (r = 0#64 → h'.oom = 0#64) →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        vs'.red_refs = vs.red_refs →
        (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`32` arrays + `M6HdrExt`) specification of
`kissat_vivify_finish(h, cref, nsz, confl, implied, all_done)`: post-loop deduction, subsumption
promotion/glue-lowering, commit, deletion, instantiation, and 2WL re-establishment. -/
@[expose] def vivFinishSpec : Spec [i64, i32, i32, .bool, i32, .bool] [i64] :=
  fun (hp, cref, nsz, confl, implied, all_done, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivFullArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      VivFrameDecOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      DenseWatchLargeOk h vs ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      h.dense_mode = 0#64 ∧
      h.oom = 0#64 ∧
      nsz.toNat ≤ h.max_vars.toNat ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      nsz.toNat ≤ arenaClauseSize vs.arena cref.toNat ∧
      ((vs.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
      (∀ l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat,
        l ∈ arenaClauseLits vs.arena cref.toNat) ∧
      (∀ l ∈ arenaClauseLits vs.arena cref.toNat,
        l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
        (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0)) ∧
      (implied = 0xFFFFFFFF#32 → h.cur_level.toNat = nsz.toNat →
        ∀ i < h.trail_end.toNat,
          let p := (vs.trail[i]?.getD 0#32).toNat
          0 < (vs.level[p / 2]?.getD 0#32).toNat →
          (vs.level[p / 2]?.getD 0#32).toNat < h.cur_level.toNat →
          vs.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
          p ^^^ 1 ∈ arenaClauseLits vs.arena cref.toNat) ∧
      (confl = true → VivConflictOk F_cur h vs) ∧
      (confl = false → implied ≠ 0xFFFFFFFF#32 →
        implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8) ∧
      (confl = false → implied = 0xFFFFFFFF#32 → all_done = true →
        h.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' →
        M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext') →
        DenseHdrBounds h' →
        ArrLensOk h' vivFullArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        VivFrameDecOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        VivMrkZero h'.max_vars.toNat vs'.mark →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        vs'.red_refs = vs.red_refs →
        (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`2` arrays) specification of
`kissat_vivify_sift_counts(h, start, n)`: sifts element `start` within `tmp_lits[0 ..< n)`
in place, preserving `tmp_lits.take sz` as a permutation (`n ≤ sz ≤ max_vars`). -/
@[expose] def vivSiftCountsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, start, n, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (sz : Nat),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h vivSiftCountsArrs vs ∧
      n.toNat ≤ sz ∧
      sz ≤ h.max_vars.toNat ∧
      start.toNat < n.toNat ∧
      (∀ k < sz, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSiftCountsArrs vs ⋆ R) m ∧
      ∀ (tmp' : List (BitVec 32)) (m' : Mem 64),
        tmp'.length = h.max_vars.toNat →
        (tmp'.take sz).Perm (vs.tmp_lits.take sz) →
        (∀ k, sz ≤ k → k < h.max_vars.toNat → tmp'[k]? = vs.tmp_lits[k]?) →
        (Eq (h.At hp) ⋆ ArrSet h vivSiftCountsArrs { vs with tmp_lits := tmp' } ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`2` arrays) specification of `kissat_vivify_sort_by_counts(h, sz)`:
heapsorts `tmp_lits[0 ..< sz)` in place using literal occurrence counts in `tarjan_reach`. -/
@[expose] def vivSortCountsSpec : Spec [i64, i32] [] :=
  fun (hp, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h vivSiftCountsArrs vs ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSiftCountsArrs vs ⋆ R) m ∧
      ∀ (tmp' : List (BitVec 32)) (m' : Mem 64),
        tmp'.length = h.max_vars.toNat →
        (tmp'.take sz.toNat).Perm (vs.tmp_lits.take sz.toNat) →
        (∀ k, sz.toNat ≤ k → k < h.max_vars.toNat → tmp'[k]? = vs.tmp_lits[k]?) →
        (Eq (h.At hp) ⋆ ArrSet h vivSiftCountsArrs { vs with tmp_lits := tmp' } ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`32` arrays + `M6HdrExt`) specification of
`kissat_vivify_clause(h, cref)`: full single-clause vivification threading `M6HdrExt` across
`kissat_propagate_ignore` and `kissat_vivify_finish`, clearing `PH_VIV`. -/
@[expose] def vivClauseSpec : Spec [i64, i32] [i64] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivFullArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      VivFrameDecOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      DenseWatchLargeOk h vs ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      h.dense_mode = 0#64 ∧
      h.oom = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' →
        M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext') →
        DenseHdrBounds h' →
        ArrLensOk h' vivFullArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        VivFrameDecOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        VivMrkZero h'.max_vars.toNat vs'.mark →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        vs'.red_refs = vs.red_refs →
        (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Zero-array header-only specification of `kissat_vivify_tier_match(h, hdr, tier_mode)`:
read-only tier filter predicate. -/
@[expose] def vivTierMatchSpec : Spec [i64, i32, i64] [.bool] :=
  fun (hp, _hdr, _tier_mode, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧ ∀ r : Bool, Q (r, ()) m

/-- Small-footprint `ArrSet` (`23` arrays) specification of `kissat_vivify_collect(h, tier_mode)`:
2-pass candidate collection into `red_refs[0 ..< bn)`, literal-occurrence counting into
`tarjan_reach` on pass `1`, and level-0 `kissat_vivify_simplify` on matching clauses. -/
@[expose] def vivCollectSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tier_mode, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivCollectArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      h.cur_level = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m ∧
      ∀ (bn : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        DenseHdrBounds h' →
        ArrLensOk h' vivCollectArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.probing = h.probing →
        h'.fuel = h.fuel →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        bn.toNat ≤ h.red_cap.toNat →
        (BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
          BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) →
        (h'.inconsistent ≠ 0#64 → F0.Unsat) →
        (h'.inconsistent = 0#64 → h'.oom = 0#64 →
          ∀ k < bn.toNat,
            (vs'.red_refs[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (∀ a, a ∉ vivCollectArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' vivCollectArrs vs' ⋆ R) m' →
        Q (bn, ()) m'

/-- Small-footprint `ArrSet` (`5` arrays) specification of `kissat_vivify_sort_sift(h, bn, mode)`:
2-key Shell sort of `red_refs[0 ..< bn)` (`mode = 1, 2`) or literal count-sort + lexicographic
Shell sort (`mode = 10`), without modifying header or watches. -/
@[expose] def vivSortSiftSpec : Spec [i64, i64, i64] [] :=
  fun (hp, bn, mode, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivSortSiftArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      bn.toNat ≤ h.red_cap.toNat ∧
      ((mode = 1#64 ∧ 3 * bn.toNat ≤ h.red_cap.toNat) ∨
       (mode = 2#64 ∧ 2 * bn.toNat ≤ h.scratch_cap.toNat) ∨
       (mode = 10#64)) ∧
      (∀ k < bn.toNat, (vs.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSortSiftArrs vs ⋆ R) m ∧
      ∀ (ar' tmp' rr' scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (((vs.set .arena ar').set .tmp_lits tmp').set .red_refs rr').set
          .scratch_buf scr'
        ArrLensOk h vivSortSiftArrs vs' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        ArenaPermEq h.arena_len.toNat vs.arena ar' →
        (Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
          Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar') →
        (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈
          arenaClauseRefs ar' h.arena_len.toNat) →
        (mode ≠ 10#64 → ar' = vs.arena ∧ tmp' = vs.tmp_lits) →
        (Eq (h.At hp) ⋆ ArrSet h vivSortSiftArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`4` arrays) specification of `kissat_vivify_sort_schedule(h, bn)`:
dispatches 1-key Shell sort or 2-way `PH_VIV` partition over `red_refs[0 ..< bn)`. -/
@[expose] def vivSortScheduleSpec : Spec [i64, i64] [] :=
  fun (hp, bn, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.red_cap.toNat < 2 * dimacsBound ∧
      h.scratch_cap.toNat < dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h vivSortScheduleArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      bn.toNat ≤ h.red_cap.toNat ∧
      (∀ k < bn.toNat, (vs.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSortScheduleArrs vs ⋆ R) m ∧
      ∀ (rr' scr' : List (BitVec 32)) (m' : Mem 64),
        rr'.length = h.red_cap.toNat →
        scr'.length = h.scratch_cap.toNat →
        (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈
          arenaClauseRefs vs.arena h.arena_len.toNat) →
        (Eq (h.At hp) ⋆
          ArrSet h vivSortScheduleArrs { vs with red_refs := rr', scratch_buf := scr' } ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`29` arrays + `M6HdrExt`) specification of
`kissat_vivify_tier(h, tier_mode, budget, tick_lim)`: collects, counts, sorts, and vivifies
one tier with watermark tick cap while preserving `h->probing` and `M6HdrExt` invariants. -/
@[expose] def vivifyTierSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, _tier_mode, budget, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivFullArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' →
        M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext') →
        DenseHdrBounds h' →
        ArrLensOk h' vivFullArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        VivMrkZero h'.max_vars.toNat vs'.mark →
        h'.dense_mode = 0#64 →
        (h.cur_level = 0#64 → h'.cur_level = 0#64) →
        h'.probing = h.probing →
        (budget ≠ 0#64 → h'.cur_level = 0#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        ((h.oom = 0#64 → DenseWatchLargeOk h vs) → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`29` arrays + `M6HdrExt`) specification of `kissat_vivify(h)`:
multi-tier vivification driver preserving `h->probing` and `M6HdrExt` invariants (`1`: done;
`20`: `F0.Unsat`). -/
@[expose] def vivifySpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivFullArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' →
        M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext') →
        DenseHdrBounds h' →
        ArrLensOk h' vivFullArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        VivMrkZero h'.max_vars.toNat vs'.mark →
        h'.dense_mode = 0#64 →
        h'.cur_level = 0#64 →
        h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        ((h.oom = 0#64 → DenseWatchLargeOk h vs) → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `SpecEntry` table matching `Src.Vivify.fns` 1-to-1 (`22` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_vivify_unreason", [i64, i32], [], vivUnreasonSpec, true⟩
  , ⟨"kissat_vivify_best_watch_slice", [i64, i64, i32, i32], [], vivBestWatchSliceSpec, true⟩
  , ⟨"kissat_vivify_simplify", [i64, i32], [i64], vivSimplifySpec, true⟩
  , ⟨"kissat_vivify_commit", [i64, i32, i32, i32], [i64], vivCommitSpec, true⟩
  , ⟨"kissat_vivify_mark_garbage", [i64, i32], [], vivMarkGarbSpec, true⟩
  , ⟨"kissat_vivify_subsumes_binary", [i64, i32, i32], [.bool], vivSubsumesBinSpec, true⟩
  , ⟨"kissat_vivify_subsumes_clause", [i64, i32, .bool], [.bool], vivSubsumesClSpec, true⟩
  , ⟨"kissat_recompute_and_promote", [i64, i32], [], vivRecomputePromoteSpec, true⟩
  , ⟨"kissat_vivify_deduce", [i64, i32, i32, i32], [i32], vivDeduceSpec, true⟩
  , ⟨"kissat_vivify_best_implied", [i64, i32], [i32], vivBestImpliedSpec, true⟩
  , ⟨"kissat_vivify_reestablish", [i64, i32], [], vivReestablishSpec, true⟩
  , ⟨"kissat_vivify_instantiate", [i64, i32, i32], [i64], vivInstSpec, true⟩
  , ⟨"kissat_vivify_finish", [i64, i32, i32, .bool, i32, .bool], [i64], vivFinishSpec, true⟩
  , ⟨"kissat_vivify_sift_counts", [i64, i64, i64], [], vivSiftCountsSpec, true⟩
  , ⟨"kissat_vivify_sort_by_counts", [i64, i32], [], vivSortCountsSpec, true⟩
  , ⟨"kissat_vivify_clause", [i64, i32], [i64], vivClauseSpec, true⟩
  , ⟨"kissat_vivify_tier_match", [i64, i32, i64], [.bool], vivTierMatchSpec, true⟩
  , ⟨"kissat_vivify_collect", [i64, i64], [i64], vivCollectSpec, true⟩
  , ⟨"kissat_vivify_sort_sift", [i64, i64, i64], [], vivSortSiftSpec, true⟩
  , ⟨"kissat_vivify_sort_schedule", [i64, i64], [], vivSortScheduleSpec, true⟩
  , ⟨"kissat_vivify_tier", [i64, i64, i64, i64], [i64], vivifyTierSpec, true⟩
  , ⟨"kissat_vivify", [i64], [i64], vivifySpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Vivify
