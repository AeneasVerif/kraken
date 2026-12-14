/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Canonical Upward-Only Specification Module for `Deduce` (`Spec.Deduce`)

Coalesced specification module defining `Deduce` contracts and `specs` matching
`Src.Deduce.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Deduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-! ## 1. Clause-Header & Watch Constants -/

/-- Clause garbage bit (`PH_GARB = 0x00080000u`). -/
@[expose] def phGarb : BitVec 32 := 0x00080000#32

/-- Clause redundant bit (`PH_RED = 0x00400000u`). -/
@[expose] def phRed : BitVec 32 := 0x00400000#32

/-- Clause shrunk-padding bit (`PH_SHRK = 0x00800000u`). -/
@[expose] def phShrk : BitVec 32 := 0x00800000#32

/-- Binary watch / binary reason flag (`PW_BIN_FLAG = 0x80000000u`). -/
@[expose] def pwBinFlag : BitVec 32 := 0x80000000#32

/-- Binary watch / literal payload mask (`PW_LIT_MASK = 0x7FFFFFFFu`). -/
@[expose] def pwLitMask : BitVec 32 := 0x7FFFFFFF#32

/-- Initialized `M6HdrExt` invariant: length `288` and word `0` equals `m6Magic`. -/
@[expose] def M6ExtInitOk (ext : List (BitVec 64)) : Prop :=
  ext.length = 288 ∧ ext[0]? = some m6Magic

/-- Combined M6 W2a extension frame relation (`M6ExtInitOk` + words `1..7` preserved). -/
@[expose] def M6ExtW2aRel (ext ext' : List (BitVec 64)) : Prop :=
  M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext'

/-! ## 2. Exact Transitive `ArrSet` Footprints (`Spec.ArrSet`) -/

/-- Exact `4`-array footprint of `kissat_analyze_literal`. -/
@[expose] def anaLitArrs : List ArrayFieldTag :=
  [.mark, .level, .tmp_lits, .work_stk1]

/-- Exact `2`-array footprint of `kissat_reset_analyzed`. -/
@[expose] def resetAnaArrs : List ArrayFieldTag :=
  [.mark, .work_stk1]

/-- Exact `1`-array footprint of `kissat_on_the_fly_subsume`. -/
@[expose] def otfsSubsumeArrs : List ArrayFieldTag :=
  [.arena]

/-- Exact `7`-array transitive footprint of `kissat_binary_on_the_fly_strengthen`. -/
@[expose] def otfsBinArrs : List ArrayFieldTag :=
  [.arena, .level, .flags, .watch_vec, .watch_stk, .wsort, .glue_used]

/-- Exact `7`-array transitive footprint of `kissat_large_on_the_fly_strengthen`. -/
@[expose] def otfsLargeArrs : List ArrayFieldTag :=
  [.arena, .level, .flags, .watch_vec, .watch_stk, .wsort, .glue_used]

/-- Exact `7`-array transitive footprint of `kissat_analyze_reason`. -/
@[expose] def analyzeRsnArrs : List ArrayFieldTag :=
  [.arena, .level, .frame_trail, .min_clr, .mark, .tmp_lits, .work_stk1]

/-- Exact `14`-array transitive footprint of `kissat_deduce_first_uip_clause`. -/
@[expose] def deduceArrs : List ArrayFieldTag :=
  [.mark, .level, .reason, .trail, .tmp_lits, .work_stk1, .arena, .frame_trail,
   .min_clr, .flags, .watch_vec, .watch_stk, .wsort, .glue_used]

/-! ## 3. Exact Header Updaters & Option D Frame Relations -/

/-- Exact `FullHdr` update performed by `kissat_analyze_literal` and `kissat_analyze_reason`:
modifies only `min_clr_len`, `tmp_cnt`, `tmp_len`, `ant_sz`, and `res_sz`. -/
@[expose] noncomputable def anaLitHdr (h : FullHdr)
    (mcl tc tl ant res : BitVec 64) : FullHdr :=
  ((((h.set_min_clr_len mcl).set_tmp_cnt tc).set_tmp_len tl).set_ant_sz ant).set_res_sz res

/-- Exact `FullHdr` update performed by `kissat_on_the_fly_subsume`: modifies only
`arena_garbage`, `num_redundant`, and `num_irred`. -/
@[expose] noncomputable def otfsSubsumeHdr (h : FullHdr)
    (ag nr ni : BitVec 64) : FullHdr :=
  ((h.set_arena_garbage ag).set_num_redundant nr).set_num_irred ni

/-- Projection of all mutable scalar words of `FullHdr` that are NEVER modified by any function
in `Src.Deduce`. Preserved definitionally (`rfl`) by every `Deduce` header setter. -/
structure DeduceStaticHdr where
  d_cur : BitVec 64
  d_val : BitVec 64
  arena_len : BitVec 64
  trail_end : BitVec 64
  propagated : BitVec 64
  cur_level : BitVec 64
  fuel : BitVec 64
  min_clr_full : BitVec 64
  first_reducible : BitVec 64
  unflushed : BitVec 64
  probing : BitVec 64
  stable : BitVec 64
  switched : BitVec 64
  mode_count : BitVec 64
  mode_confl_lim : BitVec 64
  mode_tick_lim : BitVec 64
  mode_saved_ticks : BitVec 64
  search_ticks : BitVec 64
  tier1 : BitVec 64
  tier2 : BitVec 64
  cur_vars : BitVec 64
  unassigned : BitVec 64
  delayed_len : BitVec 64
  extend_len : BitVec 64
  dense_mode : BitVec 64
  inconsistent : BitVec 64

/-- Reducible view of all mutable scalar words of `FullHdr` preserved across `Deduce`. -/
@[expose, reducible] def deduceStaticHdr (h : FullHdr) : DeduceStaticHdr :=
  ⟨h.d.cur, h.d.val, h.arena_len, h.trail_end, h.propagated, h.cur_level, h.fuel,
   h.min_clr_full, h.first_reducible, h.unflushed, h.probing, h.stable, h.switched,
   h.mode_count, h.mode_confl_lim, h.mode_tick_lim, h.mode_saved_ticks, h.search_ticks,
   h.tier1, h.tier2, h.cur_vars, h.unassigned, h.delayed_len, h.extend_len, h.dense_mode,
   h.inconsistent⟩

/-- Option D header frame preserved by all `7` functions in `Src.Deduce`: `FullHdr.CfgEq` and
all static mutable scalars (`deduceStaticHdr`). -/
structure DeduceHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  static : deduceStaticHdr h' = deduceStaticHdr h

/-- Additional header scalars untouched by `kissat_binary_on_the_fly_strengthen`. -/
structure OtfsBinHdrPres (h h' : FullHdr) : Prop extends DeduceHdrFrame h h' where
  tmp_cnt : h'.tmp_cnt = h.tmp_cnt
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  ant_sz : h'.ant_sz = h.ant_sz
  res_sz : h'.res_sz = h.res_sz

/-- Additional header scalars untouched by `kissat_large_on_the_fly_strengthen`. -/
structure OtfsLargeHdrPres (h h' : FullHdr) : Prop extends OtfsBinHdrPres h h' where
  num_irred : h'.num_irred = h.num_irred
  num_redundant : h'.num_redundant = h.num_redundant
  num_binary : h'.num_binary = h.num_binary
  arena_garbage : h'.arena_garbage = h.arena_garbage
  confl_ref : h'.confl_ref = h.confl_ref
  confl_type : h'.confl_type = h.confl_type
  confl_lit0 : h'.confl_lit0 = h.confl_lit0
  confl_lit1 : h'.confl_lit1 = h.confl_lit1

/-! ## 4. Mark, Watch, Capacity & Length Invariants -/

/-- All variable marks `mark[0 ..< h.max_vars)` are cleared to `0#8`. -/
@[expose] def MrkZero (h : FullHdr) (mrk : List (BitVec 8)) : Prop :=
  ∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8

/-- Conflict-analysis variable-mark coverage: `ws1[0 ..< h.min_clr_len)` is a `Nodup` list of
`< h.cur_vars` marked variables covering every nonzero `mrk[v]` for `v < h.max_vars`. -/
@[expose] def AnaMarksCov (h : FullHdr) (mrk : List (BitVec 8))
    (ws1 : List (BitVec 32)) : Prop :=
  h.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
  ((ws1.take h.min_clr_len.toNat).map BitVec.toNat).Nodup ∧
  (∀ k < h.min_clr_len.toNat,
    (ws1[k]?.getD 0#32).toNat < h.cur_vars.toNat ∧
    mrk[(ws1[k]?.getD 0#32).toNat]?.getD 0#8 ≠ 0#8) ∧
  (∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 ≠ 0#8 →
    ∃ i < h.min_clr_len.toNat, (ws1[i]?.getD 0#32).toNat = v)

/-- Pure structural watch-stack layout over `[0 ..< 2 * h.cur_vars)`. -/
structure WatchStackLayout (h : FullHdr) (wvec wstk : List (BitVec 32)) : Prop where
  bounds : ∀ l < 2 * h.cur_vars.toNat, watchOff wvec l + watchSize wvec l ≤ h.wlen.toNat
  pos_off : ∀ l < 2 * h.cur_vars.toNat, 0 < watchSize wvec l → 1 ≤ watchOff wvec l
  disjoint : ∀ l1 l2, l1 < 2 * h.cur_vars.toNat → l2 < 2 * h.cur_vars.toNat → l1 ≠ l2 →
    0 < watchSize wvec l1 → 0 < watchSize wvec l2 →
    watchOff wvec l1 + watchSize wvec l1 ≤ watchOff wvec l2 ∨
    watchOff wvec l2 + watchSize wvec l2 ≤ watchOff wvec l1
  no_sentinel : ∀ l < 2 * h.cur_vars.toNat, ∀ idx < watchSize wvec l,
    wstk[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32

/-- Literals scanned by `kissat_analyze_reason` for binary or large reason `rsn`. -/
@[expose] def rsnLits (ar : List (BitVec 32)) (rsn : BitVec 32) : List Nat :=
  if rsn = 0xFFFFFFFF#32 then []
  else if (rsn &&& pwBinFlag) ≠ 0#32 then [(rsn &&& pwLitMask).toNat]
  else arenaClauseLits ar rsn.toNat

/-- Capacity and array-length bounds for `kissat_reset_analyzed`. -/
structure ResetAnaOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mark_len : vs.mark.length = h.max_vars.toNat
  work_stk1_len : vs.work_stk1.length = 2 * h.max_vars.toNat

/-- Capacity and array-length bounds for `kissat_analyze_literal`. -/
structure AnaLitOk (h : FullHdr) (vs : ArrVals) : Prop extends ResetAnaOk h vs where
  tmp_len_le : h.tmp_len.toNat ≤ h.cur_vars.toNat
  cur_level_lt32 : h.cur_level.toNat < 2 ^ 32
  level_len : vs.level.length = h.max_vars.toNat
  tmp_lits_len : vs.tmp_lits.length = h.max_vars.toNat

/-- Capacity and array-length bounds for `kissat_on_the_fly_subsume`. -/
structure OtfsSubsumeOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat

/-- Capacity and array-length bounds for `kissat_binary_on_the_fly_strengthen`. -/
structure OtfsBinOk (h : FullHdr) (vs : ArrVals) : Prop extends OtfsSubsumeOk h vs where
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  level_len : vs.level.length = h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  watch_vec_len : vs.watch_vec.length = 4 * h.max_vars.toNat
  watch_stk_len : vs.watch_stk.length = h.wcap.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  glue_used_len : vs.glue_used.length = 64

/-- Capacity and array-length bounds for `kissat_large_on_the_fly_strengthen`. -/
structure OtfsLargeOk (h : FullHdr) (vs : ArrVals) : Prop extends OtfsBinOk h vs

/-- Capacity and array-length bounds for `kissat_analyze_reason`. -/
structure AnalyzeRsnOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.cur_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat
  level_len : vs.level.length = h.max_vars.toNat
  frame_trail_len : vs.frame_trail.length = h.max_vars.toNat + 1
  min_clr_len_arr : vs.min_clr.length = h.max_vars.toNat
  mark_len : vs.mark.length = h.max_vars.toNat
  tmp_lits_len : vs.tmp_lits.length = h.max_vars.toNat
  work_stk1_len : vs.work_stk1.length = 2 * h.max_vars.toNat

/-- Capacity and array-length bounds for all `13` arrays owned by `kissat_deduce_first_uip_clause`.
-/
structure DeduceLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mark_len : vs.mark.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  tmp_lits_len : vs.tmp_lits.length = h.max_vars.toNat
  work_stk1_len : vs.work_stk1.length = 2 * h.max_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat
  frame_trail_len : vs.frame_trail.length = h.max_vars.toNat + 1
  min_clr_len_arr : vs.min_clr.length = h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  watch_vec_len : vs.watch_vec.length = 4 * h.max_vars.toNat
  watch_stk_len : vs.watch_stk.length = h.wcap.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  glue_used_len : vs.glue_used.length = 64

/-! ## 5. Cut-OTFS Witness & Conflict Invariants -/

/-- Witnessed OTFS-relaxed sparse-mode CDCL invariant over `(FullHdr, ArrVals)`:
`reason_inv`/`reason_lit_mem` hold strictly below `h.cur_level`. -/
structure DeduceOtfsCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat))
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
      if (rsn &&& pwBinFlag) ≠ 0#32 then
        let ot := (rsn &&& pwLitMask).toNat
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
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      p ∈ arenaClauseLits vs.arena rsn.toNat

/-- Cut-strengthened OTFS sparse invariant: `reason_inv`/`reason_lit_mem` hold on `[0 ..< cut)`. -/
structure DeduceCutCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop extends DeduceOtfsCoreInvW F0 F_cur h vs where
  cut_le : cut ≤ h.trail_end.toNat
  reason_inv_cut : ∀ idx < cut,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& pwBinFlag) ≠ 0#32 then
        let ot := (rsn &&& pwLitMask).toNat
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
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      p ∈ arenaClauseLits vs.arena rsn.toNat

/-- Complete witnessed OTFS invariant for `kissat_deduce_first_uip_clause`. -/
structure DeduceOtfsInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : DeduceLengthsOk h vs
  core : DeduceOtfsCoreInvW F0 F_cur h vs
  mrk_zero : MrkZero h vs.mark

/-- Complete witnessed cut-OTFS invariant for `kissat_deduce_first_uip_clause`. -/
structure DeduceCutInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : DeduceLengthsOk h vs
  core : DeduceCutCoreInvW F0 F_cur cut h vs
  mrk_zero : MrkZero h vs.mark

/-- Explicit-witness conflict predicate over `(h, vs)`. -/
@[expose] def DeduceConflictOkW (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) : Prop :=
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
@[expose] def DeduceConflictOkCut (F_cur : List (List Nat)) (cut : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop :=
  DeduceConflictOkW F_cur h vs ∧
  (if h.confl_type = 1#64 then
    ((vs.level[h.confl_lit0.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat = h.confl_lit0.toNat ^^^ 1) ∧
    ((vs.level[h.confl_lit1.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat = h.confl_lit1.toNat ^^^ 1)
   else
    ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat,
      (vs.level[l / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < cut, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1)

/-- Small-footprint `4`-array specification of `kissat_analyze_literal(h, l, skip_var)`. -/
@[expose] def analyzeLiteralSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, lit, skip_var, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      AnaLitOk h vs ∧ AnaMarksCov h vs.mark vs.work_stk1 ∧
      h.tmp_cnt.toNat + 1 < 2 ^ 64 ∧
      (Eq (h.At hp) ⋆ ArrSet h anaLitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8)) (tmp' ws1' : List (BitVec 32))
        (tc' tl' mcl' ant' res' : BitVec 64) (m' : Mem 64),
        let h' := anaLitHdr h mcl' tc' tl' ant' res'
        let vs' := { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' }
        AnaLitOk h' vs' → AnaMarksCov h' mrk' ws1' →
        h.tmp_len.toNat ≤ tl'.toNat → tl'.toNat ≤ h.tmp_len.toNat + 1 →
        tl'.toNat ≤ h.cur_vars.toNat → h.tmp_cnt.toNat ≤ tc'.toNat →
        ant' = h.ant_sz +
          (if lit.toNat / 2 < h.cur_vars.toNat ∧
              0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
           then 1#64 else 0#64) →
        res' = h.res_sz +
          (if lit.toNat / 2 < h.cur_vars.toNat ∧
              vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
              mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8
           then 1#64 else 0#64) →
        tc' = h.tmp_cnt +
          (if lit.toNat / 2 < h.cur_vars.toNat ∧
              vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
              mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
           then 1#64 else 0#64) →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
          mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) →
        (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
          lit.toNat / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
          0 < (vs.level[v]?.getD 0#32).toNat ∧
          (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) →
        (∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
          (tmp'[j]?.getD 0#32).toNat = lit.toNat ∧ lit.toNat / 2 < h.cur_vars.toNat ∧
          lit.toNat / 2 ≠ skip_var.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) →
        (ok = true → lit.toNat / 2 < h.cur_vars.toNat ∧
          (lit.toNat / 2 ≠ skip_var.toNat →
            (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
              mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
            (vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 →
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
              (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
                (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
                tc' = h.tmp_cnt + 1#64) ∧
              (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
                (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat →
                tl' = h.tmp_len + 1#64 ∧ tmp'[h.tmp_len.toNat]? = some lit)))) →
        (Eq (h'.At hp) ⋆ ArrSet h' anaLitArrs vs' ⋆ R) m' → Q (ok, ()) m'

/-- Small-footprint `7`-array + `M6HdrExt` specification of
`kissat_analyze_reason(h, rsn, skip_var)`. -/
@[expose] def analyzeReasonSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, rsn, skip_var, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ AnalyzeRsnOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
      AnaMarksCov h vs.mark vs.work_stk1 ∧
      h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64 ∧
      (rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
        rsn.toNat ∈ arenaClauseRefs h vs.arena) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeRsnArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8)) (tmp' mclr' arena' ws1' : List (BitVec 32))
        (tc' tl' mcl' ant' res' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        let h' := anaLitHdr h mcl' tc' tl' ant' res'
        let vs' := { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                              arena := arena', work_stk1 := ws1' }
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        AnalyzeRsnOk h' vs' → DeduceCutCoreInvW F0 F_cur cut h' vs' →
        AnaMarksCov h' mrk' ws1' →
        h.tmp_len.toNat ≤ tl'.toNat → tl'.toNat ≤ h.cur_vars.toNat →
        h.tmp_cnt.toNat ≤ tc'.toNat →
        arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
        (∀ r ∈ arenaClauseRefs h vs.arena,
          arenaClauseSize arena' r = arenaClauseSize vs.arena r ∧
          arenaClauseGarb arena' r = arenaClauseGarb vs.arena r ∧
          arenaClauseLits arena' r = arenaClauseLits vs.arena r) →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
          mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) →
        (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
          ∃ l ∈ rsnLits vs.arena rsn,
            l / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
            0 < (vs.level[v]?.getD 0#32).toNat ∧
            (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) →
        (∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
          let l := (tmp'[j]?.getD 0#32).toNat
          l ∈ rsnLits vs.arena rsn ∧ l < 2 * h.cur_vars.toNat ∧
          l / 2 ≠ skip_var.toNat ∧ vs.mark[l / 2]?.getD 0#8 = 0#8 ∧
          0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
          (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
          mrk'[l / 2]?.getD 0#8 ≠ 0#8) →
        (∀ j1 j2, h.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < tl'.toNat →
          (tmp'[j1]?.getD 0#32).toNat / 2 ≠ (tmp'[j2]?.getD 0#32).toNat / 2) →
        (tc'.toNat - h.tmp_cnt.toNat = ((List.range h.cur_vars.toNat).filter fun w =>
          decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
          decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length) →
        (res' = h.res_sz + BitVec.ofNat 64 ((List.range h.cur_vars.toNat).filter fun w =>
          decide (vs.mark[w]?.getD 0#8 = 0#8) &&
            decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length) →
        (ok = true → rsn ≠ 0xFFFFFFFF#32 ∧
          ant' = h.ant_sz + BitVec.ofNat 64 ((rsnLits vs.arena rsn).countP fun l =>
            decide (l / 2 < h.cur_vars.toNat ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
              (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)) ∧
          ∀ l ∈ rsnLits vs.arena rsn, l / 2 < h.cur_vars.toNat ∧
            (l / 2 ≠ skip_var.toNat →
              (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
              (vs.mark[l / 2]?.getD 0#8 = 0#8 →
                (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
                (0 < (vs.level[l / 2]?.getD 0#32).toNat →
                  (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
                  ∃ j, h.tmp_len.toNat ≤ j ∧ j < tl'.toNat ∧
                    (tmp'[j]?.getD 0#32).toNat / 2 = l / 2)))) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' analyzeRsnArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `2`-array specification of `kissat_reset_analyzed(h)`. -/
@[expose] def resetAnalyzedSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ResetAnaOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h resetAnaArrs vs ⋆ R) m ∧
      ∀ (mrk' : List (BitVec 8)) (m' : Mem 64),
        let h' := h.set_min_clr_len 0#64
        let vs' := { vs with mark := mrk' }
        mrk'.length = h.max_vars.toNat →
        (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 = 0#8) →
        (∀ i < h.min_clr_len.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat →
          mrk'[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#8 = 0#8) →
        (AnaMarksCov h vs.mark vs.work_stk1 → MrkZero h mrk') →
        (Eq (h'.At hp) ⋆ ArrSet h' resetAnaArrs vs' ⋆ R) m' → Q () m'

/-- Small-footprint `7`-array specification of
`kissat_large_on_the_fly_strengthen(h, cref, uip)`. -/
@[expose] def largeOtfsSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, cref, uip, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut idx_u : Nat)
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OtfsLargeOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
      SparseWatchLargePairs0 h vs ∧
      cref.toNat ∈ arenaClauseRefs h vs.arena ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      uip.toNat < 2 * h.cur_vars.toNat ∧ idx_u < cut ∧
      (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat ∧
      vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref ∧
      (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((arenaClauseLits vs.arena cref.toNat).filter fun l =>
          decide (l ≠ uip.toNat ∧ (0 < (vs.level[l / 2]?.getD 0#32).toNat ∨
            l = (vs.arena[cref.toNat + 3]?.getD 0#32).toNat ∨
            l = (vs.arena[cref.toNat + 4]?.getD 0#32).toNat)))) ∧
      (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr)
        (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                              watch_stk := wstk', wsort := wsort', glue_used := gu' }
        OtfsLargeHdrPres h h' → OtfsLargeOk h' vs' →
        DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
        arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
        gu'[23]? = vs.glue_used[23]? →
        SparseWatchLargePairs0 h' vs' →
        (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
          arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
        (ok = true →
          cref.toNat ∈ arenaClauseRefs h' arena' ∧
          arenaClauseGarb arena' cref.toNat = false ∧
          ∀ l ∈ arenaClauseLits arena' cref.toNat,
            vs'.values[l]?.getD 0#8 = 0xFF#8 ∧
            ((vs'.level[l / 2]?.getD 0#32).toNat = h'.cur_level.toNat →
              ∃ m < idx_u, (vs'.trail[m]?.getD 0#32).toNat = l ^^^ 1)) →
        (Eq (h'.At hp) ⋆ ArrSet h' otfsLargeArrs vs' ⋆ R) m' → Q (ok, ()) m'

/-- Small-footprint `7`-array specification of
`kissat_binary_on_the_fly_strengthen(h, cref, uip)`. -/
@[expose] def binaryOtfsSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, cref, uip, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut idx_u : Nat)
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OtfsBinOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
      cref.toNat ∈ arenaClauseRefs h vs.arena ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      uip.toNat < 2 * h.cur_vars.toNat ∧ idx_u < cut ∧
      (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat ∧
      vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref ∧
      (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat ∧
      (∀ f0 f1 : BitVec 32,
        f0.toNat ∈ arenaClauseLits vs.arena cref.toNat →
        f1.toNat ∈ arenaClauseLits vs.arena cref.toNat →
        f0 ≠ uip → f1 ≠ uip → f0 ≠ f1 →
        0 < (vs.level[f0.toNat / 2]?.getD 0#32).toNat →
        0 < (vs.level[f1.toNat / 2]?.getD 0#32).toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h otfsBinArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32))
        (m' : Mem 64),
        let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                              watch_stk := wstk', wsort := wsort', glue_used := gu' }
        OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
        DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
        arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
        gu'[23]? = vs.glue_used[23]? →
        (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
        (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
          arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
        (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
        (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m' → Q (ok, ()) m'

/-- Small-footprint `1`-array specification of
`kissat_on_the_fly_subsume(h, new_confl, old_ctype, old_cref, to_bin)`. -/
@[expose] def otfsSubsumeSpec : Spec [i64, i32, i64, i64, .bool] [] :=
  fun (hp, new_confl, old_ctype, old_cref, to_bin, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OtfsSubsumeOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
      (old_ctype = 2#64 → old_cref ≠ 0xFFFFFFFF#64 →
        old_cref.toNat ∈ arenaClauseRefs h vs.arena ∧
        (to_bin = false → new_confl.toNat ∈ arenaClauseRefs h vs.arena) ∧
        ∀ idx < h.trail_end.toNat,
          let v := (vs.trail[idx]?.getD 0#32).toNat / 2
          let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
          (idx < cut ∨ (vs.level[v]?.getD 0#32).toNat < h.cur_level.toNat) →
          rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ old_cref.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h otfsSubsumeArrs vs ⋆ R) m ∧
      ∀ (arena' : List (BitVec 32)) (ag' ni' nr' : BitVec 64) (m' : Mem 64),
        let h' := otfsSubsumeHdr h ag' nr' ni'
        let vs' := { vs with arena := arena' }
        OtfsSubsumeOk h' vs' → DeduceCutCoreInvW F0 F_cur cut h' vs' →
        arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
        (∀ r ∈ arenaClauseRefs h vs.arena,
          arenaClauseLits arena' r = arenaClauseLits vs.arena r ∧
          ((old_ctype = 2#64 → r ≠ old_cref.toNat) →
            arenaClauseGarb arena' r = arenaClauseGarb vs.arena r)) →
        (Eq (h'.At hp) ⋆ ArrSet h' otfsSubsumeArrs vs' ⋆ R) m' → Q () m'

/-- Small-footprint `13`-array + `M6HdrExt` specification of
`kissat_deduce_first_uip_clause(h)`. -/
@[expose] def deduceFirstUipSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      DeduceCutInvW F0 F_cur cut hp h ext vs ∧
      SparseWatchLargePairs0 h vs ∧
      0 < h.cur_level.toNat ∧ DeduceConflictOkCut F_cur cut h vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h deduceArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        DeduceHdrFrame h h' → M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DeduceLengthsOk h' vs' →
        (∀ a, a ∉ deduceArrs → vs' a = vs a) →
        arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat ∧ DeduceOtfsInvW F0 F_cur hp h' ext' vs') →
        (r = 0#64 → DeduceOtfsInvW F0 F_cur hp h' ext' vs') →
        (r = 1#64 → DeduceOtfsInvW F0 F_cur hp h' ext' vs' ∧
          1 ≤ h'.tmp_len.toNat ∧ h'.tmp_len.toNat ≤ h'.cur_vars.toNat ∧
          ((vs'.tmp_lits.take h'.tmp_len.toNat).map fun x => x.toNat / 2).Nodup ∧
          (∀ k < h'.tmp_len.toNat, let l := (vs'.tmp_lits[k]?.getD 0#32).toNat
            l < 2 * h'.cur_vars.toNat ∧ vs'.values[l]?.getD 0#8 = 0xFF#8) ∧
          (∀ k, 1 ≤ k → k < h'.tmp_len.toNat →
            let lv := (vs'.level[(vs'.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
            0 < lv ∧ lv < h'.cur_level.toNat) ∧
          (vs'.level[(vs'.tmp_lits[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
            h'.cur_level.toNat ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((vs'.tmp_lits.take h'.tmp_len.toNat).map BitVec.toNat))) →
        (r = 2#64 → ∃ cut' ≤ h'.trail_end.toNat,
          DeduceCutInvW F0 F_cur cut' hp h' ext' vs' ∧
          SparseWatchLargePairs0 h' vs' ∧
          DeduceConflictOkCut F_cur cut' h' vs') →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' deduceArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `7`-row `SpecEntry` table matching `Src.Deduce.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_analyze_literal", [i64, i32, i32], [.bool], analyzeLiteralSpec, true⟩
  , ⟨"kissat_analyze_reason", [i64, i32, i32], [.bool], analyzeReasonSpec, true⟩
  , ⟨"kissat_reset_analyzed", [i64], [], resetAnalyzedSpec, true⟩
  , ⟨"kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool], largeOtfsSpec, true⟩
  , ⟨"kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool], binaryOtfsSpec, true⟩
  , ⟨"kissat_on_the_fly_subsume", [i64, i32, i64, i64, .bool], [], otfsSubsumeSpec, true⟩
  , ⟨"kissat_deduce_first_uip_clause", [i64], [i64], deduceFirstUipSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Deduce
