/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared Deduction & OTFS Invariants, Footprints & Frame Helpers (`Spec.Deduce.Base`)

Pure domain definitions, `Spec.ArrSet` footprint bundles, Option D `FullHdr.CfgEq` /
`DeduceHdrFrame` frame helpers, small-footprint length/mark/watch/cut-OTFS invariants, and
factored pre/post helpers for the `7` C0 functions in `Src/Deduce.lean` (`0` `: Spec` contracts,
`0` `Proof.*` imports, `0` `Src.*` imports, `0` `FullMem`).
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

theorem M6ExtW2aRel.refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

theorem M6ExtW2aRel.trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : M6ExtW2aRel e1 e2) (h23 : M6ExtW2aRel e2 e3) : M6ExtW2aRel e1 e3 := by
  intro hi
  obtain ⟨hi2, hp12⟩ := h12 hi
  obtain ⟨hi3, hp23⟩ := h23 hi2
  exact ⟨hi3, fun k h1 h8 => (hp23 k h1 h8).trans (hp12 k h1 h8)⟩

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

theorem anaLitArrs_nodup : anaLitArrs.Nodup := by decide
theorem resetAnaArrs_nodup : resetAnaArrs.Nodup := by decide
theorem otfsSubsumeArrs_nodup : otfsSubsumeArrs.Nodup := by decide
theorem otfsBinArrs_nodup : otfsBinArrs.Nodup := by decide
theorem otfsLargeArrs_nodup : otfsLargeArrs.Nodup := by decide
theorem analyzeRsnArrs_nodup : analyzeRsnArrs.Nodup := by decide
theorem deduceArrs_nodup : deduceArrs.Nodup := by decide

theorem anaLitArrs_sub_analyzeRsn : anaLitArrs ⊆ analyzeRsnArrs := by decide
theorem anaLitArrs_sub_deduce : anaLitArrs ⊆ deduceArrs := by decide
theorem resetAnaArrs_sub_deduce : resetAnaArrs ⊆ deduceArrs := by decide
theorem otfsSubsumeArrs_sub_deduce : otfsSubsumeArrs ⊆ deduceArrs := by decide
theorem otfsBinArrs_sub_deduce : otfsBinArrs ⊆ deduceArrs := by decide
theorem otfsLargeArrs_sub_deduce : otfsLargeArrs ⊆ deduceArrs := by decide
theorem analyzeRsnArrs_sub_deduce : analyzeRsnArrs ⊆ deduceArrs := by decide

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

namespace DeduceHdrFrame

theorem refl (h : FullHdr) : DeduceHdrFrame h h := ⟨rfl, rfl⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : DeduceHdrFrame h₁ h₂) (h₂₃ : DeduceHdrFrame h₂ h₃) : DeduceHdrFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.static.trans h₁₂.static⟩

end DeduceHdrFrame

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

theorem SparseWatchesInv.layout {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} (hw : SparseWatchesInv F_cur h ar wvec wstk) :
    WatchStackLayout h wvec wstk :=
  ⟨hw.bounds, hw.pos_off, hw.disjoint, hw.no_sentinel⟩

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

theorem DeduceLengthsOk.toResetAna {h : FullHdr} {vs : ArrVals}
    (hl : DeduceLengthsOk h vs) : ResetAnaOk h vs :=
  ⟨hl.max_vars_lt, hl.cur_vars_le, hl.min_clr_len_le, hl.mark_len, hl.work_stk1_len⟩

theorem DeduceLengthsOk.toOtfsSubsume {h : FullHdr} {vs : ArrVals}
    (hl : DeduceLengthsOk h vs) : OtfsSubsumeOk h vs :=
  ⟨hl.max_vars_lt, hl.arena_cap_lt, hl.cur_vars_le, hl.arena_len_le, hl.trail_end_le,
   hl.arena_len_arr⟩

theorem DeduceLengthsOk.toOtfsBin {h : FullHdr} {vs : ArrVals}
    (hl : DeduceLengthsOk h vs) : OtfsBinOk h vs :=
  ⟨hl.toOtfsSubsume, hl.wcap_lt, hl.wlen_le, hl.level_len, hl.flags_len, hl.watch_vec_len,
   hl.watch_stk_len, hl.wsort_len, hl.glue_used_len⟩

theorem DeduceLengthsOk.toOtfsLarge {h : FullHdr} {vs : ArrVals}
    (hl : DeduceLengthsOk h vs) : OtfsLargeOk h vs :=
  ⟨hl.toOtfsBin⟩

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

theorem DeduceCutInvW.toOtfs {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hc : DeduceCutInvW F0 F_cur cut hp h ext vs) :
    DeduceOtfsInvW F0 F_cur hp h ext vs :=
  ⟨hc.m6, hc.lengths, hc.core.toDeduceOtfsCoreInvW, hc.mrk_zero⟩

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

end LeanQbe.T.Examples.Kissat.Spec.Deduce
