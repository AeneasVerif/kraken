/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared Lucky Phase-Satisfying Assignment Invariants & Footprints (`Spec.Lucky.Base`)

Pure small-footprint bounds (`LuckyOrderOk`, `LuckyPolarOk`), exact `37`-array `Spec.ArrSet`
footprint bundle (`luckyArrays`, framing `min_stk`, `walk_vals`, `sim_sig`, `glue_used`),
Option D `FullHdr.CfgEq` header frame helpers, sparse CDCL invariants (`LuckySparseInvW`,
`LuckySparseInv`), and factored postcondition packages (`LuckyScanPost`, `LuckyPost`) shared by
the `4` per-function specifications under `Spec/Lucky/*.lean`.

Zero `: Spec` function contracts, zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lucky

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. Small-Footprint Helpers for `kissat_lucky_order` (`3` Arrays) -/

/-- Exact `3`-array spatial footprint of `kissat_lucky_order(h)`: read-only `FullHdr` and
`extend_stk`, mutable `tarjan_reach` and `tarjan_mark`. -/
abbrev LuckyOrderMem (hp : BitVec 64) (h : FullHdr)
    (ord tmk ext : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach ord ⋆
    array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.extend_stk ext

/-- Minimal `3`-array capacity and length bounds required by `kissat_lucky_order(h)`.
Note `h.extend_len` is checked dynamically against `h.extend_cap` in C0 and need not be bounded. -/
structure LuckyOrderOk (h : FullHdr) (ord tmk ext : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  ord_len : h.max_vars.toNat ≤ ord.length
  ord_lt : ord.length < 2 ^ 62
  tmk_len : h.max_vars.toNat ≤ tmk.length
  tmk_lt : tmk.length < 2 ^ 62
  ext_len : h.extend_cap.toNat ≤ ext.length
  ext_lt : ext.length < 2 ^ 62

/-! ## 2. Small-Footprint Helpers for `kissat_lucky_polar` (`5` Read-Only Arrays) -/

/-- Exact `5`-array read-only spatial footprint of `kissat_lucky_polar(h)`: `FullHdr`, `values`,
`flags`, `arena`, `watch_vec`, and `watch_stk`. -/
abbrev LuckyPolarMem (hp : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl ar wvec wstk : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk

/-- Minimal `5`-array capacity and length bounds required by `kissat_lucky_polar(h)` (including
`ArenaOk h ar` for its `kissat_arena_next` callee). -/
structure LuckyPolarOk (h : FullHdr) (vals : List (BitVec 8))
    (fl ar wvec wstk : List (BitVec 32)) : Prop where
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

/-- Project `Spec.Arena.ArenaOk` directly from `LuckyPolarOk`. -/
theorem LuckyPolarOk.toArenaOk {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk : List (BitVec 32)}
    (hok : LuckyPolarOk h vals fl ar wvec wstk) : ArenaOk h ar :=
  { len_le := hok.arena_len_le
    cap := hok.ar_len
    cap_lt := by have := hok.arena_cap_lt; unfold dimacsBound at this; omega }

/-! ## 3. Wide `ArrSet` Footprint (`luckyArrays`, `38` Arrays + `M6HdrExt`) -/

/-- Exact `38`-array transitive footprint of `kissat_lucky_scan` and `kissat_lucky`
(`learnClauseArrays` + `Analyze` arrays `.mark`/`.min_clr`/`.repr`/`.shrink_stk` + `Lucky`
ordering arrays `.tarjan_mark`/`.tarjan_reach`; frames `.min_stk`, `.walk_vals`, `.sim_sig`, and
`.glue_used`). -/
@[expose] def luckyArrays : List ArrayFieldTag :=
  learnClauseArrays ++ [.mark, .min_clr, .repr, .shrink_stk, .tarjan_mark, .tarjan_reach]

theorem luckyArrays_length : luckyArrays.length = 38 := by decide
theorem luckyArrays_nodup : luckyArrays.Nodup := by decide
theorem learnClauseArrays_subset_lucky : learnClauseArrays ⊆ luckyArrays := by decide
theorem reduceArrays_subset_lucky : reduceArrays ⊆ luckyArrays := by decide
theorem reducePurgeArrays_subset_lucky : reducePurgeArrays ⊆ luckyArrays := by decide
theorem oneLitArrays_subset_lucky : oneLitArrays ⊆ luckyArrays := by decide

/-- Spatial footprint of `kissat_lucky_scan` and `kissat_lucky`: `FullHdr`, `2,304`-byte
`M6HdrExt` prefix, and the `37` arrays in `luckyArrays`. -/
abbrev LuckyMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h luckyArrays vs

/-! ## 4. Shared Lengths & Sparse CDCL Invariants over `luckyArrays` -/

/-- All variable marks `mark[0 ..< h.max_vars)` are cleared to `0#8`. -/
@[expose] def MarkZero (h : FullHdr) (mrk : List (BitVec 8)) : Prop :=
  ∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8

/-- Capacity and array-length bounds for all `37` arrays owned by `kissat_lucky_scan` and
`kissat_lucky` (extends `LearnClauseLengthsOk` with `min_clr_len_le` and the `6` additional
arrays). -/
structure LuckyLengthsOk (h : FullHdr) (vs : ArrVals) : Prop extends
    LearnClauseLengthsOk h vs where
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mark_len : vs.mark.length = h.max_vars.toNat
  min_clr_len_arr : vs.min_clr.length = h.max_vars.toNat
  repr_len : vs.repr.length = 2 * h.max_vars.toNat
  shrink_stk_len : vs.shrink_stk.length = h.max_vars.toNat
  tarjan_mark_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat
  tarjan_reach_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat

/-- Project `LuckyOrderOk` from `LuckyLengthsOk`. -/
theorem LuckyLengthsOk.toLuckyOrderOk {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) :
    LuckyOrderOk h vs.tarjan_reach vs.tarjan_mark vs.extend_stk := by
  have hmv := hl.max_vars_lt
  have hec := hl.extend_cap_lt
  unfold dimacsBound at hmv hec
  have hord := hl.tarjan_reach_len
  have htmk := hl.tarjan_mark_len
  have hext := hl.extend_stk_len
  exact
    { max_vars_lt := hl.max_vars_lt
      extend_cap_lt := hl.extend_cap_lt
      cur_vars_le := hl.cur_vars_le
      ord_len := by omega
      ord_lt := by omega
      tmk_len := by omega
      tmk_lt := by omega
      ext_len := by omega
      ext_lt := by omega }

/-- Project `LuckyPolarOk` from `LuckyLengthsOk`. -/
theorem LuckyLengthsOk.toLuckyPolarOk {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) :
    LuckyPolarOk h vs.values vs.flags vs.arena vs.watch_vec vs.watch_stk :=
  { max_vars_lt := hl.max_vars_lt
    arena_cap_lt := hl.arena_cap_lt
    wcap_lt := hl.wcap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le
    wlen_le := hl.wlen_le
    vals_len := hl.values_len
    fl_len := hl.flags_len
    ar_len := hl.arena_len_arr
    wvec_len := hl.watch_vec_len
    wstk_len := hl.watch_stk_len }

/-- Updating `h.probing` preserves `LuckyLengthsOk`. -/
theorem LuckyLengthsOk.set_probing {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) (v : BitVec 64) :
    LuckyLengthsOk (h.set_probing v) vs :=
  ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
      hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
      hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len, hl.trail_pos_len,
      hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr, hl.watch_stk_len, hl.phases_len,
      hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_prev_len,
      hl.q_next_len, hl.q_stamp_len, hl.wsort_len, hl.score_len, hl.glue_used_len,
      hl.last_learned_len, hl.delayed_len_arr, hl.scratch_buf_len⟩,
     hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
     hl.frame_dec_len, hl.walk_best_len, hl.work_stk1_len, hl.work_stk2_len, hl.red_refs_len,
     hl.extend_stk_len⟩,
    hl.tmp_len_le, hl.lit_mark_len, hl.tmp_lits_len⟩,
   hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr, hl.repr_len, hl.shrink_stk_len,
   hl.tarjan_mark_len, hl.tarjan_reach_len⟩

/-- Complete witnessed sparse-mode invariant over `luckyArrays` + `M6HdrExt`. -/
structure LuckySparseInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : LuckyLengthsOk h vs
  core : ReduceSparseCoreInvW F0 F_cur h vs
  first_red_ok : FirstReducibleOk h vs.arena
  frame_dec_ok : FrameDecOk h vs.frame_dec
  mark_zero : MarkZero h vs.mark
  lit_mark_zero : LitMarkZero h vs.lit_mark

/-- Existentially witnessed sparse-mode invariant over `luckyArrays` + `M6HdrExt`. -/
@[expose] def LuckySparseInv (F0 : CNF Nat) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  ∃ F_cur, LuckySparseInvW F0 F_cur hp h ext vs

theorem LuckySparseInvW.toInv {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) :
    LuckySparseInv F0 hp h ext vs :=
  ⟨F_cur, hinv⟩

theorem LuckySparseInvW.toLearnClauseSparseInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) :
    LearnClauseSparseInvW F0 F_cur hp h ext vs :=
  ⟨hinv.m6, hinv.lengths.toLearnClauseLengthsOk, hinv.core, hinv.first_red_ok,
    hinv.frame_dec_ok, hinv.lit_mark_zero⟩

theorem LuckySparseInvW.toReduceInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) :
    ReduceInvW F0 F_cur hp h ext vs :=
  hinv.toLearnClauseSparseInvW.toReduceInvW

/-- Updating `h.probing` preserves `LuckySparseInvW`. -/
theorem LuckySparseInvW.set_probing {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) (v : BitVec 64) :
    LuckySparseInvW F0 F_cur hp (h.set_probing v) ext vs := by
  have hslice : ∀ {lit p rem},
      SparseWatchSliceOk F_cur h vs.arena vs.watch_stk lit p rem →
      SparseWatchSliceOk F_cur (h.set_probing v) vs.arena vs.watch_stk lit p rem := by
    intro lit p rem hs
    induction hs with
    | empty => exact .empty
    | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
    | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 h5 ih
  have hc := hinv.core
  exact ⟨hinv.m6, hinv.lengths.set_probing v,
    ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero,
     ⟨hc.arena.len_ok, hc.arena.refs_wf, hc.arena.shrk_term, hc.arena.lits_lt, hc.arena.entails⟩,
     hc.arena_nodup,
     ⟨hc.watches.bounds, hc.watches.pos_off, hc.watches.disjoint, hc.watches.no_sentinel,
      fun l hl => hslice (hc.watches.slices l hl), hc.watches.srch_ok,
      hc.watches.large_pairs_ok⟩,
     hc.last_learned, hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain,
     hc.vals_neg_iff, hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
     hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
     hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv,
     hc.reason_lit_mem⟩,
    hinv.first_red_ok, hinv.frame_dec_ok, hinv.mark_zero, hinv.lit_mark_zero⟩

/-- Updating `h.probing` preserves `LuckySparseInv`. -/
theorem LuckySparseInv.set_probing {F0 : CNF Nat} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInv F0 hp h ext vs) (v : BitVec 64) :
    LuckySparseInv F0 hp (h.set_probing v) ext vs :=
  let ⟨F_cur, hw⟩ := hinv
  ⟨F_cur, hw.set_probing v⟩

/-! ## 5. Factored Postcondition Packages (`LuckyScanPost`, `LuckyPost`) -/

/-- Postcondition package for `kissat_lucky_scan(h, pos_mode, fwd)` over `luckyArrays` +
`M6HdrExt` (`0`/`2`: inconclusive at level `0` with `LuckySparseInv`, `10`: candidate model ready
for extend with `h'.extend_len ≤ h'.extend_cap` via `lengths`, `20`: `F0.Unsat`). -/
structure LuckyScanPost (F0 : CNF Nat) (hp : BitVec 64) (h h' : FullHdr)
    (ext' : List (BitVec 64)) (vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  m6 : M6Geom hp ext'
  lengths : LuckyLengthsOk h' vs'
  ret_cases : r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  unsat_of_20 : r = 20#64 → F0.Unsat
  on_02 : r = 0#64 ∨ r = 2#64 → LuckySparseInv F0 hp h' ext' vs' ∧ h'.cur_level = 0#64

/-- Postcondition package for top-level `kissat_lucky(h)` over `luckyArrays` + `M6HdrExt`:
extends `LuckyScanPost` with `probing = 0#64`. -/
structure LuckyPost (F0 : CNF Nat) (hp : BitVec 64) (h h' : FullHdr)
    (ext' : List (BitVec 64)) (vs' : ArrVals) (r : BitVec 64) : Prop extends
    LuckyScanPost F0 hp h h' ext' vs' r where
  probing_zero : h'.probing = 0#64

end LeanQbe.T.Examples.Kissat.Spec.Lucky
