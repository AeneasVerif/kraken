/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Forward Subsumption & Strengthening Invariants (`Spec.Forward.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), Option D header frame relations (`FullHdr.CfgEq`),
small-footprint bounds structures, and literal-mark / level-0 value soundness predicates shared by
the `9` per-function specifications under `Spec/Forward/*.lean`, reusing the canonical arena,
watch, and witness invariants from `Spec.Dense.Base`.

Zero `Spec` function contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `19`-array transitive footprint of `kissat_remove_duplicated_binaries`
(`watch_vec`, `watch_stk`, `lit_mark`, `flags`, `values` + `Clause.assign_unit`;
`arena`, `mark`, `last_learned`, `tarjan_mark` framed out). -/
@[expose] def dedupBinsArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .watch_vec, .watch_stk, .phases, .phases_target, .phases_best, .heap, .pos,
   .q_stamp, .score, .q_prev, .q_next]

/-- Exact `24`-array transitive footprint of `kissat_forward_check_clause`
(`Dense.denseUnitArrs` + `lit_mark`, `tmp_lits`, `wsort`, `glue_used`, `work_stk2`;
`red_refs`, `tarjan_mark`, `last_learned`, `mark`, `scratch_buf` framed out). -/
@[expose] def checkClauseArrs : List ArrayFieldTag :=
  denseUnitArrs ++ [.lit_mark, .tmp_lits, .wsort, .glue_used, .work_stk2]

/-- Exact `26`-array transitive footprint of `kissat_forward_subsume_during_elimination`
(`checkClauseArrs` + `red_refs`, `scratch_buf`; `tarjan_mark`, `last_learned`, `mark`
framed out). -/
@[expose] def forwardSubArrs : List ArrayFieldTag :=
  checkClauseArrs ++ [.red_refs, .scratch_buf]

/-! ## 2. Pure Literal-Mark & Level-0 Value Soundness Invariants -/

/-- All literal marks `lit_mark[0 ..< 2 * max_vars)` are cleared to `0#8`. -/
@[expose] def LitMarksClear (max_vars : Nat) (lm : List (BitVec 8)) : Prop :=
  ∀ l < 2 * max_vars, lm[l]?.getD 0#8 = 0#8

/-- Pure `values`-only level-0 soundness projection for read-only-`values` functions
(`kissat_forward_scan_literal`) that do not touch `trail`, `level`, or `reason`. -/
structure Level0ValsSound (F_cur : List (List Nat)) (cur_vars : Nat)
    (vals : List (BitVec 8)) : Prop where
  domain : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8
  false_sound : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])

/-! ## 3. Small-Footprint Capacity & Array-Length Bounds -/

/-- Additional capacity bounds for `Forward` functions touching `red_refs` and `scratch_buf`
(`kissat_forward_subsume_during_elimination`). -/
structure ForwardCapBounds (h : FullHdr) : Prop where
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound

/-- Small-footprint `3`-array bounds for `kissat_forward_flush_large` (`sparse` and `dense`). -/
structure FlushLargeOk (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  wsort_len : wsort.length = 2 * h.max_vars.toNat

/-- Small-footprint `7`-array bounds for dense-mode roundtrip transitions (`sparse` and `dense`). -/
structure DenseRoundtripOk (h : FullHdr) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (lm : List (BitVec 8)) (wvec wstk wsort scr : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  lvl_len : lvl.length = h.max_vars.toNat
  lm_len : lm.length = 2 * h.max_vars.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  wsort_len : wsort.length = 2 * h.max_vars.toNat
  scr_len : scr.length = h.scratch_cap.toNat

/-- Small-footprint `5`-array bounds for `kissat_forward_reconnect_irredundant` (`dense`). -/
structure ReconnectIrredOk (h : FullHdr) (vals : List (BitVec 8))
    (fl ar wvec wstk wsort : List (BitVec 32)) : Prop where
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
  wsort_len : wsort.length = 2 * h.max_vars.toNat
  dense_nz : h.dense_mode ≠ 0#64

/-- Small-footprint `7`-array bounds for `kissat_forward_scan_literal` (`dense`). -/
structure ScanLitOk (h : FullHdr) (vals lm : List (BitVec 8))
    (fl ar wvec wstk occ : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  lm_len : lm.length = 2 * h.max_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  occ_len : occ.length = 2 * h.max_vars.toNat
  dense_nz : h.dense_mode ≠ 0#64

/-- Small-footprint `6`-array bounds for `kissat_forward_connect_subsumer` (`dense`). -/
structure ConnectSubsumerOk (h : FullHdr)
    (fl ar wvec wstk wsort occ : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  fl_len : fl.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  wsort_len : wsort.length = 2 * h.max_vars.toNat
  occ_len : occ.length = 2 * h.max_vars.toNat
  dense_nz : h.dense_mode ≠ 0#64

/-- Small-footprint `5`-array bounds for `kissat_forward_collect_and_sort`. -/
structure CollectSortOk (h : FullHdr) (vals : List (BitVec 8))
    (fl ar rr scr : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  ar_len : ar.length = h.arena_cap.toNat
  rr_len : rr.length = h.red_cap.toNat
  scr_len : scr.length = h.scratch_cap.toNat

/-! ## 4. Option D Header Frame & Watch-Arena Congruence Helpers -/

/-- Wide-footprint `Forward` header frame (`remove_duplicated_binaries`, `check_clause`,
`subsume_during_elimination`): preserves `DenseHdrFrame` (Option D `h'.cfg = h.cfg` plus untouched
length/cursor/DIMACS words), `arena_len`, `fuel`, `dense_mode`, and `cur_level = 0#64`. -/
structure ForwardDenseFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  first_reducible : h'.first_reducible = h.first_reducible
  fuel : h'.fuel = h.fuel
  dense_mode : h'.dense_mode = h.dense_mode
  cur_level_zero : h'.cur_level = 0#64

end LeanQbe.T.Examples.Kissat.Spec.Forward
