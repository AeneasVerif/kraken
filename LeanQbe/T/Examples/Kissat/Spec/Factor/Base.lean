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
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared BVA Factoring Invariants, Footprints & Frame Helpers (`Spec.Factor.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), header bounds/updaters, BVA step-matrix
invariants, and `FactorWitnessInv` shared by the `15` per-function specifications under
`Spec/Factor/*.lean` (`0` `: Spec` definitions, `0` theorems, `0` `Src.*` / `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `1`-array footprint of `kissat_factor_count_literal_degree`. -/
@[expose] def factorCountDegArrs : List ArrayFieldTag :=
  [.watch_vec]

/-- Exact `2`-array footprint of factor candidate checks (`[.values, .flags]`). -/
@[expose] def factorHasCandsArrs : List ArrayFieldTag :=
  [.values, .flags]

/-- Exact `2`-array footprint of `kissat_factor_match_large`. -/
@[expose] def factorMatchLargeArrs : List ArrayFieldTag :=
  [.lit_mark, .arena]

/-- Exact `3`-array footprint of `kissat_factor_pick_candidate`. -/
@[expose] def factorPickCandArrs : List ArrayFieldTag :=
  [.repr, .wsort, .work_stk1]

/-- Exact `4`-array footprint of `kissat_factor_update_literal`. -/
@[expose] def factorUpdLitArrs : List ArrayFieldTag :=
  [.watch_vec, .repr, .tarjan_mark, .tarjan_reach]

/-- Exact `6`-array footprint of `kissat_factor_filter_row`. -/
@[expose] def factorFilterRowArrs : List ArrayFieldTag :=
  [.lit_mark, .watch_vec, .repr, .arena, .watch_stk, .scratch_buf]

/-- Exact `10`-array transitive footprint of `kissat_factor_connect_clauses`. -/
@[expose] def factorConnectArrs : List ArrayFieldTag :=
  [ .values, .flags, .watch_vec, .repr, .arena, .watch_stk
  , .wsort, .work_stk1, .work_stk2, .tarjan_mark ]

/-- Exact `11`-array footprint of `kissat_factor_scan_candidates`. -/
@[expose] def factorScanArrs : List ArrayFieldTag :=
  [ .values, .lit_mark, .flags, .watch_vec, .repr, .arena, .watch_stk
  , .wsort, .work_stk1, .work_stk2, .scratch_buf ]

/-- Exact `25`-array transitive footprint of `kissat_factor_commit`. -/
@[expose] def factorCommitArrs : List ArrayFieldTag :=
  [ .values, .mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits
  , .watch_vec, .repr, .arena, .watch_stk
  , .phases, .phases_target, .phases_best, .walk_best
  , .heap, .pos, .q_prev, .q_next, .q_stamp, .wsort, .score, .glue_used, .scratch_buf ]

/-- Exact `28`-array transitive footprint of `kissat_factor_try_literal`. -/
@[expose] def factorTryLitArrs : List ArrayFieldTag :=
  [ .values, .mark, .lit_mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits
  , .watch_vec, .repr, .arena, .watch_stk
  , .phases, .phases_target, .phases_best, .walk_best
  , .heap, .pos, .q_prev, .q_next, .q_stamp
  , .wsort, .work_stk1, .work_stk2, .score, .glue_used, .scratch_buf ]

/-- Exact `30`-array transitive footprint of `kissat_factor` (in canonical `ArrayFieldTag.all`
order). -/
@[expose] def factorAllArrs : List ArrayFieldTag :=
  [ .values, .mark, .lit_mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits
  , .watch_vec, .repr, .arena, .watch_stk
  , .phases, .phases_target, .phases_best, .walk_best
  , .heap, .pos, .q_prev, .q_next, .q_stamp
  , .wsort, .work_stk1, .work_stk2, .tarjan_mark, .tarjan_reach, .score, .glue_used
  , .scratch_buf ]

/-! ## 2. Exact `FullHdr` Bounds & Updaters (Preserve `FullHdr.cfg` by `rfl`) -/

/-- Canonical header bounds needed across BVA factoring operations. -/
structure FactorHdrBounds (h : FullHdr) : Prop extends DenseHdrBounds h where
  scratch_cap_lt : h.scratch_cap.toNat < 2 * dimacsBound

/-- Exact `FullHdr` update of `kissat_factor_commit`. -/
@[expose] noncomputable def factorCommitHdr (h : FullHdr)
    (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
      rsz' : BitVec 64) : FullHdr :=
  let h1 := (h.set_cur_vars cv').set_arena_len al'
  let h2 := ((h1.set_arena_garbage ag').set_wlen wl').set_wusable wu'
  let h3 := ((h2.set_trail_end te').set_unassigned unass').set_unflushed unfl'
  let h4 := ((h3.set_num_irred ni').set_num_binary nb').set_heap_len hl'
  let h5 := ((h4.set_q_first qf').set_q_last ql').set_inconsistent inc'
  ((h5.set_oom oom').set_bva_cnt bva').set_res_sz rsz'

/-- Exact `FullHdr` update of `kissat_factor_try_literal`. -/
@[expose] noncomputable def factorTryLitHdr (h : FullHdr)
    (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
      asz' rsz' : BitVec 64) : FullHdr :=
  (factorCommitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
    inc' oom' bva' rsz').set_ant_sz asz'

/-- Exact `FullHdr` update of `kissat_factor`. -/
@[expose] noncomputable def factorAllHdr (h : FullHdr)
    (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
      qcs' qsi' qss' asz' rsz' : BitVec 64) : FullHdr :=
  let h1 := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl'
    qf' ql' inc' oom' bva' asz' rsz'
  ((h1.set_q_cur_stamp qcs').set_q_search_idx qsi').set_q_search_stamp qss'

/-! ## 3. Pure Arithmetic & BVA Scratch Matrix Invariants -/

/-- Maximum number of BVA factoring steps supported for scratch capacity `cap`. -/
@[expose] def factorStepsCap (cap : Nat) : Nat :=
  if 131072 ≤ cap then 4096
  else if 32768 ≤ cap then 1024
  else if 8192 ≤ cap then 256
  else if 1024 ≤ cap then 64
  else if 256 ≤ cap then 32
  else if 64 ≤ cap then 8
  else 0

/-- Bit-set line count `ceil(n / 32)` returned by `kissat_factor_clause_lines(n)`. -/
@[expose] def factorClauseLines (n : BitVec 64) : BitVec 64 :=
  if n = 0#64 then 0#64 else (n + 31#64) >>> 5#64

/-- All variable marks (`h.mark`) are zero. -/
@[expose] def MrkZero (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8

/-- All literal marks (`h.lit_mark`) are zero. -/
@[expose] def LmZero (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8

/-- Level-0 solver witness invariant with 1-word BVA watches (`FactorWatchesInv`). -/
structure FactorWitnessInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  cur_level_zero : h.cur_level = 0#64
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  arena : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  watches : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    vs.arena vs.watch_vec vs.watch_stk
  trail_lits_lt : ∀ i < h.trail_end.toNat,
    (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  trail_vars_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j
  vals_domain : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 255#8
  vals_neg_iff : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 0xFF#8 ↔ vs.values[l ^^^ 1]?.getD 0#8 = 1#8
  trail_vals_true : ∀ i < h.trail_end.toNat,
    vs.values[(vs.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
  vals_lvl_zero : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0
  vals_level0_sound : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  trail_pos_inv : ∀ i < h.trail_end.toNat,
    (vs.trail_pos[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i
  vals_level0_rsn_none : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    vs.reason[l / 2]?.getD 4294967295#32 = 4294967295#32
  srch_ok : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena

theorem FactorWitnessInv.lvl_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hf : FactorWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 :=
  hf.vals_lvl_zero _ (hf.trail_lits_lt i hi) (hf.trail_vals_true i hi)

theorem FactorWitnessInv.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hf : FactorWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  hf.vals_level0_sound _ (hf.trail_lits_lt i hi) (hf.trail_vals_true i hi)

theorem FactorWitnessInv.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hf : FactorWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 4294967295#32 = 4294967295#32 :=
  hf.vals_level0_rsn_none _ (hf.trail_lits_lt i hi) (hf.trail_vals_true i hi)

/-- Well-formedness of a raw entry in a row buffer passed to `kissat_factor_scan_candidates`. -/
@[expose] def FactorScanEntryOk (cur_vars alen : Nat) (ar : List (BitVec 32))
    (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    (w &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars
  else
    w.toNat ∈ arenaClauseRefs ar alen ∧ arenaClauseGarb ar w.toNat = false

/-- Well-formedness of a committed row-matrix entry (`Step7RowRefOk`). -/
@[expose] def FactorRowRefOk (cur_vars max_vars alen : Nat) (ar : List (BitVec 32))
    (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    (w &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars
  else
    w.toNat ∈ arenaClauseRefs ar alen ∧
    arenaClauseSize ar w.toNat ≤ max_vars ∧
    ∀ l ∈ arenaClauseLits ar w.toNat, l < 2 * cur_vars

/-- Soundness of one entry `entry` in the BVA quotient row for factor literal `f0` with residual
clause `res`. -/
@[expose] def FactorRowEntryOk (F_cur : List (List Nat)) (cur_vars alen : Nat)
    (ar : List (BitVec 32)) (f0 : Nat) (entry : BitVec 32) (res : List Nat) : Prop :=
  if (entry &&& 0x80000000#32) ≠ 0#32 then
    let q := (entry &&& 0x7FFFFFFF#32).toNat
    q < 2 * cur_vars ∧ res = [q] ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [f0, q])
  else
    entry.toNat ∈ arenaClauseRefs ar alen ∧
    arenaClauseGarb ar entry.toNat = false ∧
    3 ≤ arenaClauseSize ar entry.toNat ∧ arenaClauseSize ar entry.toNat ≤ 5 ∧
    f0 ∈ arenaClauseLits ar entry.toNat ∧
    res.Perm ((arenaClauseLits ar entry.toNat).filter (· != f0)) ∧
    (arenaClauseLits ar entry.toNat).Perm (f0 :: res)

/-- BVA step-matrix invariant over `vs.scratch_buf` for `step` rows bounded by `bump`. -/
@[expose] def FactorBvaMatrixInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (step bump : Nat) : Prop :=
  let sc := factorStepsCap h.scratch_cap.toNat
  let sb := vs.scratch_buf
  0 < sc ∧ 1 ≤ step ∧ step ≤ sc ∧ 4 * sc ≤ bump ∧ bump ≤ h.scratch_cap.toNat ∧
  ∀ r < step,
    let f_r := (sb[r]?.getD 0#32).toNat
    let ro := (sb[sc + r]?.getD 0#32).toNat
    let qn := (sb[2 * sc + r]?.getD 0#32).toNat
    let po := (sb[3 * sc + r]?.getD 0#32).toNat
    f_r < 2 * h.cur_vars.toNat ∧ 4 * sc ≤ ro ∧ 2 ≤ qn ∧ ro + qn ≤ bump ∧
    (0 < r → 4 * sc ≤ po ∧ po + qn ≤ bump) ∧
    ∀ m < qn, ∃ res : List Nat,
      (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
      FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena f_r
        (sb[ro + m]?.getD 0#32) res ∧
      (∀ t ≤ r, (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((sb[t]?.getD 0#32).toNat :: res))) ∧
      (0 < r →
        let pv := (sb[po + m]?.getD 0#32).toNat
        pv < (sb[2 * sc + (r - 1)]?.getD 0#32).toNat ∧
        FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
          (sb[r - 1]?.getD 0#32).toNat
          (sb[(sb[sc + (r - 1)]?.getD 0#32).toNat + pv]?.getD 0#32) res)

/-- Disjointness and monotone row-size layout of the BVA scratch matrix up to `step`. -/
@[expose] def FactorBvaLayout (h : FullHdr) (vs : ArrVals) (step : Nat) : Prop :=
  let sc := factorStepsCap h.scratch_cap.toNat
  let sb := vs.scratch_buf
  (∀ r < step, 0 < r →
    (sb[sc + r]?.getD 0#32).toNat + (sb[2 * sc + r]?.getD 0#32).toNat ≤
      (sb[3 * sc + r]?.getD 0#32).toNat) ∧
  (∀ r r', r < r' → r' < step →
    (sb[2 * sc + r']?.getD 0#32).toNat ≤ (sb[2 * sc + r]?.getD 0#32).toNat ∧
    (sb[sc + r]?.getD 0#32).toNat + (sb[2 * sc + r]?.getD 0#32).toNat ≤
      (sb[sc + r']?.getD 0#32).toNat ∧
    (0 < r →
      (sb[3 * sc + r]?.getD 0#32).toNat + (sb[2 * sc + r]?.getD 0#32).toNat ≤
        (sb[sc + r']?.getD 0#32).toNat))

/-- Post-commit validity of the compacted BVA matrix rows `0..bk`. -/
@[expose] def FactorBvaCommittedOk (h : FullHdr) (vs : ArrVals) (bk : Nat) : Prop :=
  let sc := factorStepsCap h.scratch_cap.toNat
  let sb := vs.scratch_buf
  bk < sc ∧ h.res_sz = BitVec.ofNat 64 bk ∧
  ∀ q ≤ bk,
    (sb[q]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
    let ro := (sb[sc + q]?.getD 0#32).toNat
    let qn := (sb[2 * sc + q]?.getD 0#32).toNat
    ro + qn ≤ h.scratch_cap.toNat ∧
    ∀ qi < qn, FactorRowRefOk h.cur_vars.toNat h.max_vars.toNat h.arena_len.toNat vs.arena
      (sb[ro + qi]?.getD 0#32)

end LeanQbe.T.Examples.Kissat.Spec.Factor
