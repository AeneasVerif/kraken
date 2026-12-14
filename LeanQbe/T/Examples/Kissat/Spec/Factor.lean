/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Canonical Upward-Only Specification Module for `Factor` (`Spec.Factor`)

Coalesced specification module defining `Factor` contracts and `specs` matching `Src.Factor.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena
open Std.Internal.Sat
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

/-- Canonical pure contract for `kissat_factor_steps_cap(cap)`. -/
@[expose] def factorStepsCapSpec : Spec [i64] [i32] :=
  fun (cap, ()) m Q _ =>
    Q (BitVec.ofNat 32 (factorStepsCap cap.toNat), ()) m

/-- Small-footprint contract for `kissat_factor_heap_up(hp, ps, deg, p)`: sifts index `p` up in
`hp[0 ..= p]` while permuting `hp[0 ..= p]`, preserving `hp[(p + 1) ..]` and array lengths. -/
@[expose] def factorHeapUpSpec : Spec [i64, i64, i64, i32] [] :=
  fun (hp, ps, deg, p, ()) m Q _ =>
    ∃ (lim : Nat) (hpa psa dg : List (BitVec 32)) (R : Mem 64 → Prop),
      lim ≤ hpa.length ∧ lim ≤ psa.length ∧ lim ≤ dg.length ∧ lim < 2 ^ 30 ∧
      p.toNat < lim ∧
      (∀ i ≤ p.toNat, (hpa[i]?.getD 0#32).toNat < lim) ∧
      (array (t := i32) hp hpa ⋆ array (t := i32) ps psa ⋆ array (t := i32) deg dg ⋆ R) m ∧
      ∀ (hpa' psa' : List (BitVec 32)) (m' : Mem 64),
        hpa'.length = hpa.length →
        psa'.length = psa.length →
        (∀ i ≤ p.toNat, ∃ j ≤ p.toNat, hpa'[i]? = hpa[j]?) →
        (∀ i, p.toNat < i → hpa'[i]? = hpa[i]?) →
        (array (t := i32) hp hpa' ⋆ array (t := i32) ps psa' ⋆ array (t := i32) deg dg ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_factor_heap_down(hp, ps, deg, p, n)`: sifts index `p`
down in `hp[0 ..< n]` while permuting `hp[0 ..< n]`, preserving `hp[n ..]` and array
lengths. -/
@[expose] def factorHeapDownSpec : Spec [i64, i64, i64, i32, i32] [] :=
  fun (hp, ps, deg, p, n, ()) m Q _ =>
    ∃ (lim : Nat) (hpa psa dg : List (BitVec 32)) (R : Mem 64 → Prop),
      lim ≤ hpa.length ∧ lim ≤ psa.length ∧ lim ≤ dg.length ∧ lim < 2 ^ 30 ∧
      p.toNat < n.toNat ∧ n.toNat ≤ lim ∧
      (∀ i < n.toNat, (hpa[i]?.getD 0#32).toNat < lim) ∧
      (array (t := i32) hp hpa ⋆ array (t := i32) ps psa ⋆ array (t := i32) deg dg ⋆ R) m ∧
      ∀ (hpa' psa' : List (BitVec 32)) (m' : Mem 64),
        hpa'.length = hpa.length →
        psa'.length = psa.length →
        (∀ i < n.toNat, ∃ j < n.toNat, hpa'[i]? = hpa[j]?) →
        (∀ i, n.toNat ≤ i → hpa'[i]? = hpa[i]?) →
        (array (t := i32) hp hpa' ⋆ array (t := i32) ps psa' ⋆ array (t := i32) deg dg ⋆ R) m' →
        Q () m'

/-- Small-footprint `10`-array (`factorConnectArrs`) contract for
`kissat_factor_connect_clauses(h)`: flushes large watches into 1-word BVA occurrence format and
re-indexes active literal clauses, preserving `values` and `arena` while updating `h` via
`factorFlushHdr`. -/
@[expose] def factorConnectClausesSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorConnectArrs vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      WatchLevel0ValsSound F_cur h.cur_vars.toNat vs.values ∧
      (Eq (h.At hp) ⋆ ArrSet h factorConnectArrs vs ⋆ R) m ∧
      ∀ (wlen' wu' oom' : BitVec 64)
        (fl' wvec' rp' wstk' ws' ws1' ws2' tm' : List (BitVec 32)) (m' : Mem 64),
        let h' := (factorFlushHdr h wlen' wu').set_oom oom'
        let vs' := (((((((vs.set .flags fl').set .watch_vec wvec').set .repr rp').set
          .watch_stk wstk').set .wsort ws').set .work_stk1 ws1').set
          .work_stk2 ws2').set .tarjan_mark tm'
        FactorHdrBounds h' →
        ArrLensOk h' factorConnectArrs vs' →
        FactorWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          vs'.arena vs'.watch_vec vs'.watch_stk →
        (Eq (h'.At hp) ⋆ ArrSet h' factorConnectArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `11`-array (`factorScanArrs`) contract for
`kissat_factor_scan_candidates(h, row_off, cur_qn, init_lits)`: collects distinct unassigned
active candidate literals bounded by `init_lits` into `work_stk1`, restoring `lit_mark` and
`arena` to their entry values and updating `h.ant_sz`. -/
@[expose] def factorScanCandidatesSpec : Spec [i64, i32, i32, i64] [i32] :=
  fun (hp, row_off, cur_qn, init_lits, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorScanArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 0xFE#8) = 0#8) ∧
      row_off.toNat + cur_qn.toNat ≤ h.scratch_cap.toNat ∧
      (∀ i < cur_qn.toNat,
        FactorScanEntryOk h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[row_off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m ∧
      ∀ (ncntd : BitVec 32) (ar' ws' ws1' ws2' : List (BitVec 32)) (ant' : BitVec 64)
        (m' : Mem 64),
        let h' := h.set_ant_sz ant'
        let vs' := (((vs.set .arena ar').set .wsort ws').set .work_stk1 ws1').set
          .work_stk2 ws2'
        ArrLensOk h' factorScanArrs vs' →
        (∀ i < h.arena_cap.toNat,
          ar'[i]? = vs.arena[i]? ∨
          (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
            ar'[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) →
        ncntd.toNat ≤ 2 * h.max_vars.toNat →
        (∀ i < ncntd.toNat,
          (ws1'[i]?.getD 0#32).toNat ≤ init_lits.toNat ∧
          (ws1'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorScanArrs vs' ⋆ R) m' →
        Q (ncntd, ()) m'

/-- Small-footprint `3`-array (`factorPickCandArrs`: `repr`, `wsort`, `work_stk1`) contract
for `kissat_factor_pick_candidate(h, ncntd, f0)`: picks the best scored candidate in
`work_stk1[0 ..< ncntd]` (or `0xFFFFFFFF#32`) while zeroing `wsort` entries, leaving `repr`
and `work_stk1` unchanged. -/
@[expose] def factorPickCandidateSpec : Spec [i64, i32, i32] [i32] :=
  fun (hp, ncntd, f0, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h factorPickCandArrs vs ∧
      f0.toNat < 2 * h.cur_vars.toNat ∧
      ncntd.toNat ≤ 2 * h.max_vars.toNat ∧
      (∀ i < ncntd.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorPickCandArrs vs ⋆ R) m ∧
      ∀ (best : BitVec 32) (ws' : List (BitVec 32)) (m' : Mem 64),
        let vs' := vs.set .wsort ws'
        ws'.length = 2 * h.max_vars.toNat →
        (best = 0xFFFFFFFF#32 ∨ best.toNat < 2 * h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ ArrSet h factorPickCandArrs vs' ⋆ R) m' →
        Q (best, ()) m'

/-- Small-footprint `6`-array (`factorFilterRowArrs`) contract for
`kissat_factor_filter_row(h, row_off, nrow_off, par_off, cur_qn, best_lit)`: filters clauses
containing both the current quotient literals and `best_lit` into `scratch_buf[nrow_off ..)`
with parent indices in `scratch_buf[par_off ..)`, restoring `arena`, `lit_mark`, `watch_vec`,
`watch_stk`, and `repr` verbatim and updating `h.ant_sz`. -/
@[expose] def factorFilterRowSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun (hp, row_off, nrow_off, par_off, cur_qn, best_lit, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (step bump : Nat)
      (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorFilterRowArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      0 < factorStepsCap h.scratch_cap.toNat ∧
      1 ≤ step ∧ step < factorStepsCap h.scratch_cap.toNat ∧
      row_off.toNat =
        (vs.scratch_buf[factorStepsCap h.scratch_cap.toNat + (step - 1)]?.getD 0#32).toNat ∧
      cur_qn.toNat =
        (vs.scratch_buf[2 * factorStepsCap h.scratch_cap.toNat + (step - 1)]?.getD 0#32).toNat ∧
      nrow_off.toNat = bump ∧ nrow_off.toNat ≤ par_off.toNat ∧
      par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat ∧
      best_lit.toNat < 2 * h.cur_vars.toNat ∧
      FactorBvaMatrixInv F_cur h vs step bump ∧
      (∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8) ∧
      (∀ r < step,
        (vs.lit_mark[(vs.scratch_buf[r]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorFilterRowArrs vs ⋆ R) m ∧
      ∀ (new_qn : BitVec 32) (sb' : List (BitVec 32)) (ant' : BitVec 64) (m' : Mem 64),
        let h' := h.set_ant_sz ant'
        let vs' := vs.set .scratch_buf sb'
        let max_new := par_off.toNat - nrow_off.toNat
        sb'.length = h.scratch_cap.toNat →
        new_qn.toNat ≤ max_new →
        (∀ idx < h.scratch_cap.toNat,
          ¬ (nrow_off.toNat ≤ idx ∧ idx < nrow_off.toNat + max_new) →
          ¬ (par_off.toNat ≤ idx ∧ idx < par_off.toNat + max_new) →
          sb'[idx]? = vs.scratch_buf[idx]?) →
        (∀ nm < new_qn.toNat,
          let pi := (sb'[par_off.toNat + nm]?.getD 0#32).toNat
          let nw := sb'[nrow_off.toNat + nm]?.getD 0#32
          pi < cur_qn.toNat ∧
          ∃ res : List Nat,
            (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
            FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
              (vs.scratch_buf[step - 1]?.getD 0#32).toNat
              (vs.scratch_buf[row_off.toNat + pi]?.getD 0#32) res ∧
            FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
              best_lit.toNat nw res ∧
            (∀ t < step, (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res))) ∧
            (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit.toNat :: res))) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorFilterRowArrs vs' ⋆ R) m' →
        Q (new_qn, ()) m'

/-- Small-footprint `25`-array (`factorCommitArrs`) contract for
`kissat_factor_commit(h, best_k)`: either aborts cleanly preserving solver soundness or introduces
a fresh BVA variable, emits new `[2*fv, f_i]` / `[2*fv+1, C \ {flit}]` clauses, compacts
rows `0..best_k`, deletes old binaries, unwatches old large clauses, and establishes
`FactorBvaCommittedOk`. -/
@[expose] def factorCommitSpec : Spec [i64, i32] [.bool] :=
  fun (hp, best_k, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (bump : Nat)
      (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorCommitArrs vs ∧
      FactorWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      MrkZero h vs ∧
      h.dense_mode ≠ 0#64 ∧
      1 ≤ best_k.toNat ∧ best_k.toNat < factorStepsCap h.scratch_cap.toNat ∧
      FactorBvaMatrixInv F_cur h vs (best_k.toNat + 1) bump ∧
      FactorBvaLayout h vs (best_k.toNat + 1) ∧
      h.res_sz = BitVec.ofNat 64 best_k.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool)
        (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
          rsz' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := factorCommitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl'
          qf' ql' inc' oom' bva' rsz'
        FactorHdrBounds h' →
        ArrLensOk h' factorCommitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        MrkZero h' vs' →
        h'.dense_mode ≠ 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ok = true →
          h'.cur_vars.toNat = h.cur_vars.toNat + 1 ∧
          FactorBvaCommittedOk h' vs' best_k.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `28`-array (`factorTryLitArrs`) contract for
`kissat_factor_try_literal(h, f0, init_cv)`: tries bounded-variable addition starting from root
literal `f0`, clearing temporary marks and returning `true` iff `kissat_factor_commit`
succeeded with a strictly increased variable count and valid `FactorBvaCommittedOk` rows. -/
@[expose] def factorTryLiteralSpec : Spec [i64, i32, i64] [.bool] :=
  fun (hp, f0, _init_cv, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorTryLitArrs vs ∧
      FactorWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      MrkZero h vs ∧ LmZero h vs ∧
      h.dense_mode ≠ 0#64 ∧
      f0.toNat < 2 * h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool)
        (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
          asz' rsz' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
          inc' oom' bva' asz' rsz'
        FactorHdrBounds h' →
        ArrLensOk h' factorTryLitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ok = true →
          h.cur_vars.toNat < h'.cur_vars.toNat ∧
          ∃ bk, FactorBvaCommittedOk h' vs' bk) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `4`-array (`factorUpdLitArrs`: `watch_vec`, `repr`, `tarjan_mark`,
`tarjan_reach`) contract for `kissat_factor_update_literal(h, fheap, fpos, deg, cur_nl,
hsz_tl)`: recomputes literal `tl`'s degree from `watch_vec`, updates `deg[tl]`, inserts or
re-heaps `tl` in `(fheap, fpos)`, and preserves header, `watch_vec`, and literal bounds over
the new heap prefix `[0 ..< hsz')`. -/
@[expose] def factorUpdateLiteralSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hp, fp_hp, fp_ps, fp_deg, cur_nl, hsz_tl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let hsz := (hsz_tl >>> 32#64).setWidth 32
      let tl := hsz_tl.setWidth 32
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h factorUpdLitArrs vs ∧
      fp_hp = h.tarjan_mark ∧ fp_ps = h.tarjan_reach ∧ fp_deg = h.repr ∧
      cur_nl.toNat = 2 * h.cur_vars.toNat ∧
      tl.toNat < 2 * h.cur_vars.toNat ∧
      hsz.toNat ≤ 2 * h.cur_vars.toNat ∧
      (∀ i < hsz.toNat, (vs.tarjan_mark[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorUpdLitArrs vs ⋆ R) m ∧
      ∀ (hsz' : BitVec 32) (rp' tm' tr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := ((vs.set .repr rp').set .tarjan_mark tm').set .tarjan_reach tr'
        ArrLensOk h factorUpdLitArrs vs' →
        hsz'.toNat ≤ 2 * h.cur_vars.toNat →
        (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ ArrSet h factorUpdLitArrs vs' ⋆ R) m' →
        Q (hsz', ()) m'

/-- Small-footprint `30`-array (`factorAllArrs`) contract for `kissat_factor(h, budget)`: runs
the dense-mode BVA factoring heap loop, flushes large watches back into standard dense format,
and returns `1#64` while preserving `Level0WitnessInv`, `ArenaVarsNodup`, zeroed marks, and
monotone `cur_vars`, `trail_end`, `arena_len`, and `arenaClauseRefs`. -/
@[expose] def factorSpec : Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorAllArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      MrkZero h vs ∧ LmZero h vs ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h factorAllArrs vs ⋆ R) m ∧
      ∀ (res : BitVec 64)
        (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
          qcs' qsi' qss' asz' rsz' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
          inc' oom' bva' qcs' qsi' qss' asz' rsz'
        FactorHdrBounds h' →
        ArrLensOk h' factorAllArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        res = 1#64 →
        (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' →
        Q (res, ()) m'

/-- Canonical pure contract for `kissat_factor_clause_lines(n)`. -/
@[expose] def factorClauseLinesSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    Q (factorClauseLines n, ()) m

/-- Small-footprint `1`-array (`watch_vec`) read-only contract for
`kissat_factor_count_literal_degree(h, lit)`. -/
@[expose] def factorCountLitDegSpec : Spec [i64, i32] [i32] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      ArrLensOk h factorCountDegArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h factorCountDegArrs vs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat), ()) m

/-- Small-footprint `2`-array (`lit_mark`, `arena`) read-only contract for
`kissat_factor_match_large(h, cur_cr, next_lit, d_ref)`. -/
@[expose] def factorMatchLargeSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, cur_cr, next_lit, d_ref, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (res : List Nat)
      (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h factorMatchLargeArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      cur_cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cur_cr.toNat = false ∧
      d_ref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      res.Nodup ∧ (∀ l ∈ res, l < 2 * h.cur_vars.toNat) ∧
      arenaClauseSize vs.arena cur_cr.toNat = res.length + 1 ∧
      (∀ l < 2 * h.cur_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) ≠ 0#8 → l ∈ res) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorMatchLargeArrs vs ⋆ R) m ∧
      (∀ r : Bool,
        (r = true →
          arenaClauseGarb vs.arena d_ref.toNat = false ∧
          (vs.arena[d_ref.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
          arenaClauseSize vs.arena d_ref.toNat = arenaClauseSize vs.arena cur_cr.toNat ∧
          next_lit.toNat ∈ arenaClauseLits vs.arena d_ref.toNat ∧
          (arenaClauseLits vs.arena d_ref.toNat).Perm (next_lit.toNat :: res) ∧
          res.Perm ((arenaClauseLits vs.arena d_ref.toNat).filter (· != next_lit.toNat)) ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause (next_lit.toNat :: res))) →
        Q (r, ()) m)

/-- Canonical `14`-function specification table for `Src.Factor.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_factor_steps_cap", [i64], [i32], factorStepsCapSpec, true⟩
  , ⟨"kissat_factor_clause_lines", [i64], [i64], factorClauseLinesSpec, true⟩
  , ⟨"kissat_factor_heap_up", [i64, i64, i64, i32], [], factorHeapUpSpec, true⟩
  , ⟨"kissat_factor_heap_down", [i64, i64, i64, i32, i32], [], factorHeapDownSpec, true⟩
  , ⟨"kissat_factor_count_literal_degree", [i64, i32], [i32], factorCountLitDegSpec, true⟩
  , ⟨"kissat_factor_connect_clauses", [i64], [], factorConnectClausesSpec, true⟩
  , ⟨"kissat_factor_match_large", [i64, i32, i32, i32], [.bool], factorMatchLargeSpec, true⟩
  , ⟨"kissat_factor_scan_candidates", [i64, i32, i32, i64], [i32],
      factorScanCandidatesSpec, true⟩
  , ⟨"kissat_factor_pick_candidate", [i64, i32, i32], [i32], factorPickCandidateSpec, true⟩
  , ⟨"kissat_factor_filter_row", [i64, i32, i32, i32, i32, i32], [i32],
      factorFilterRowSpec, true⟩
  , ⟨"kissat_factor_commit", [i64, i32], [.bool], factorCommitSpec, true⟩
  , ⟨"kissat_factor_try_literal", [i64, i32, i64], [.bool], factorTryLiteralSpec, true⟩
  , ⟨"kissat_factor_update_literal", [i64, i64, i64, i64, i64, i64], [i32],
      factorUpdateLiteralSpec, true⟩
  , ⟨"kissat_factor", [i64, i64], [i64], factorSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Factor
