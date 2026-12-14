/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Substitute` (`Spec.Substitute`)

Coalesced specification module defining `Substitute` contracts and `specs` matching
`Src.Substitute.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Substitute

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena

/-! ## 1. Exact Transitive Array Footprints -/

/-- Exact `5`-array footprint of `kissat_tarjan_pop_scc`. -/
@[expose] public def tarjanPopArrs : List ArrayFieldTag :=
  [.repr, .shrink_stk, .work_stk1, .tarjan_mark, .tarjan_reach]

/-- Exact `10`-array transitive footprint of `kissat_determine_representatives`. -/
@[expose] public def tarjanSccArrs : List ArrayFieldTag :=
  [.flags, .watch_vec, .repr, .watch_stk, .shrink_stk, .wsort, .work_stk1, .work_stk2,
   .tarjan_mark, .tarjan_reach]

/-- Exact `25`-array transitive footprint of `kissat_substitute_eliminate_vars`. -/
@[expose] public def substElimArrs : List ArrayFieldTag :=
  denseUnitArrs ++
    [.repr, .shrink_stk, .wsort, .delayed, .extend_stk, .glue_used]

/-- Exact `26`-array transitive footprint of `kissat_substitute_binaries`. -/
@[expose] public def substBinsArrs : List ArrayFieldTag :=
  denseUnitArrs ++
    [.lit_mark, .repr, .wsort, .shrink_stk, .glue_used, .delayed, .scratch_buf]

/-- Exact `27`-array transitive footprint of `kissat_substitute_clauses`. -/
@[expose] public def substClausesArrs : List ArrayFieldTag :=
  denseUnitArrs ++
    [.lit_mark, .repr, .wsort, .work_stk1, .tarjan_mark, .glue_used,
     .delayed, .scratch_buf]

/-- Exact `32`-array transitive footprint of `kissat_substitute`. -/
@[expose] public def substArrs : List ArrayFieldTag :=
  denseUnitArrs ++ [.lit_mark, .repr, .shrink_stk, .wsort, .work_stk1,
    .work_stk2, .tarjan_mark, .tarjan_reach, .glue_used, .last_learned, .delayed, .extend_stk,
    .scratch_buf]

/-! ## 2. Header Capacity Bounds & Option D Frame Relation -/

/-- Header capacity and cursor bounds required across `Substitute` functions (`DenseHdrBounds`,
`DenseM6CapBounds`, `tmp_len`, `min_clr_len`, `extend_cap`, and `extend_len ≤ extend_cap`). -/
public structure SubstHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  caps : DenseM6CapBounds h
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat

/-- Option D header frame preserved across `kissat_substitute_eliminate_vars` and
`kissat_substitute` (like `DenseHdrFrame`, allowing `extend_len` to grow within `extend_cap`). -/
public structure SubstHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val

/-! ## 3. Pure Representative, Unit, Mark & Sparse Invariants -/

/-- Partial representative soundness during Tarjan SCC discovery
(`repr[l] ≠ 0xFFFFFFFF → l ↔ r`). -/
@[expose] public def PartialReprInv (F_cur : List (List Nat)) (cur_vars : Nat)
    (repr : List (BitVec 32)) : Prop :=
  ∀ l < 2 * cur_vars,
    let rv := repr[l]?.getD 0xFFFFFFFF#32
    rv ≠ 0xFFFFFFFF#32 → rv.toNat < 2 * cur_vars ∧ LitEquiv (cnfOfClauses F_cur) l rv.toNat

/-- Complete literal-equivalence representative invariant (`∀ l < 2 * cur_vars, l ↔ repr[l]`). -/
@[expose] public def ReprEquiv (F_cur : List (List Nat)) (cur_vars : Nat)
    (repr : List (BitVec 32)) : Prop :=
  ∀ l < 2 * cur_vars,
    let r := (repr[l]?.getD 0#32).toNat
    r < 2 * cur_vars ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l, r ^^^ 1]) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1, r])

/-- Soundness of collected SCC units in `units[0 ..< n)`. -/
@[expose] public def UnitsSoundInv (F_cur : List (List Nat)) (cur_vars : Nat)
    (units : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ i < n,
    let u := (units[i]?.getD 0#32).toNat
    u < 2 * cur_vars ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [u])

/-- Cleared literal mark table (`lit_mark[0 ..< 2 * max_vars] = 0`). -/
@[expose] public def LitMarkZero (h : FullHdr) (lm : List (BitVec 8)) : Prop :=
  ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 = 0#8

/-- Cleared `tarjan_mark` table on active literal range (`0 ..< 2 * cur_vars`). -/
@[expose] public def TmkZero (cur_vars : Nat) (tmk : List (BitVec 32)) : Prop :=
  ∀ l < 2 * cur_vars, tmk[l]?.getD 0#32 = 0#32

/-- Level-`0` sparse core invariant (`CoreWitnessInv`, `cur_level = 0`, `ArenaVarsNodup`,
`dense_mode = 0`), without `lit_mark` or `last_learned` (for `kissat_substitute_eliminate_vars`).
-/
public structure SubstCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  witness : CoreWitnessInv F0 F_cur h vs
  cur_level_zero : h.cur_level = 0#64
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  dense_zero : h.dense_mode = 0#64

/-- Level-`0` rewrite sparse invariant (`SubstCoreInvW` + `LitMarkZero`) for
`kissat_substitute_binaries` and `kissat_substitute_clauses`. -/
public structure SubstRewriteInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  core : SubstCoreInvW F0 F_cur h vs
  lit_mark_zero : LitMarkZero h vs.lit_mark

/-- Arbitrary-level witnessed sparse invariant for `kissat_substitute` (`CoreWitnessInv`,
`LitMarkZero`, `ArenaVarsNodup`, `LastLearnedWf`, `dense_mode = 0`). -/
public structure SubstSparseInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  witness : CoreWitnessInv F0 F_cur h vs
  lit_mark_zero : LitMarkZero h vs.lit_mark
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  last_learned : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena
  dense_zero : h.dense_mode = 0#64

/-- Existentially witnessed sparse invariant for `kissat_substitute`. -/
@[expose] public def SubstSparseInv (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) : Prop :=
  ∃ F_cur, SubstSparseInvW F0 F_cur h vs

/-! ## 4. Small-Footprint Spatial Layouts (`SubstMem` & `SubstM6Mem`) -/

/-- Exact `FullHdr + ArrSet` separation footprint without `M6HdrExt`. -/
@[expose] public def SubstMem (hp : BitVec 64) (h : FullHdr) (as : List ArrayFieldTag)
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h as vs

/-- Exact `FullHdr + M6HdrExt + ArrSet` separation footprint. -/
@[expose] public def SubstM6Mem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (as : List ArrayFieldTag) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs

/-- Exact `5`-array (`tarjanPopArrs`) specification of
`kissat_tarjan_pop_scc(h, root_lit, lit, mark_root)`: pops one SCC slice `work_stk1[k0 ..< tmp_cnt)`
off the Tarjan stack, assigns the minimum representative to every member, detects direct
contradictions (`repr[x ^ 1] == min_lit` → sets `inconsistent = 1` and records unit), and detects
failed-root literals (`mark_root ≤ tarjan_mark[x ^ 1]` → pushes `root_lit ^ 1`). -/
@[expose] public def tarjanPopSccSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, root_lit, lit, mark_root, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (k0 : Nat) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h tarjanPopArrs vs ∧ h.inconsistent = 0#64 ∧
      root_lit.toNat < 2 * h.cur_vars.toNat ∧ lit.toNat < 2 * h.cur_vars.toNat ∧
      h.tmp_cnt.toNat ≤ 2 * h.cur_vars.toNat ∧ h.res_sz.toNat ≤ h.max_vars.toNat ∧
      k0 < h.tmp_cnt.toNat ∧ vs.work_stk1[k0]?.getD 0#32 = lit ∧
      (∀ j, k0 < j → j < h.tmp_cnt.toNat → vs.work_stk1[j]?.getD 0#32 ≠ lit) ∧
      (∀ j < h.tmp_cnt.toNat, (vs.work_stk1[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
        LitEquiv (cnfOfClauses F_cur) (vs.work_stk1[j]?.getD 0#32).toNat lit.toNat) ∧
      PartialReprInv F_cur h.cur_vars.toNat vs.repr ∧
      UnitsSoundInv F_cur h.cur_vars.toNat vs.shrink_stk h.res_sz.toNat ∧
      (mark_root ≠ 0xFFFFFFFF#32 →
        (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
          BinReach (cnfOfClauses F_cur) root_lit.toNat (vs.work_stk1[j]?.getD 0#32).toNat) ∧
        (∀ l < 2 * h.cur_vars.toNat,
          mark_root.toNat ≤ (vs.tarjan_mark[l]?.getD 0#32).toNat →
          BinReach (cnfOfClauses F_cur) root_lit.toNat l)) ∧
      (SubstMem hp h tarjanPopArrs vs ⋆ R) m ∧
      ∀ (failed' : Bool) (inc' res_sz' : BitVec 64)
        (repr' trc' units' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz res_sz').set_inconsistent inc'
        let vs' := { vs with repr := repr', tarjan_reach := trc', shrink_stk := units' }
        repr'.length = 2 * h.max_vars.toNat →
        trc'.length = 2 * h.max_vars.toNat →
        units'.length = h.max_vars.toNat →
        res_sz'.toNat ≤ h.max_vars.toNat →
        PartialReprInv F_cur h.cur_vars.toNat repr' →
        UnitsSoundInv F_cur h.cur_vars.toNat units' res_sz'.toNat →
        (inc' = 0#64 ∨ inc' = 1#64) →
        (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
        (inc' = 0#64 →
          (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
            let x := (vs.work_stk1[j]?.getD 0#32).toNat
            repr'[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
            trc'[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
          (∀ l < 2 * h.cur_vars.toNat,
            (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat → (vs.work_stk1[j]?.getD 0#32).toNat ≠ l) →
            repr'[l]? = vs.repr[l]? ∧ trc'[l]? = vs.tarjan_reach[l]?)) →
        (SubstMem hp h' tarjanPopArrs vs' ⋆ R) m' →
        Q (failed', ()) m'

/-- Exact `10`-array (`tarjanSccArrs`) specification of `kissat_determine_representatives(h)`:
runs iterative Tarjan SCC over the binary implication graph encoded in `watch_vec`/`watch_stk`,
populates `repr` with sound equivalence representatives (`ReprEquiv`) when `inconsistent = 0`,
collects entailed failed/contradiction units in `shrink_stk[0 ..< r)` (`UnitsSoundInv`), and clears
`tarjan_mark` and `tarjan_reach` on `[0 ..< 2 * cur_vars)`. -/
@[expose] public def tarjanSccSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (ar : List (BitVec 32)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h tarjanSccArrs vs ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        ar vs.watch_vec vs.watch_stk ∧
      (h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat) ∧
      (SubstMem hp h tarjanSccArrs vs ⋆ R) m ∧
      ∀ (r tc' inc' rsz' asz' : BitVec 64)
        (repr' tmk' trc' ws1' ws2' wsort' sstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := (((h.set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz').set_ant_sz asz'
        let vs' :=
          { vs with
            repr := repr', tarjan_mark := tmk', tarjan_reach := trc'
            work_stk1 := ws1', work_stk2 := ws2', wsort := wsort', shrink_stk := sstk' }
        ArrLensOk h' tarjanSccArrs vs' →
        r = rsz' → r.toNat ≤ h.max_vars.toNat →
        (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
        UnitsSoundInv F_cur h.cur_vars.toNat sstk' r.toNat →
        (inc' = 0#64 → ReprEquiv F_cur h.cur_vars.toNat repr') →
        (∀ l < 2 * h.cur_vars.toNat,
          tmk'[l]?.getD 0#32 = 0#32 ∧ trc'[l]?.getD 0#32 = 0#32) →
        (SubstMem hp h' tarjanSccArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Exact `24`-array (`substElimArrs`) + `M6HdrExt` specification of
`kissat_substitute_eliminate_vars(h, ucnt)`: assigns collected SCC units, runs level-`0` BCP, and
deactivates substituted non-representative active variables (weakening equivalence binaries onto
`extend_stk` when space permits, else resetting `repr[lit] = lit`). -/
@[expose] public def substElimVarsSpec : Spec [i64, i64] [.bool] :=
  fun (hp, ucnt, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substElimArrs vs ∧
      SubstCoreInvW F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (ucnt ≠ 0xFFFFFFFFFFFFFFFF#64 →
        ucnt.toNat ≤ h.max_vars.toNat ∧
        UnitsSoundInv F_cur h.cur_vars.toNat vs.shrink_stk ucnt.toNat) ∧
      (SubstM6Mem hp h ext substElimArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → SubstHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substElimArrs vs' → SubstCoreInvW F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' → h'.fuel.toNat ≤ h.fuel.toNat → h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substElimArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Exact `26`-array (`substBinsArrs`) + `M6HdrExt` specification of
`kissat_substitute_binaries(h)`:
rewrites every binary watch slice according to `repr`, trims/defragments watch tails, clears
`lit_mark`, emits rewritten units via `kissat_assign_unit`, and propagates via
`kissat_search_propagate`. -/
@[expose] public def substBinsSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substBinsArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstM6Mem hp h ext substBinsArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substBinsArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
        (ok = true → h'.oom = 0#64 → ∀ l < 2 * h'.cur_vars.toNat,
          arenaWatchLargePairs vs'.watch_stk
            (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substBinsArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Exact `27`-array (`substClausesArrs`) + `M6HdrExt` specification of
`kissat_substitute_clauses(h)`:
scans all non-garbage arena clauses (`sz ≥ 3`), substitutes literals via `repr` and level-0
`values`,
deduplicates and detects tautologies with `lit_mark` (restoring `LitMarkZero`), marks satisfied,
tautological, or `≤ 2`-literal clauses garbage (recording units and calling
`kissat_new_binary_clause_raw`), shrinks larger clauses in place, assigns units, and propagates via
`kissat_search_propagate`. -/
@[expose] public def substClausesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substClausesArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      (h.oom = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstM6Mem hp h ext substClausesArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substClausesArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr →
        (ok = false → F0.Unsat) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substClausesArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Exact `31`-array (`substArrs`) + `M6HdrExt` specification of `kissat_substitute(h)`:
backtracks to decision level `0` if needed, runs up to `2` rounds of Tarjan SCC representative
discovery, variable elimination, binary and clause rewriting, sparse collection, and BCP, returning
`1#64` (preserving `SubstSparseInv` at level `0`) or `20#64` (`F0.Unsat`). -/
@[expose] public def substituteSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInv F0 h vs ∧ ((h.oom = 0#64 ∨ h.cur_level ≠ 0#64) → DenseWatchLargeOk h vs) ∧
      (SubstM6Mem hp h ext substArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → SubstHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substArrs vs' → SubstSparseInv F0 h' vs' →
        (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') → h'.cur_level = 0#64 →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `6`-row `SpecEntry` table aligned 1-to-1 with `Src.Substitute.fns`. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"kissat_tarjan_pop_scc", [i64, i32, i32, i32], [.bool], tarjanPopSccSpec, true⟩
  , ⟨"kissat_determine_representatives", [i64], [i64], tarjanSccSpec, true⟩
  , ⟨"kissat_substitute_eliminate_vars", [i64, i64], [.bool], substElimVarsSpec, true⟩
  , ⟨"kissat_substitute_binaries", [i64], [.bool], substBinsSpec, true⟩
  , ⟨"kissat_substitute_clauses", [i64], [.bool], substClausesSpec, true⟩
  , ⟨"kissat_substitute", [i64], [i64], substituteSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Substitute
