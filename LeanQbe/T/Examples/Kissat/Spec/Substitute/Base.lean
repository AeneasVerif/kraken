/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Equivalence Substitution & Tarjan SCC Footprints & Invariants (`Spec.Substitute.Base`)

Pure array-footprint tag lists (`tarjanPopArrs`, `tarjanSccArrs`, `substElimArrs`,
`substBinsArrs`, `substClausesArrs`, `substArrs`), header bounds/frames (`SubstHdrBounds`,
`SubstHdrFrame`), representative/unit/sparse invariants, and `SubstMem` / `SubstM6Mem` shared by
`Spec/Substitute/*.lean` and `Proofs/Substitute/*.lean` (`0` theorems, `0` `: Spec` definitions,
`0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Substitute

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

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

end LeanQbe.T.Examples.Kissat.Spec.Substitute
