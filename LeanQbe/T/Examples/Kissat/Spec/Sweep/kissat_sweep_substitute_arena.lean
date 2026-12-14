/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_substitute_arena`
(`Spec.Sweep.kissat_sweep_substitute_arena`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`25` arrays) specification of
`kissat_sweep_substitute_arena(h, cr, l, rl)`: rewrites or deletes large arena clause `cr`
replacing literal `l` with equivalent literal `rl`, preserving `SweepDenseInvW`, `repr`,
`lit_mark`, `scratch_buf`, and `watchSize vs.watch_vec l.toNat`. -/
@[expose] def sweepElsArSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (hp, cr, l, rl, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ SweepDenseInvExceptL F0 F_cur h vs l.toNat ∧
      ArrLensOk h sweepElsArArrs vs ∧
      cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      l.toNat < 2 * h.cur_vars.toNat ∧ rl.toNat < 2 * h.cur_vars.toNat ∧
      l.toNat / 2 ≠ rl.toNat / 2 ∧
      LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
        SweepHdrBounds h' → SweepDenseInvExceptL F0 F_cur h' vs' l.toNat →
        ArrLensOk h' sweepElsArArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs a) →
        vs'.repr = vs.repr → vs'.lit_mark = vs.lit_mark →
        vs'.scratch_buf = vs.scratch_buf →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        watchSize vs'.watch_vec l.toNat = watchSize vs.watch_vec l.toNat →
        (∀ k < watchSize vs.watch_vec l.toNat,
          vs'.watch_stk[watchOff vs'.watch_vec l.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec l.toNat + k]?) →
        (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs.glue_used[i]?) →
        (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨
          r >>> 32 = 3#64 ∨ r >>> 32 = 4#64) →
        (r >>> 32 = 2#64 →
          (r &&& 0xFFFFFFFF#64).toNat < 2 * h'.cur_vars.toNat ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [rl.toNat, (r &&& 0xFFFFFFFF#64).toNat])) →
        (r >>> 32 = 3#64 →
          3 ≤ (r &&& 0xFFFFFFFF#64).toNat ∧ (r &&& 0xFFFFFFFF#64).toNat < 0x80000000) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepElsArSpec_xfree : Spec.XFree sweepElsArSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
