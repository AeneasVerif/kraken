/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_equiv_fold`
(`Spec.Congruence.kissat_congruence_equiv_fold`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`20` arrays) specification of
`kissat_congruence_equiv_fold(h, a, b, next_ep)`. -/
@[expose] def congEquivFoldSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (hp, a, b, _next_ep, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      ArrLensOk h congEquivFoldArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      a.toNat < 2 * h.cur_vars.toNat ∧ b.toNat < 2 * h.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEquivFoldArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 2#64 → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEquivFoldArrs vs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
