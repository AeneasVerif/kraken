/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base

/-!
# Specification of `kissat_large_on_the_fly_strengthen`
(`Spec.Deduce.kissat_large_on_the_fly_strengthen`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Deduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce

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

theorem largeOtfsSpec_xfree : Spec.XFree largeOtfsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Deduce
