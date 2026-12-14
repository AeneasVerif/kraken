/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base

/-!
# Specification of `kissat_binary_on_the_fly_strengthen`
(`Spec.Deduce.kissat_binary_on_the_fly_strengthen`)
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
`kissat_binary_on_the_fly_strengthen(h, cref, uip)`. -/
@[expose] def binaryOtfsSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, cref, uip, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut idx_u : Nat)
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OtfsBinOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
      cref.toNat ∈ arenaClauseRefs h vs.arena ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      uip.toNat < 2 * h.cur_vars.toNat ∧ idx_u < cut ∧
      (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat ∧
      vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref ∧
      (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat ∧
      (∀ f0 f1 : BitVec 32,
        f0.toNat ∈ arenaClauseLits vs.arena cref.toNat →
        f1.toNat ∈ arenaClauseLits vs.arena cref.toNat →
        f0 ≠ uip → f1 ≠ uip → f0 ≠ f1 →
        0 < (vs.level[f0.toNat / 2]?.getD 0#32).toNat →
        0 < (vs.level[f1.toNat / 2]?.getD 0#32).toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h otfsBinArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32))
        (m' : Mem 64),
        let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                              watch_stk := wstk', wsort := wsort', glue_used := gu' }
        OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
        DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
        arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
        gu'[23]? = vs.glue_used[23]? →
        (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
        (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
          arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
        (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
        (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m' → Q (ok, ()) m'

theorem binaryOtfsSpec_xfree : Spec.XFree binaryOtfsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Deduce
