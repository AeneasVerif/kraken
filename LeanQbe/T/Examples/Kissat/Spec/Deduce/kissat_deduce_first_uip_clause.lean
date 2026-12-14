/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base

/-!
# Specification of `kissat_deduce_first_uip_clause`
(`Spec.Deduce.kissat_deduce_first_uip_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Deduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-- Small-footprint `13`-array + `M6HdrExt` specification of
`kissat_deduce_first_uip_clause(h)`. -/
@[expose] def deduceFirstUipSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      DeduceCutInvW F0 F_cur cut hp h ext vs ∧
      SparseWatchLargePairs0 h vs ∧
      0 < h.cur_level.toNat ∧ DeduceConflictOkCut F_cur cut h vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h deduceArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        DeduceHdrFrame h h' → M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DeduceLengthsOk h' vs' →
        (∀ a, a ∉ deduceArrs → vs' a = vs a) →
        arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat ∧ DeduceOtfsInvW F0 F_cur hp h' ext' vs') →
        (r = 0#64 → DeduceOtfsInvW F0 F_cur hp h' ext' vs') →
        (r = 1#64 → DeduceOtfsInvW F0 F_cur hp h' ext' vs' ∧
          1 ≤ h'.tmp_len.toNat ∧ h'.tmp_len.toNat ≤ h'.cur_vars.toNat ∧
          ((vs'.tmp_lits.take h'.tmp_len.toNat).map fun x => x.toNat / 2).Nodup ∧
          (∀ k < h'.tmp_len.toNat, let l := (vs'.tmp_lits[k]?.getD 0#32).toNat
            l < 2 * h'.cur_vars.toNat ∧ vs'.values[l]?.getD 0#8 = 0xFF#8) ∧
          (∀ k, 1 ≤ k → k < h'.tmp_len.toNat →
            let lv := (vs'.level[(vs'.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
            0 < lv ∧ lv < h'.cur_level.toNat) ∧
          (vs'.level[(vs'.tmp_lits[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
            h'.cur_level.toNat ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((vs'.tmp_lits.take h'.tmp_len.toNat).map BitVec.toNat))) →
        (r = 2#64 → ∃ cut' ≤ h'.trail_end.toNat,
          DeduceCutInvW F0 F_cur cut' hp h' ext' vs' ∧
          SparseWatchLargePairs0 h' vs' ∧
          DeduceConflictOkCut F_cur cut' h' vs') →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' deduceArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem deduceFirstUipSpec_xfree : Spec.XFree deduceFirstUipSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Deduce
