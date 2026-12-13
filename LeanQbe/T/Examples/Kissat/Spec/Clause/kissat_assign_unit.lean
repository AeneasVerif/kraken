/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base

/-!
# Specification of `kissat_assign_unit` (`Spec.Clause.kissat_assign_unit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `ArrSet` (`16` arrays) specification of `kissat_assign_unit(h, lit)`:
backtracks to level `0` if `cur_level > 0`, checks literal bounds, checks satisfied/falsified,
and propagates at level `0` via `kissat_assign_at_level` (`0` theorems, `0` `FullMem`). -/
@[expose] def assignUnitSpec : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      AssignUnitOk F0 F_cur h vs ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
        AssignUnitPost F0 F_cur h h' vs vs' lit ok →
        (Eq (h'.At hp) ⋆ ArrSet h' assignUnitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Clause
