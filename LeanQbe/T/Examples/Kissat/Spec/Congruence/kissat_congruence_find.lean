/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_find` (`Spec.Congruence.kissat_congruence_find`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref

/-- Small-footprint specification of `kissat_congruence_find(repr, l)`:
union-find root lookup with path compression preserving `CongReprInv`. -/
@[expose] def congFindSpec : Spec [i64, i32] [i32] :=
  fun (repr_ptr, l, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (nlits : Nat) (repr : List (BitVec 32))
      (R : Mem 64 → Prop),
      CongReprInv F_cur nlits repr ∧ l.toNat < nlits ∧
      (array (t := i32) repr_ptr repr ⋆ R) m ∧
      ∀ (r : BitVec 32) (repr' : List (BitVec 32)) (m' : Mem 64),
        repr'.length = repr.length → CongReprInv F_cur nlits repr' →
        r.toNat ≤ l.toNat → r.toNat < nlits → LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
        (array (t := i32) repr_ptr repr' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
