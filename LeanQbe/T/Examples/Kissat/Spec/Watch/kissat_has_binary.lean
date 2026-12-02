/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_has_binary` (`Spec.Watch.kissat_has_binary`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint (`2`-array, read-only) specification of `kissat_has_binary(h, a, b)`:
scans the shorter watch slice of `a` / `b` under `ModeWatchesInv`, returning `true` only when
`a, b < 2 * cur_vars`, `a ≠ b`, `a ≠ b ^^^ 1`, and `F_cur ⊨ [a, b]`. -/
@[expose] def hasBinarySpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchBaseArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          a.toNat < 2 * h.cur_vars.toNat ∧
          b.toNat < 2 * h.cur_vars.toNat ∧
          a ≠ b ∧
          a ≠ b ^^^ 1#32 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) →
        Q (ok, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Watch
