/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base

/-!
# Specification of `kissat_next_lit` (`Spec.Dimacs.kissat_next_lit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dimacs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Specification of `kissat_next_lit(cnf_end, d)` returning status `0` (err), `1` (end of
clause), or `2` (0-based encoded literal in `d->val`). -/
@[expose] def kissatNextLitSpec : Spec [i64, i64] [i64] := fun (cend, d_ptr, ()) m Q _ =>
  ∃ (d : KissatDimacs) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
    (R : Mem 64 → Prop),
    d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ R) m ∧
    match nextLitPure d.mv.toNat (cnfBytes.drop i0) with
    | .err =>
      ∀ cur' val' m',
        (bytes cnf_ptr cnfBytes ⋆
          Eq ({ d with cur := cur', val := val' }.At d_ptr) ⋆ R) m' →
        Q (0#64, ()) m'
    | .endClause rest =>
      ∀ j m', i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          Eq ({ d with cur := cnf_ptr + BitVec.ofNat 64 j, val := 0#64 }.At d_ptr) ⋆ R) m' →
        Q (1#64, ()) m'
    | .lit l rest =>
      ∀ j m', l < 2 * d.mv.toNat → l < 2 * dimacsBound →
        i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          Eq ({ d with cur := cnf_ptr + BitVec.ofNat 64 j,
                       val := BitVec.ofNat 64 l }.At d_ptr) ⋆ R) m' →
        Q (2#64, ()) m'

theorem kissatNextLitSpec_xfree : Spec.XFree kissatNextLitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dimacs
