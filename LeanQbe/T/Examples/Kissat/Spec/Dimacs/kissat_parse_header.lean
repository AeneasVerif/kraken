/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base

/-!
# Specification of `kissat_parse_header` (`Spec.Dimacs.kissat_parse_header`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dimacs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Specification of `kissat_parse_header(cnf_ptr, cnf_end, d)`. -/
@[expose] def kissatParseHeaderSpec : Spec [i64, i64, i64] [.bool] :=
  fun (cnf_ptr, cend, d_ptr, ()) m Q _ =>
    ∃ (d : KissatDimacs) (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ R) m ∧
      match parseHeader cnfBytes with
      | none =>
        ∀ (d' : KissatDimacs) m',
          (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At d_ptr) ⋆ R) m' →
          Q (false, ()) m'
      | some (mv, nc, rest) =>
        ∀ j m', mv < dimacsBound → nc < dimacsBound →
          j ≤ cnfBytes.length → cnfBytes.drop j = rest →
          (bytes cnf_ptr cnfBytes ⋆
            Eq ({ d with mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc,
                         cur := cnf_ptr + BitVec.ofNat 64 j,
                         val := BitVec.ofNat 64 nc }.At d_ptr) ⋆ R) m' →
          Q (true, ()) m'

theorem kissatParseHeaderSpec_xfree : Spec.XFree kissatParseHeaderSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dimacs
