/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base

/-!
# Specification of `kissat_skip_ws1` (`Spec.Dimacs.kissat_skip_ws1`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dimacs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Specification of `kissat_skip_ws1(end, d)`. -/
@[expose] def kissatSkipWs1Spec : Spec [i64, i64] [.bool] := fun (cend, d_ptr, ()) m Q _ =>
  ∃ (d : KissatDimacs) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
    (R : Mem 64 → Prop),
    d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ R) m ∧
    match skipWs1 (cnfBytes.drop i0) with
    | none => Q (false, ()) m
    | some rest =>
      ∀ j m', i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          Eq ({ d with cur := cnf_ptr + BitVec.ofNat 64 j }.At d_ptr) ⋆ R) m' →
        Q (true, ()) m'

theorem kissatSkipWs1Spec_xfree : Spec.XFree kissatSkipWs1Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dimacs
