/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base

/-!
# Specification of `kissat_check_model` (`Spec.Dimacs.kissat_check_model`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dimacs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Exact decision specification of `kissat_check_model(cnf_ptr, cnf_end, d, vals, mv_max)`. -/
@[expose] def kissatCheckModelSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, d_ptr, vals_ptr, mv_max_v, ()) m Q _ =>
    ∃ (d : KissatDimacs) (cnfBytes valsBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      2 * mv_max_v.toNat ≤ valsBytes.length ∧
      valsBytes.length ≤ 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ bytes vals_ptr valsBytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (d' : KissatDimacs) (m' : Mem 64),
        r = (if runKissatCheckModel cnfBytes valsBytes mv_max_v.toNat then 1#64 else 0#64) →
        (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At d_ptr) ⋆ bytes vals_ptr valsBytes ⋆ R) m' →
        Q (r, ()) m'

theorem kissatCheckModelSpec_xfree : Spec.XFree kissatCheckModelSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dimacs
