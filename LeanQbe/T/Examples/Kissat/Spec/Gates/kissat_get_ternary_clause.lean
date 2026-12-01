/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_get_ternary_clause`
(`Spec.Gates.kissat_get_ternary_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_get_ternary_clause(h, v_lit, cr, out_off)`.
Reads `arena`/`values` and writes at most `scratch_buf[out_off .. out_off + 2)`. -/
@[expose] def getTernaryClauseSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, _v_lit, cr, out_off, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8))
      (scr : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      2 * nv ≤ vals.length ∧ GateClauseOk ar nv cr.toNat ∧
      out_off.toNat + 2 ≤ scr.length ∧ out_off.toNat + 2 ≤ 2 ^ 32 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr scr' out_off.toNat (out_off.toNat + 2) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates
