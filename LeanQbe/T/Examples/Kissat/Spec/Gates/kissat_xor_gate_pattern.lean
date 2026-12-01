/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_xor_gate_pattern`
(`Spec.Gates.kissat_xor_gate_pattern`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint read-only contract for `kissat_xor_gate_pattern(h, v_lit, cr, k)`.
Reads `arena`/`values`/`lit_mark`, leaves memory unchanged, and returns `0xFFFFFFFF` or a
4-bit pattern `< 16`. -/
@[expose] def xorGatePatternSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (hp, _v_lit, cr, k, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (vals lm : List (BitVec 8))
      (nv : Nat) (R : Mem 64 → Prop),
      2 * nv ≤ vals.length ∧ 2 * nv ≤ lm.length ∧
      GateClauseOk ar nv cr.toNat ∧ 1 ≤ k.toNat ∧ k.toNat ≤ 4 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm ⋆ R) m ∧
      ∀ pat : BitVec 32, (pat = 0xFFFFFFFF#32 ∨ pat.toNat < 16) → Q (pat, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Gates
