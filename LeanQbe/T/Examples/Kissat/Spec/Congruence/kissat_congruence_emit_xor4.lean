/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_emit_xor4` (`Spec.Congruence.kissat_congruence_emit_xor4`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref

/-- Pure `array (t := i32)` specification of
`kissat_congruence_emit_xor4(scr, g_len, x0, x1, x2, x3)`. -/
@[expose] def congEmitXor4Spec : Spec [i64, i64, i32, i32, i32, i32] [i64] :=
  fun (scr_ptr, g_len, x0, x1, x2, x3, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (cur_vars : Nat) (scr : List (BitVec 32))
      (R : Mem 64 → Prop),
      3 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      x0.toNat < 2 * cur_vars ∧ x1.toNat < 2 * cur_vars ∧
      x2.toNat < 2 * cur_vars ∧ x3.toNat < 2 * cur_vars ∧
      3 ≤ cur_vars ∧ g_len.toNat + 5 ≤ scr.length ∧ scr.length < 2 ^ 32 ∧
      XorListGateDef (cnfOfClauses F_cur) (litNeg x0.toNat) [x1.toNat, x2.toNat, x3.toNat] ∧
      CongGateSeqOk maxA F_cur cur_vars scr g_len.toNat 0 ∧
      (array (t := i32) scr_ptr scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < g_len.toNat, scr'[idx]? = scr[idx]?) →
        (∀ idx, g_len.toNat + 5 ≤ idx → scr'[idx]? = scr[idx]?) →
        CongGateSeqOk maxA F_cur cur_vars scr' (g_len.toNat + 5) 0 →
        (array (t := i32) scr_ptr scr' ⋆ R) m' → Q (g_len + 5#64, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
