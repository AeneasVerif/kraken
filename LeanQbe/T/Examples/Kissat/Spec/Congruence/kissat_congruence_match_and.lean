/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_match_and` (`Spec.Congruence.kissat_congruence_match_and`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`5` arrays) specification of
`kissat_congruence_match_and(h, ent, ua, raw)`. -/
@[expose] def congMatchAndSpec : Spec [i64, i32, i32, .bool] [.bool] :=
  fun (hp, ent, ua, raw, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (scr0 : List (BitVec 32)) (g_len : Nat) (R : Mem 64 → Prop),
      maxA ≤ congAndArityMax ∧
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h congMatchAndArrs vs ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      g_len ≤ h.scratch_cap.toNat ∧
      (∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?) ∧
      CongGateAt maxA F_cur h.cur_vars.toNat scr0 g_len ent.toNat ∧
      ((scr0[ent.toNat + 1]?.getD 0#32 >>> 28) = 0#32 ∨
       (scr0[ent.toNat + 1]?.getD 0#32 >>> 28) = 3#32) ∧
      (raw = false → ∀ k < congGateArity (scr0[ent.toNat + 1]?.getD 0#32),
        ∃ r : BitVec 32, scr0[ent.toNat + 2 + k]? = some r ∧ r.toNat < 2 * h.cur_vars.toNat) ∧
      (raw = true → ∀ k < ua.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      ua.toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congMatchAndArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (repr' : List (BitVec 32)) (lm' : List (BitVec 8)) (m' : Mem 64),
        let vs' := (vs.set .repr repr').set .lit_mark lm'
        repr'.length = 2 * h.max_vars.toNat →
        lm'.length = 2 * h.max_vars.toNat →
        CongLitMarksClear h.max_vars.toNat lm' →
        CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
        (ok = true → 2 ≤ ua.toNat ∧ ua.toNat ≤ congAndArityMax ∧
          ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
            evalLitVal α (scr0[ent.toNat]?.getD 0#32).toNat =
              (List.range ua.toNat).all fun k =>
                evalLitVal α (vs.tmp_lits[k]?.getD 0#32).toNat) →
        (Eq (h.At hp) ⋆ ArrSet h congMatchAndArrs vs' ⋆ R) m' → Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
