/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_mark_trail`
(`Spec.Congruence.kissat_congruence_mark_trail`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`3` arrays) specification of
`kissat_congruence_mark_trail(h, prev_te, ep)`. -/
@[expose] def congMarkTrailSpec : Spec [i64, i64, i32] [] :=
  fun (hp, _prev_te, _ep, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧
      ArrLensOk h congMarkTrailArrs vs ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      (Eq (h.At hp) ⋆ ArrSet h congMarkTrailArrs vs ⋆ R) m ∧
      ∀ (repr' tmk' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .repr repr').set .tarjan_mark tmk'
        ArrLensOk h congMarkTrailArrs vs' →
        CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
        (Eq (h.At hp) ⋆ ArrSet h congMarkTrailArrs vs' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
