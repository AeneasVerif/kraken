/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_ht_remove`
(`Spec.Congruence.kissat_congruence_ht_remove`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`2` arrays) specification of
`kissat_congruence_ht_remove(h, ht_off, ht_sz, g, tag_arity)`. -/
@[expose] def congHtRemoveSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (hp, ht_off, ht_sz, _g, tag_arity, ()) m Q _ =>
    let harity := (tag_arity &&& 0xFFFFFFFF#64).toNat
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h congHtRemoveArrs vs ∧
      harity ≤ h.max_vars.toNat ∧
      0 < ht_sz.toNat ∧ ht_off.toNat + ht_sz.toNat ≤ h.scratch_cap.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congHtRemoveArrs vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = h.scratch_cap.toNat →
        (∀ idx, idx < ht_off.toNat ∨ ht_off.toNat + ht_sz.toNat ≤ idx →
          scr'[idx]? = vs.scratch_buf[idx]?) →
        (∀ k < ht_sz.toNat,
          scr'[ht_off.toNat + k]? = vs.scratch_buf[ht_off.toNat + k]? ∨
          scr'[ht_off.toNat + k]? = some 0xFFFFFFFE#32) →
        (Eq (h.At hp) ⋆ ArrSet h congHtRemoveArrs (vs.set .scratch_buf scr') ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
