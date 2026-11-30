/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_propagate`
(`Spec.Definition.kissat_def_kitten_propagate`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_def_kitten_propagate`. -/
@[expose] def defKittenPropagateSpec : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4195, scr'[i]? = scr[i]?) →
        (∀ i, 4199 ≤ i → i < 4204 → scr'[i]? = scr[i]?) →
        (∀ i, 4205 ≤ i → i < 4224 → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 2 * mv ≤ i → i < 4224 + 5 * mv → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 7 * mv ≤ i → i < 4224 + 9 * mv → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 29 * mv ≤ i → i < 4224 + 45 * mv → scr'[i]? = scr[i]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
