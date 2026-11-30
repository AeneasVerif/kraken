/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_add_ticks`
(`Spec.Definition.kissat_def_kitten_add_ticks`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_def_kitten_add_ticks`. -/
@[expose] def defKittenAddTicksSpec : Spec [i64, i64] [] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      fidK6MinLen ≤ scr.length ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (tk' : BitVec 32) (m' : Mem 64),
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.set fkhTicks tk') ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
