/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_record_glue_used` (`Spec.Tiers.kissat_record_glue_used`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config

/-- Small-footprint specification of `kissat_record_glue_used(h, glue)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim and updating only `ext` (≥ word 14). -/
@[expose] def recordGlueUsedSpec : Spec [i64, i64] [] :=
  fun (hp, _glue, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → M6ExtW2bPres ext ext') →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

theorem recordGlueUsedSpec_xfree : Spec.XFree recordGlueUsedSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
