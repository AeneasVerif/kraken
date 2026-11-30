/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_delaying` (`Spec.Tiers.kissat_delaying`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config

/-- Small-footprint specification of `kissat_delaying(h, id)`:
owns only `FullHdr` and `M6HdrExt`, preserving `h` verbatim and updating only delay count
words `16..19` (when `id < 4`) after `ensure_init`. -/
@[expose] def delayingSpec : Spec [i64, i64] [.bool] :=
  fun (hp, _id, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (r : Bool) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → (M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext') →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q (r, ()) m'

theorem delayingSpec_xfree : Spec.XFree delayingSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
