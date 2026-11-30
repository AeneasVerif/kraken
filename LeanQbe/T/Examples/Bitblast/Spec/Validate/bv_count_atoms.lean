/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.Base

/-!
# Spec for `bv_count_atoms` (`Spec.Validate.bv_count_atoms`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_count_atoms(prog_ptr, n_vars)`. -/
@[expose] def bvCountAtomsSpec : Spec [i64, i32] [i64] :=
  fun ⟨progPtr, nVars, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      4 * (8 + 2 * nVars.toNat) ≤ progBytes.length ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      Q (BitVec.ofNat 64 (countAtoms progBytes nVars.toNat), ⟨⟩) m

theorem bvCountAtomsSpec_xfree : bvCountAtomsSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Validate
