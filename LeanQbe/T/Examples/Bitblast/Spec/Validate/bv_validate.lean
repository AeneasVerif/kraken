/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.Base

/-!
# Spec for `bv_validate` (`Spec.Validate.bv_validate`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_validate(prog_ptr, prog_len)`. -/
@[expose] def bvValidateSpec : Spec [i64, i64] [.bool] :=
  fun ⟨progPtr, progLen, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progLen.toNat = progBytes.length ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ r : Bool,
        (r = true ↔ progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧
          ValidBVP1 progBytes) →
        Q (r, ⟨⟩) m

theorem bvValidateSpec_xfree : bvValidateSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Validate
