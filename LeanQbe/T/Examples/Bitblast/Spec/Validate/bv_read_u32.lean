/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.Base

/-!
# Spec for `bv_read_u32` (`Spec.Validate.bv_read_u32`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_read_u32(prog_ptr, idx)`. -/
@[expose] def bvReadU32Spec : Spec [i64, i64] [i32] :=
  fun ⟨progPtr, idx, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      4 * (idx.toNat + 1) ≤ progBytes.length ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      Q (BitVec.ofNat 32 (u32At progBytes idx.toNat), ⟨⟩) m

theorem bvReadU32Spec_xfree : bvReadU32Spec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Validate
