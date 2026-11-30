/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.Base

/-!
# Spec for `bv_check_miter_root` (`Spec.ArtSolver.bv_check_miter_root`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_check_miter_root(prog_ptr)`. -/
@[expose] def bvCheckMiterRootSpec : Spec [i64] [.bool] :=
  fun ⟨progPtr, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ r : Bool,
        (r = true ↔ MiterRootOk progBytes) →
        Q (r, ⟨⟩) m

theorem bvCheckMiterRootSpec_xfree : bvCheckMiterRootSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
