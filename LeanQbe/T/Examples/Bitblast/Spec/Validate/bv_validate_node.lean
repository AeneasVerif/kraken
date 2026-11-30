/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.Base

/-!
# Spec for `bv_validate_node` (`Spec.Validate.bv_validate_node`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_validate_node(prog_ptr, nodes_w, n_vars, n_cwords, i)`. -/
@[expose] def bvValidateNodeSpec : Spec [i64, i64, i32, i32, i32] [.bool] :=
  fun ⟨progPtr, nodesW, nVars, nCwords, idx, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      nodesW.toNat = nodesOff nVars.toNat nCwords.toNat ∧
      4 * (nodesW.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      Q (validNodeAt progBytes nVars.toNat nCwords.toNat idx.toNat, ⟨⟩) m

theorem bvValidateNodeSpec_xfree : bvValidateNodeSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Validate
