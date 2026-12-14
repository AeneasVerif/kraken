/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Core
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Validate` (`Spec.Validate`)

Defines all `4` per-function `Validate` contracts together with `specs` matching
`Src.Validate.fns` 1-to-1 (`0` theorems, `0` cross-Spec imports, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec

/-- Canonical spec for `bv_read_u32(prog_ptr, idx)`. -/
@[expose] def bvReadU32Spec : Spec [i64, i64] [i32] :=
  fun ⟨progPtr, idx, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      4 * (idx.toNat + 1) ≤ progBytes.length ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      Q (BitVec.ofNat 32 (u32At progBytes idx.toNat), ⟨⟩) m

/-- Canonical spec for `bv_count_atoms(prog_ptr, n_vars)`. -/
@[expose] def bvCountAtomsSpec : Spec [i64, i32] [i64] :=
  fun ⟨progPtr, nVars, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      4 * (8 + 2 * nVars.toNat) ≤ progBytes.length ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      Q (BitVec.ofNat 64 (countAtoms progBytes nVars.toNat), ⟨⟩) m

/-- Canonical spec for `bv_validate_node(prog_ptr, nodes_w, n_vars, n_cwords, i)`. -/
@[expose] def bvValidateNodeSpec : Spec [i64, i64, i32, i32, i32] [.bool] :=
  fun ⟨progPtr, nodesW, nVars, nCwords, idx, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      nodesW.toNat = nodesOff nVars.toNat nCwords.toNat ∧
      4 * (nodesW.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      Q (validNodeAt progBytes nVars.toNat nCwords.toNat idx.toNat, ⟨⟩) m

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

/-- Canonical `4`-row `SpecEntry` table matching `Src.Validate.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_read_u32", [i64, i64], [i32], bvReadU32Spec, true⟩
  , ⟨"bv_count_atoms", [i64, i32], [i64], bvCountAtomsSpec, true⟩
  , ⟨"bv_validate_node", [i64, i64, i32, i32, i32], [.bool], bvValidateNodeSpec, true⟩
  , ⟨"bv_validate", [i64, i64], [.bool], bvValidateSpec, true⟩ ]

end LeanQbe.T.Examples.Bitblast.Spec.Validate

end
