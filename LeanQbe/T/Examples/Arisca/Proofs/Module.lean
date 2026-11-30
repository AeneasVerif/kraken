/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Examples.Arisca.Spec.Parse
public import LeanQbe.T.Examples.Arisca.Spec.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Module
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Arisca.Proofs.Module.arisca_full_solve_and_check_aig
import LeanQbe.T.Examples.Arisca.Proofs.Module.arisca_full_solve_and_check_bytes

/-!
# Segment Certificate Hub for `Arisca.WasmFull.Module` (`Arisca.Proofs.Module`)

Upward-only hub establishing `deps`, `specs_sigs`, and
`SegCert deps fullHostFns Spec.Module.specs` from the `2` per-function leaf WP proofs under
`Proofs/Module/*.lean` (`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Module

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.WasmFull

/-- Dependency specification rows required by `Arisca.WasmFull.Module`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Header.specs ++ Spec.Parse.specs ++ Spec.Driver.specs ++ Spec.Module.externSpecs

/-- Signature list of `Spec.Module.specs` matches `fullHostFns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Module.specs.map SpecEntry.sig = fullHostFns.map Fn.sig := rfl

/-- Canonical segment certificate for `Arisca.WasmFull.Module` (`2` functions,
`deps = Header ++ Parse ++ Driver ++ Module.externSpecs`). -/
public theorem cert :
    SegCert deps fullHostFns Spec.Module.specs := by
  intro Γ hDeps hSat
  have hHdr := Spec.Header.has_ar_rd32 hDeps.left.left.left
  have hParse := Spec.Parse.has_ar_parse_aig hDeps.left.left.right
  have hCheckAig := Spec.Driver.has_arisca_check_aig hDeps.left.right
  have hWasm := Spec.Module.has_arisca_wasm_solve_aig hDeps.right
  have hSolveAig := Spec.Module.has_arisca_full_solve_and_check_aig hSat
  simp only [TableImpl, fullHostFns, arisca_wasm_full_fns, Spec.Module.specs]
  exact
    ⟨ SpecEntry.Impl.of (arisca_full_solve_and_check_aig_wp Γ hHdr hCheckAig hWasm)
    , SpecEntry.Impl.of (arisca_full_solve_and_check_bytes_wp Γ hParse hSolveAig)
    , trivial
    ⟩

end LeanQbe.T.Examples.Arisca.Proofs.Module
