/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.c0_xor_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_kissat_raw
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_kissat_solve_ba
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_kissat_solve_nat
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_xor_ba
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.lcnf_c0_xor_nat

/-!
# Segment Certificate Hub for `FfiPilot` (`Runtime.Proofs.FfiPilot`)

Upward-only hub establishing `specs_sigs` and
`cert : SegCert deps pilotC0_fns Runtime.Spec.FfiPilot.specs` from the `6` per-function leaf WP
proofs under `Runtime/Proofs/FfiPilot/*.lean` (`0` `public section`, `0` legacy imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
open LeanQbe.T.Examples.Kissat.Plain

/-- Upstream runtime FFI and Kissat solver specs consumed by `FfiPilot`. -/
@[expose] public def deps : List SpecEntry :=
  Runtime.Spec.Ffi.specs ++
    [⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      plainSolveBytesCoreSpec, true⟩]

/-- Signature list of `Runtime.Spec.FfiPilot.specs` matches `pilotC0_fns` 1-to-1. -/
public theorem specs_sigs :
    Runtime.Spec.FfiPilot.specs.map SpecEntry.sig = pilotC0_fns.map Fn.sig := rfl

/-- Canonical segment certificate for `FfiPilot` (`6` C0 functions). -/
public theorem cert :
    SegCert deps pilotC0_fns Runtime.Spec.FfiPilot.specs := by
  intro Γ hDeps hSat
  have hFfi : Γ.Sat Runtime.Spec.Ffi.specs := Env.Sat.left hDeps
  have hGetEnd := Runtime.Spec.Ffi.has_lcnf_ffi_get_end hFfi
  have hCarve := Runtime.Spec.Ffi.has_lcnf_ffi_carve_scratch hFfi
  have hRestore := Runtime.Spec.Ffi.has_lcnf_ffi_restore_scratch hFfi
  have hBaLen := Runtime.Spec.Ffi.has_lcnf_ffi_ba_len hFfi
  have hBaPtr := Runtime.Spec.Ffi.has_lcnf_ffi_ba_ptr hFfi
  have hBaWrapOk := Runtime.Spec.Ffi.has_lcnf_ffi_ba_wrap_ok hFfi
  have hNatLen := Runtime.Spec.Ffi.has_lcnf_ffi_nat_bytes_len hFfi
  have hNatPtr := Runtime.Spec.Ffi.has_lcnf_ffi_nat_bytes_ptr hFfi
  have hNatWrapOk := Runtime.Spec.Ffi.has_lcnf_ffi_nat_wrap_ok hFfi
  have hSolve : Γ.Has "kissat_solve_bytes" plainSolveBytesCoreSpec :=
    Env.Sat.has (Env.Sat.right hDeps) List.mem_cons_self (by xfree)
  have hXor := Runtime.Spec.FfiPilot.has_c0_xor_bytes hSat
  have hRaw := Runtime.Spec.FfiPilot.has_lcnf_c0_kissat_raw hSat
  simp only [TableImpl, pilotC0_fns, Runtime.Spec.FfiPilot.specs]
  exact
    ⟨ SpecEntry.Impl.of (c0_xor_bytes_wp Γ)
    , SpecEntry.Impl.of (lcnf_c0_kissat_raw_wp Γ hGetEnd hCarve hSolve hRestore)
    , SpecEntry.Impl.of (lcnf_c0_kissat_solve_ba_wp Γ hBaLen hBaPtr hRaw)
    , SpecEntry.Impl.of (lcnf_c0_kissat_solve_nat_wp Γ hNatLen hNatPtr hRaw)
    , SpecEntry.Impl.of (lcnf_c0_xor_ba_wp Γ hBaLen hBaWrapOk hBaPtr hGetEnd hCarve hXor hRestore)
    , SpecEntry.Impl.of
        (lcnf_c0_xor_nat_wp Γ hNatLen hNatWrapOk hNatPtr hGetEnd hCarve hXor hRestore)
    , trivial
    ⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot
