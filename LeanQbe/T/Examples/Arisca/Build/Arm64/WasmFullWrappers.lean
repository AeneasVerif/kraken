/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.WasmFullFlat
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull

/-!
# Track-1B `WasmFull` Host-Wrapper Certificate (`Arisca.Build.Arm64.WasmFullWrappers`)

Certifies the `2` Track-1B host wrapper C0 functions (`arisca_full_solve_and_check_aig`,
`arisca_full_solve_and_check_bytes`) via `seg_cert!` using precomputed computable oracle hints
`Oracle.Arm64.WasmFull.{hints, ext}` (`maxBound := 32768`, `wasmGuestStackBound := 30720`), with
zero recompilation of `AriscaCertS0`..`S4`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Arm64.WasmFullWrappers

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Arisca.Build.wasmFullFlatMod.fns
  (hints := LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull.hints)
  (ext := LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true)

/-- Host-wrapper sub-module `{ fns := fullHostFns }` certified by `wrapperLC`. -/
@[expose] def wrapperMod : Module := { fns := fullHostFns }

theorem wrappers_fns_eq : wrapperMod.fns = SegChunks.allFns [cert] := by
  change fullHostFns = cert.fns ++ []
  rw [List.append_nil]
  exact wasmFullFlatMod_fns_eq.symm

theorem wrappers_link :
    checkLinkList armLayout Oracle.Arm64.WasmFull.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for the `2` Track-1B host wrappers (`fullHostFns`, `maxBound = 32768`). -/
@[expose] noncomputable def wrapperLC :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      wrapperMod Oracle.Arm64.WasmFull.ext [] 0 32768 :=
  LinkedCert.ofSegs [cert] wrappers_fns_eq wrappers_link

end LeanQbe.T.Examples.Arisca.Build.Arm64.WasmFullWrappers
