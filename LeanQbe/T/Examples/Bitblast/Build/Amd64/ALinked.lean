/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmFull
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.Art
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Arisca.Build.Amd64.WasmFullWrappers
import LeanQbe.T.Examples.Bitblast.Build.BaCommon
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S15

/-!
# Zero-Recomp Modular Linked Certificate for `Bitblast + ARiSCA + WasmFull` (SysV x64)

Assembles `baCert := (ariscaX64WasmFullCert.append Core.coreLC).append Art.artLC` with zero
ARiSCA or Bitblast Core cert recompilation and links it directly to computable
`AEmitData.{fns, hints}` (`ba_emit_eq`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab

/-- Shared external signature table (`wasmGuestExtern` at `30720` B stack bound). -/
@[expose] def baExt : List (SigEntry × Nat) := ariscaX64WasmFullExt

/-- Intermediate linked module `hostAriscaFullMod.fns ++ bbCoreFns` (`110` fns, `1` extern). -/
@[expose] def baCoreMod : Module :=
  { fns := hostAriscaFullMod.fns ++ bbCoreFns, externs := [wasmGuestExtern], exits := [] }

/-- Combined ARiSCA + WasmFull + Bitblast Core + ArtSolver linked module (`114` fns). -/
@[expose] def baMod : Module := baHostMod

theorem h_baCore_fns :
    baCoreMod.fns = hostAriscaFullMod.fns ++ bbCoreModule.fns :=
  rfl

theorem h_baCore_link :
    checkLinkList x64Layout baExt (ariscaX64WasmFullCert.chunks ++ Core.coreLC.chunks) = true := by
  t_kernel_rfl

/-- Intermediate cert linking `Amd64.AriscaCertWasmFull` and `Bitblast.Build.Amd64.Core`. -/
@[expose] noncomputable def baCoreCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean baCoreMod baExt [] 0 32768 :=
  ariscaX64WasmFullCert.append Core.coreLC h_baCore_fns h_baCore_link

theorem h_ba_fns :
    baMod.fns = baCoreMod.fns ++ bvAriscaModule.fns :=
  rfl

theorem h_ba_link :
    checkLinkList x64Layout baExt (baCoreCert.chunks ++ Art.artLC.chunks) = true := by
  t_kernel_rfl

/-- Modular linked cert `(ariscaX64WasmFullCert.append Core.coreLC).append Art.artLC`
(`maxBound = 32768`). -/
@[expose] noncomputable def baCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean baMod baExt [] 0 32768 :=
  baCoreCert.append Art.artLC h_ba_fns h_ba_link

theorem ba_fns_eq : AEmitData.fns = chunksFns baCert.chunks := by
  change baMod.fns = chunksFns baCert.chunks
  exact baCert.fns_eq

theorem ba_bound_le : baCert.bound "bv_solve_bytes_arisca" ≤ 32768 :=
  baCert.bound_le_max "bv_solve_bytes_arisca"

theorem ba_bounds_le : baCert.bounds.all (fun p => Nat.ble p.2 32768) = true := by
  t_kernel_rfl

private theorem h_arisca_hints :
    LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Hints.hints =
      chunksHints ariscaX64Relinked.chunks := by
  dsimp only [ariscaX64Relinked]
  rw [relinkLinkedCertCover_chunks, BaCommon.relinkChunkListCover_hints]
  kb_hints_unfold LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Hints

private theorem h_wasmFull_hints :
    LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull.hints =
      chunksHints LeanQbe.T.Examples.Arisca.Build.Amd64.WasmFullWrappers.wrapperLC.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull

private theorem h_art_hints :
    LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art.hints =
      chunksHints Art.artLC.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art

theorem ba_hints_eq : AEmitData.hints = chunksHints baCert.chunks := by
  change ((LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Hints.hints ++
      LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull.hints) ++
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core.hints) ++
    LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art.hints =
    chunksHints (((ariscaX64Relinked.chunks ++
      LeanQbe.T.Examples.Arisca.Build.Amd64.WasmFullWrappers.wrapperLC.chunks) ++
      Core.coreLC.chunks) ++ Art.artLC.chunks)
  rw [chunksHints_append, chunksHints_append, chunksHints_append,
    h_arisca_hints, h_wasmFull_hints, KHints.S15.core_hints_eq, h_art_hints]
  rfl

/-- Kernel-proven bridge connecting `AEmitData.{fns, hints}` directly to `baCert`. -/
theorem ba_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes baExt [] 0
        AEmitData.fns AEmitData.hints =
      Except.ok (baCert.code, baCert.bounds) := by
  rw [ba_fns_eq, ba_hints_eq]
  exact baCert.compiled.compileModule_eq

end LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked
