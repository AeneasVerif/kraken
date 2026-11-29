/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AriscaCert
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Art
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-!
# Zero-Recomp Modular Linked Certificate for `Bitblast + ARiSCA` (AAPCS64 Arm64)

Assembles `baCert := (Core.coreLC.append ariscaArm64Cert).append Art.artLC` with zero ARiSCA
cert recompilation (`0` edits to `AriscaCert*`) and links it directly to computable
`AEmitData.{fns, hints}` (`ba_emit_eq`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AriscaCert
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab

/-- Intermediate linked module `bbCoreFns ++ ariscaFns` (`108` fns, `0` externs, `0` exits). -/
@[expose] def baCoreMod : Module :=
  { fns := bbCoreFns ++ ariscaFns, externs := [], exits := [] }

/-- Combined Bitblast Core + ARiSCA + ArtSolver linked module (`114` fns). -/
@[expose] def baMod : Module := ariscaSolverModule

theorem h_baCore_fns :
    baCoreMod.fns = bbCoreModule.fns ++ ariscaModule.fns :=
  rfl

theorem h_baCore_link :
    checkLinkList armLayout [] (Core.coreLC.chunks ++ ariscaArm64Cert.chunks) = true := by
  t_kernel_rfl

/-- Intermediate cert linking `Bitblast.Build.Arm64.Core` and `Arm64.AriscaCert`. -/
@[expose] noncomputable def baCoreCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean baCoreMod [] [] 0 2048 :=
  Core.coreLC.append ariscaArm64Cert h_baCore_fns h_baCore_link

theorem h_ba_fns :
    baMod.fns = baCoreMod.fns ++ artSolverModule.fns :=
  rfl

theorem h_ba_link :
    checkLinkList armLayout [] (baCoreCert.chunks ++ Art.artLC.chunks) = true := by
  t_kernel_rfl

/-- Modular linked cert `(Core.coreLC.append ariscaArm64Cert).append Art.artLC`
(`maxBound = 2048`). -/
@[expose] noncomputable def baCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean baMod [] [] 0 2048 :=
  baCoreCert.append Art.artLC h_ba_fns h_ba_link

theorem ba_fns_eq : AEmitData.fns = chunksFns baCert.chunks := by
  change baMod.fns = chunksFns baCert.chunks
  exact baCert.fns_eq

theorem ba_bound_le : baCert.bound "bv_solve_bytes_art" ≤ 2048 :=
  baCert.bound_le_max "bv_solve_bytes_art"

theorem ba_bounds_le : baCert.bounds.all (fun p => Nat.ble p.2 2048) = true := by
  t_kernel_rfl

private theorem h_arisca_hints :
    LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints.hints =
      chunksHints ariscaArm64Cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints

private theorem h_art_hints :
    LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art.hints =
      chunksHints Art.artLC.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art

theorem ba_hints_eq : AEmitData.hints = chunksHints baCert.chunks := by
  change (LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints ++
      LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints.hints) ++
    LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art.hints =
    chunksHints ((Core.coreLC.chunks ++ ariscaArm64Cert.chunks) ++ Art.artLC.chunks)
  rw [chunksHints_append, chunksHints_append,
    KHints.S15.core_hints_eq, h_arisca_hints, h_art_hints]
  rfl

/-- Kernel-proven bridge connecting `AEmitData.{fns, hints}` directly to `baCert`. -/
theorem ba_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        AEmitData.fns AEmitData.hints =
      Except.ok (baCert.code, baCert.bounds) := by
  rw [ba_fns_eq, ba_hints_eq]
  exact baCert.compiled.compileModule_eq

end LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
