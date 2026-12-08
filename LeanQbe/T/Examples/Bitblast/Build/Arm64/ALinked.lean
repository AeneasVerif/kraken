module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AriscaCertWasmFull
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Art
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData
import LeanQbe.T.Examples.Arisca.Build.Arm64.WasmFullWrappers
import LeanQbe.T.Examples.Bitblast.Build.BaCommon
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-! Kernel-checked linked binary certificate for standalone Arm64 Bitblast+ARiSCA. -/

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Examples.Bitblast.Build

public section

def_ba_linked_cert
  (isa := armIsa) (target := armTarget) (layout := armLayout)
  (legalTarget := armLegalTarget) (labelClean := armLabelClean)
  (ariscaCert := ariscaArm64WasmFullCert) (ariscaExt := ariscaArm64WasmFullExt)
  (ariscaRelinked := ariscaArm64Relinked) (ariscaWrapper := ariscaArm64FullWrapperCert)
  (wrapperLC := LeanQbe.T.Examples.Arisca.Build.Arm64.WasmFullWrappers.wrapperLC)
  (hintsOracle := LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints)
  (wasmFullOracle := LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull)
  (coreLC := Core.coreLC)
  (coreOracle := LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core)
  (coreHintsEq := KHints.S15.core_hints_eq)
  (artLC := Art.artLC) (artOracle := LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art)
  (emitFns := AEmitData.fns) (emitHints := AEmitData.hints)

end

end LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
