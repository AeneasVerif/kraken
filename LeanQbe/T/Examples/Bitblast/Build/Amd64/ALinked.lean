module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmFull
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.Art
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData
import LeanQbe.T.Examples.Arisca.Build.Amd64.WasmFullWrappers
import LeanQbe.T.Examples.Bitblast.Build.BaCommon
import LeanQbe.T.Examples.Bitblast.Build.LinkedElab
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S15

/-! Kernel-checked linked binary certificate for standalone Amd64 Bitblast+ARiSCA. -/

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Examples.Bitblast.Build

public section

def_ba_linked_cert
  (isa := x64Isa) (target := x64Target) (layout := x64Layout)
  (legalTarget := x64LegalTarget) (labelClean := x64LabelClean)
  (ariscaCert := ariscaX64WasmFullCert) (ariscaExt := ariscaX64WasmFullExt)
  (ariscaRelinked := ariscaX64Relinked) (ariscaWrapper := ariscaX64FullWrapperCert)
  (wrapperLC := LeanQbe.T.Examples.Arisca.Build.Amd64.WasmFullWrappers.wrapperLC)
  (hintsOracle := LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.Hints)
  (wasmFullOracle := LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull)
  (coreLC := Core.coreLC)
  (coreOracle := LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core)
  (coreHintsEq := KHints.S15.core_hints_eq)
  (artLC := Art.artLC) (artOracle := LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art)
  (emitFns := AEmitData.fns) (emitHints := AEmitData.hints)

end

end LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked
