/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints
public import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art

/-!
# Computable Emission Data for `Bitblast + ARiSCA` on AAPCS64 Arm64 (`AEmitData`)

Pure computable function list `fns` (`114` fns) and oracle hint list `hints` (`114` entries) with
zero arch cert imports (`0` `AriscaCert*` or `Bitblast.Build.Arm64.{Core,Art}` deps),
used directly by `bv_decide_qbe/c/emit_arisca_asm_arm64.lean` and linked to `ALinked.baCert` via
`ALinked.ba_emit_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64

/-- Combined ARiSCA + WasmFull + Bitblast Core + ArtSolver function list (`114` fns). -/
@[expose] def fns : List Fn :=
  LeanQbe.T.Examples.Bitblast.Src.ArtSolver.baHostFns

/-- Combined hints matching `ALinked.baCert.chunks` (`ariscaWasmFullCert ++ coreLC ++ artLC`). -/
@[expose] def hints : List armIsa.Hints :=
  LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints.hints ++
  LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull.hints ++
  Core.hints ++
  Art.hints

end LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData
