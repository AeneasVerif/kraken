/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

/-!
# Computable Emission Data for `Kissat + Bitblast Core + CEC Core` on AAPCS64 Arm64 (`EmitData`)

Pure computable function list `fns` (`523` fns = `421` Kissat + `63` Bitblast Core + `39` CEC Core)
and oracle hint list `hints` (`523` entries) with zero arch cert imports (`0` `Kissat.Build.Arm64`,
`Bitblast.Build.Arm64.{Core,KLinked}`, or `Cec.Build.Arm64.Core` deps), linked directly to
`Cec.Build.Arm64.Linked.cecCert` via `cec_emit_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.EmitData

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.Arm64

/-- Combined Kissat + Bitblast Core + CEC Core function list matching `Linked.cecCert` order. -/
@[expose] def fns : List Fn :=
  (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
    LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan).fns ++
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns ++
  LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns

/-- Combined Kissat + Bitblast Core + CEC Core hint list matching `Linked.cecCert.chunks`. -/
@[expose] def hints : List armIsa.Hints :=
  KEmitData.kissatHints ++
  LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints ++
  LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core.hints

end LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
