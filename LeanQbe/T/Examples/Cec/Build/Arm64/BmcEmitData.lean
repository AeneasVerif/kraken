/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
public import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc

/-!
# Computable Emission Data for AIGER 1.9 BMC + CEC + Bitblast + Kissat on Arm64

Pure computable function list `fns` (`580` fns = `454` Kissat + `63` Bitblast Core + `39` CEC Core
+ `24` BMC) and matching oracle hint list `hints`, linked directly to
`Cec.Build.Arm64.BmcLinked.bmcCert` via `bmc_emit_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.BmcEmitData

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Cec.Bmc.Src.Module

/-- Combined `580`-function list matching `BmcLinked.bmcCert` order. -/
@[expose] def fns : List Fn :=
  EmitData.fns ++ aigBmcFns

/-- Combined hint list matching `BmcLinked.bmcCert.chunks`. -/
@[expose] def hints : List armIsa.Hints :=
  EmitData.hints ++ LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc.hints

end LeanQbe.T.Examples.Cec.Build.Arm64.BmcEmitData
