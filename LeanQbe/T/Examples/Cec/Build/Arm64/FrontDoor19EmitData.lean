/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
public import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19

/-!
# Computable Emission Data for AIGER 1.9 Front-Door + CEC + Bitblast + Kissat on Arm64

Pure computable function list `fns` (`584` fns = `454` Kissat + `63` Bitblast Core + `39` CEC Core
+ `28` Front-Door 1.9) and matching oracle hint list `hints`, linked directly to
`Cec.Build.Arm64.FrontDoor19Linked.cecFd19Cert` via `cecFd19_emit_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19EmitData

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module

/-- Combined `584`-function list matching `FrontDoor19Linked.cecFd19Cert` order. -/
@[expose] def fns : List Fn :=
  EmitData.fns ++ cecFd19PairFns

/-- Combined hint list matching `FrontDoor19Linked.cecFd19Cert.chunks`. -/
@[expose] def hints : List armIsa.Hints :=
  EmitData.hints ++ LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor19.hints

end LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoor19EmitData
