/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
public import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor

/-!
# Computable Emission Data for Front-Door + CEC + Bitblast + Kissat on AAPCS64 Arm64

Pure computable function list `fns` (`576` fns = `454` Kissat + `63` Bitblast Core + `39` CEC Core
+ `20` Front-Door) and matching oracle hint list `hints` with zero arch cert imports, linked
directly to `Cec.Build.Arm64.FrontDoorLinked.cecFdCert` via `cecFd_emit_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module

/-- Combined `576`-function list matching `FrontDoorLinked.cecFdCert` order. -/
@[expose] def fns : List Fn :=
  EmitData.fns ++ cecFrontDoorPairFns

/-- Combined hint list matching `FrontDoorLinked.cecFdCert.chunks`. -/
@[expose] def hints : List armIsa.Hints :=
  EmitData.hints ++ LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.FrontDoor.hints

end LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData
