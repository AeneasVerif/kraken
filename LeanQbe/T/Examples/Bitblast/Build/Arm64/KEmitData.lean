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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.FEmitData
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry

/-!
# Computable Emission Data for `Kissat + Bitblast` on AAPCS64 Arm64 (`KEmitData`)

Pure computable function list `fns` (`518` fns) and oracle hint list `hints` (`518` entries) with
zero arch cert imports (`0` `Kissat.Build.Arm64.Full` or `Bitblast.Build.Arm64.{Core,KEntry}` deps),
used directly by `bv_decide_qbe/c/emit_asm_arm64.lean` and linked to `KLinked.kbCert` via
`KLinked.kb_emit_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64

/-- Combined Kissat + Bitblast function list matching `KLinked.kbCert` order (`518` fns). -/
@[expose] def fns : List Fn :=
  LeanQbe.T.Examples.Kissat.Build.Arm64.FEmitData.fns ++
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns ++
  [LeanQbe.T.Examples.Bitblast.Src.Split.bvSolveBytesFn]

/-- Combined Kissat hint list (`454` entries) in exact `Kissat.Build.Arm64.Full.fullCert` order. -/
@[expose] def kissatHints : List armIsa.Hints :=
  LeanQbe.T.Examples.Kissat.Build.Arm64.FEmitData.hints

/-- Combined Bitblast + Kissat hint list matching `KLinked.kbCert.chunks` (`518` entries). -/
@[expose] def hints : List armIsa.Hints :=
  kissatHints ++ Core.hints ++ KEntry.hints

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
