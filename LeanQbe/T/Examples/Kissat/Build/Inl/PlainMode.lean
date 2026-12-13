/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Examples.Kissat.Src.PlainMode
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Examples.Kissat.Src.Config
meta import LeanQbe.T.Examples.Kissat.Src.PlainMode

/-!
# Plan-Inlined Subsystem `PlainMode` (`Config` + `PlainMode`, `44` functions)

Materializes all `44` post-renorm `TFlatFn`s (`17` `Config.fns` + `27` `PlainMode.fns`) via
`inline_seg!` (`plan := []`) so dual-arch `Build.{Amd64,Arm64}.PlainMode` `seg_cert!` uses the
fast staged `compileModuleFlat` path with zero PHOAS kernel re-reduction.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.PlainMode

open LeanQbe.T
open scoped LeanQbe.T

inline_seg! inl
  (LeanQbe.T.Examples.Kissat.Src.Config.fns ++ LeanQbe.T.Examples.Kissat.Src.PlainMode.fns)
  (plan := ([] : InlPlan))

end LeanQbe.T.Examples.Kissat.Build.Inl.PlainMode
