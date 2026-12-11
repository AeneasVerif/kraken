/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Logic.FrameCalc.Tactic
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoSyntax

/-!
# Kissat `ArrSet` Auto-Carving & `fcarve` Tactic (`Proofs.Lib.ArrSetAuto`)

Public re-export facade for pure `ArrSet` lemmas (`ArrSetAutoLemmas`) and
`@[scoped framecalc]` / `@[frameproc]` / `fcarve` / `c0_arr_set_lens!` syntax and entrypoints
(`ArrSetAutoSyntax`, delegating to `ArrSetAutoTactics`).
-/
