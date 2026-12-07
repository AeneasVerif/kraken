/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Cec.Src.Module

/-!
# Proof-Free CEC v2 + Bitblast Core + Kissat Linked Module Definitions (`Cec.KissatLinkMod`)

Pure `Src`-only module definitions (`cecKbCoreModOf`, `cecLinkedModOf`, `cecLinkedMod`,
`cecPlanLinkedMod`) factored out of `Cec.KissatLink` so `Cec.Build.*.Linked` certificates do not
transitively `public import Kissat.Proofs.Full` or `Cec.Proofs.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.KissatLink

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec.Src.Module

/-- Intermediate linked module `K.link bbCoreModule` (`K.fns ++ bbCoreFns`). -/
@[expose] def cecKbCoreModOf (K : Module) : Module :=
  K.link bbCoreModule

/-- Closed linked CEC v2 module `(K.link bbCoreModule).link cecCoreModule`
(`(K.fns ++ bbCoreFns) ++ cecCoreFns`, `externs = K.externs`, `exits = []`). -/
@[expose] def cecLinkedModOf (K : Module) : Module :=
  (cecKbCoreModOf K).link cecCoreModule

/-- Un-inlined closed linked CEC v2 module (`454 + 63 + 39 = 556` functions, `0` externs). -/
@[expose] def cecLinkedMod : Module :=
  cecLinkedModOf kissatModule

/-- Plan-inlined closed linked CEC v2 module matching M4 `KLinked.kbCoreMod ++ cecCoreFns`. -/
@[expose] def cecPlanLinkedMod : Module :=
  cecLinkedModOf (kissatModule.inlinePlan fullPlan)

end LeanQbe.T.Examples.Cec.KissatLink
