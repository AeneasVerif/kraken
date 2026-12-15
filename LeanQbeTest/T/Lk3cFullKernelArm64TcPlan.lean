/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernel
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Layer 2 (`Tc`) Tarjan SCC Plan (`Lk3cFullKernelArm64TcPlan`)

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: condenses all `135`
Lean 4.38.0 (`c0++1`) functions of `lkFkTcEngineSccMod` (`79` acyclic singletons + `1` `56`-fn
cyclic SCC; Mode-V-aware `lk_tc_unfold_definition` inside Layer 2; `0` `callInd`, `0` `fnAddr`;
exact stratified extern bounds `4096` for Layer 1 and `8192` for Layer 1b) over
`lkFkTcArm64Isa` (`postPair? := none`), emitting computable `lkFkTcArm64AllCode`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbeTest.T.Lk3cFullKernelSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64TcPlan"

public section

@[expose, reducible] def lkFkTcArm64Isa : Isa :=
  { armIsa with postPair? := none }

@[expose, reducible] def lkFkTcArm64Target : Target :=
  { armTarget with toIsa := lkFkTcArm64Isa }

@[expose] def lkFkTcArm64Layout : TargetLayout lkFkTcArm64Target where
  progSmall := armLayout.progSmall
  layoutOf := armLayout.layoutOf
  prog_layoutOf := armLayout.prog_layoutOf
  labelsNodup := armLayout.labelsNodup
  labelsUnique_layoutOf := armLayout.labelsUnique_layoutOf

theorem lkFkTcArm64LabelClean : Rega.LabelClean lkFkTcArm64Isa := by
  have h := armLabelClean
  cases h
  constructor <;> first
    | assumption
    | (intro _ _ _ _ hm; exact Or.inl hm)
    | (intro _ hu; exact hu)

@[expose] def lkFkTcArm64BoundOf (nm : Sym) : Nat :=
  if lkFkRtLiveNames.contains nm then 4096 else 8192

@[expose] def lkFkTcArm64ExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkExtBoundsBy armLegalTarget lkFkTcEngineExterns lkFkTcArm64BoundOf)

@[expose] def lkFkTcArm64ExtSigs : List SigEntry :=
  lkFkTcEngineSccMod.externs.map Extern.sig

@[expose] def lkFkTcArm64ExportBounds : List (Sym × Nat) :=
  lkFkTcEngineSccMod.fns.map fun f => (f.name, 65536)

run_cmd do
  emitSccPlan "lkFkTcArm64" ``lkFkTcArm64Isa ``armLegalTarget ``lkFkTcEngineSccMod
    ``lkFkTcArm64ExtBounds lkFkTcArm64Isa armLegalTarget 0 131072 65536
    lkFkTcArm64ExtBounds lkFkTcEngineSccMod.fns

end

end LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
