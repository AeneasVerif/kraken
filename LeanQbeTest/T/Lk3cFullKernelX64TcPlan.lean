/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernel
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Layer 2 (`Tc`) Tarjan SCC Plan (`Lk3cFullKernelX64TcPlan`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: condenses all `135`
Lean 4.38.0 (`c0++1`) functions of `lkFkTcEngineSccMod` (`79` acyclic singletons + `1` `56`-fn
cyclic SCC; Mode-V-aware `lk_tc_unfold_definition` inside Layer 2; `0` `callInd`, `0` `fnAddr`;
exact stratified extern bounds `4096` for Layer 1 and `8192` for Layer 1b) over
`lkFkTcX64Isa` (`postPair? := none`), emitting computable `lkFkTcX64AllCode`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64TcPlan

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbeTest.T.Lk3cFullKernelSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3cFullKernelX64TcPlan"

public section

@[expose, reducible] def lkFkTcX64Isa : Isa :=
  { x64Isa with postPair? := none }

@[expose, reducible] def lkFkTcX64Target : Target :=
  { x64Target with toIsa := lkFkTcX64Isa }

@[expose] def lkFkTcX64Layout : TargetLayout lkFkTcX64Target where
  progSmall := x64Layout.progSmall
  layoutOf := x64Layout.layoutOf
  prog_layoutOf := x64Layout.prog_layoutOf
  labelsNodup := x64Layout.labelsNodup
  labelsUnique_layoutOf := x64Layout.labelsUnique_layoutOf

theorem lkFkTcX64LabelClean : Rega.LabelClean lkFkTcX64Isa := by
  have h := x64LabelClean
  cases h
  constructor <;> first
    | assumption
    | (intro _ _ _ _ hm; exact Or.inl hm)
    | (intro _ hu; exact hu)

@[expose] def lkFkTcX64BoundOf (nm : Sym) : Nat :=
  if lkFkRtLiveNames.contains nm then 4096 else 8192

@[expose] def lkFkTcX64ExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkExtBoundsBy x64LegalTarget lkFkTcEngineExterns lkFkTcX64BoundOf)

@[expose] def lkFkTcX64ExtSigs : List SigEntry :=
  lkFkTcEngineSccMod.externs.map Extern.sig

@[expose] def lkFkTcX64ExportBounds : List (Sym × Nat) :=
  lkFkTcEngineSccMod.fns.map fun f => (f.name, 65536)

run_cmd do
  emitSccPlan "lkFkTcX64" ``lkFkTcX64Isa ``x64LegalTarget ``lkFkTcEngineSccMod
    ``lkFkTcX64ExtBounds lkFkTcX64Isa x64LegalTarget 8 131072 65536
    lkFkTcX64ExtBounds lkFkTcEngineSccMod.fns

end

end LeanQbeTest.T.Lk3cFullKernelX64TcPlan
