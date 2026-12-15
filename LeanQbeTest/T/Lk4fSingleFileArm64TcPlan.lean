/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk4fSingleFileCommon
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 2 (`Tc`) Tarjan SCC Plan (`Lk4fSingleFileArm64TcPlan`)

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: condenses all `136`
Lean 4.38.0 functions of `lkSfTcEngineSccMod` (`80` acyclic singletons + `1` `56`-fn cyclic SCC;
Mode-V-aware `lk_tc_unfold_definition` inside Layer 2; `0` `callInd`, `0` `fnAddr`; exact
stratified extern bounds `2048` for Layer 1 and `4096` for Layer 1b) over `lkSfTcArm64Target :=
targetNoPostPair armTarget`, emitting computable `lkSfTcArm64AllCode`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64TcPlan

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk3cFullKernelSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64TcPlan"

public section

@[expose, reducible] def lkSfTcArm64Isa : Isa :=
  { armIsa with postPair? := none }

@[expose, reducible] def lkSfTcArm64Target : Target :=
  targetNoPostPair armTarget

@[expose] def lkSfTcArm64Layout : TargetLayout lkSfTcArm64Target where
  progSmall := armLayout.progSmall
  layoutOf := armLayout.layoutOf
  prog_layoutOf := armLayout.prog_layoutOf
  labelsNodup := armLayout.labelsNodup
  labelsUnique_layoutOf := armLayout.labelsUnique_layoutOf

theorem lkSfTcArm64LabelClean : Rega.LabelClean lkSfTcArm64Isa := by
  have h := armLabelClean
  cases h
  constructor <;> first
    | assumption
    | (intro _ _ _ _ hm; exact Or.inl hm)
    | (intro _ hu; exact hu)

@[expose] def lkSfTcArm64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 2048 else 4096

@[expose] def lkSfTcArm64ExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy armLegalTarget lkSfTcEngineExterns lkSfTcArm64BoundOf)

@[expose] def lkSfTcArm64ExtSigs : List SigEntry :=
  lkSfTcEngineSccMod.externs.map Extern.sig

@[expose] def lkSfTcArm64ExportBounds : List (Sym × Nat) :=
  lkSfTcEngineSccMod.fns.map fun f => (f.name, 12288)

run_cmd do
  emitSccPlan "lkSfTcArm64" ``lkSfTcArm64Isa ``armLegalTarget ``lkSfTcEngineSccMod
    ``lkSfTcArm64ExtBounds lkSfTcArm64Isa armLegalTarget 0 16384 12288
    lkSfTcArm64ExtBounds lkSfTcEngineSccMod.fns

end

end LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
