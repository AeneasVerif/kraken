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
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 2 (`Tc` & `TcPlain`) Dual-Budget Tarjan SCC Plan

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: condenses all `136`
Lean 4.38.0 functions of `lkSfTcEngineSccMod` ONCE and emits BOTH:
- Pass-2 Mode-V bounds (`1280`/`8704`, `sccB := 16384`, `maxB := 18432`)
- Pass-1 Plain bounds (`1280`/`1536`, `sccBPlain := 6144`, `maxBPlain := 7168`)
sharing the EXACT SAME `lkSfTcArm64AllCode`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64TcPlan

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab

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
  if lkSfRtLiveNames.contains nm then 1280 else 8704

@[expose] def lkSfTcArm64ExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy armLegalTarget lkSfTcEngineExterns lkSfTcArm64BoundOf)

@[expose] def lkSfTcArm64PlainBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280 else 1536

@[expose] def lkSfTcArm64PlainExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy armLegalTarget lkSfTcEngineExterns lkSfTcArm64PlainBoundOf)

@[expose] def lkSfTcArm64ExtSigs : List SigEntry :=
  lkSfTcEngineSccMod.externs.map Extern.sig

@[expose] def lkSfTcArm64ExportBounds : List (Sym × Nat) :=
  lkSfTcEngineSccMod.fns.map fun f => (f.name, 16384)

@[expose] def lkSfTcArm64PlainExportBounds : List (Sym × Nat) :=
  lkSfTcEngineSccMod.fns.map fun f => (f.name, 6144)

run_cmd do
  emitSfSccPlanDual "lkSfTcArm64" ``lkSfTcArm64Isa ``armLegalTarget ``lkSfTcEngineSccMod
    lkSfTcArm64Isa armLegalTarget 0 18432 16384 7168 6144
    lkSfTcArm64ExtBounds lkSfTcArm64PlainExtBounds lkSfTcEngineSccMod.fns

end

end LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
