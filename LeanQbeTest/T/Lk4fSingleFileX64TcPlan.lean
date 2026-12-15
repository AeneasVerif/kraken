/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbeTest.T.Lk4fSingleFileCommon
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Layer 2 (`Tc` & `TcPlain`) Dual-Budget Tarjan SCC Plan (`Lk4fSingleFileX64TcPlan`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: condenses all `136`
Lean 4.38.0 (`c0++1`) functions of `lkSfTcEngineSccMod` ONCE and emits BOTH:
- Pass-2 Mode-V bounds (`1280`/`8704`, `sccB := 16384`, `maxB := 18432`)
- Pass-1 Plain bounds (`1280`/`1536`, `sccBPlain := 6144`, `maxBPlain := 7168`)
sharing the EXACT SAME `lkSfTcX64AllCode`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64TcPlan

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileX64TcPlan"

public section

@[expose, reducible] def lkSfTcX64Isa : Isa :=
  { x64Isa with postPair? := none }

@[expose, reducible] def lkSfTcX64Target : Target :=
  targetNoPostPair x64Target

@[expose] def lkSfTcX64Layout : TargetLayout lkSfTcX64Target where
  progSmall := x64Layout.progSmall
  layoutOf := x64Layout.layoutOf
  prog_layoutOf := x64Layout.prog_layoutOf
  labelsNodup := x64Layout.labelsNodup
  labelsUnique_layoutOf := x64Layout.labelsUnique_layoutOf

theorem lkSfTcX64LabelClean : Rega.LabelClean lkSfTcX64Isa := by
  have h := x64LabelClean
  cases h
  constructor <;> first
    | assumption
    | (intro _ _ _ _ hm; exact Or.inl hm)
    | (intro _ hu; exact hu)

@[expose] def lkSfTcX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280 else 8704

@[expose] def lkSfTcX64ExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfTcEngineExterns lkSfTcX64BoundOf)

@[expose] def lkSfTcX64PlainBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280 else 1536

@[expose] def lkSfTcX64PlainExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfTcEngineExterns lkSfTcX64PlainBoundOf)

@[expose] def lkSfTcX64ExtSigs : List SigEntry :=
  lkSfTcEngineSccMod.externs.map Extern.sig

@[expose] def lkSfTcX64ExportBounds : List (Sym × Nat) :=
  lkSfTcEngineSccMod.fns.map fun f => (f.name, 16384)

@[expose] def lkSfTcX64PlainExportBounds : List (Sym × Nat) :=
  lkSfTcEngineSccMod.fns.map fun f => (f.name, 6144)

run_cmd do
  emitSfSccPlanDual "lkSfTcX64" ``lkSfTcX64Isa ``x64LegalTarget ``lkSfTcEngineSccMod
    lkSfTcX64Isa x64LegalTarget 8 18432 16384 7168 6144
    lkSfTcX64ExtBounds lkSfTcX64PlainExtBounds lkSfTcEngineSccMod.fns

end

end LeanQbeTest.T.Lk4fSingleFileX64TcPlan
