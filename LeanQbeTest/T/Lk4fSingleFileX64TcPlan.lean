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
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Layer 2 (`Tc`) Tarjan SCC Plan (`Lk4fSingleFileX64TcPlan`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: condenses all `136`
Lean 4.38.0 (`c0++1`) functions of `lkSfTcEngineSccMod` (`80` acyclic singletons + `1` `56`-fn
cyclic SCC; `0` `callInd`, `0` `fnAddr`; exact stratified extern bounds `2048` for Layer 1 and
`4096` for Layer 1b; `maxB := 16384`, `sccB := 12288`) over `lkSfTcX64Isa` (`postPair? := none`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64TcPlan

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk3cFullKernelSccElab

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
  if lkSfRtLiveNames.contains nm then 2048 else 4096

@[expose] def lkSfTcX64ExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfTcEngineExterns lkSfTcX64BoundOf)

@[expose] def lkSfTcX64ExtSigs : List SigEntry :=
  lkSfTcEngineSccMod.externs.map Extern.sig

@[expose] def lkSfTcX64ExportBounds : List (Sym × Nat) :=
  lkSfTcEngineSccMod.fns.map fun f => (f.name, 12288)

run_cmd do
  emitSccPlan "lkSfTcX64" ``lkSfTcX64Isa ``x64LegalTarget ``lkSfTcEngineSccMod
    ``lkSfTcX64ExtBounds lkSfTcX64Isa x64LegalTarget 8 16384 12288
    lkSfTcX64ExtBounds lkSfTcEngineSccMod.fns

end

end LeanQbeTest.T.Lk4fSingleFileX64TcPlan
