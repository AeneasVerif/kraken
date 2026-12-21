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
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 8 MiB Layer 2 (`Tc` & `TcPlain`) Dual-Budget Tarjan SCC Plan
(`Lk4fSfV2X64TcPlan`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: condenses all `136`
Lean 4.38.0 (`c0++1`) functions of `lkSfTcEngineSccMod` ONCE and emits BOTH 8 MiB stack budgets
sharing the EXACT SAME `lkSfV2TcX64AllCode`:
- Pass-1 Plain (`minFloor = 4096`): ext `1280`/`1536`, `sccBPlain := 3_670_016` (`3.5 MiB`),
  `maxBPlain := 3_932_160` (`3.75 MiB`), leaving `4_063_232` (`3.875 MiB`) for `lk_sf_mode_v_cb`.
- Pass-2 Mode-V (`minFloor = 4_194_304` = `4 MiB`): ext `1280`/`4_063_232`,
  `sccB := 7_864_320` (`7.5 MiB`), `maxB := 8_126_464` (`7.75 MiB`), leaving `8_388_608` (`8 MiB`)
  for `L3b` entry.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64TcPlan

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64TcPlan"

public section

@[expose, reducible] def lkSfV2TcX64Isa : Isa :=
  { x64Isa with postPair? := none }

@[expose, reducible] def lkSfV2TcX64Target : Target :=
  targetNoPostPair x64Target

@[expose] def lkSfV2TcX64Layout : TargetLayout lkSfV2TcX64Target where
  progSmall := x64Layout.progSmall
  layoutOf := x64Layout.layoutOf
  prog_layoutOf := x64Layout.prog_layoutOf
  labelsNodup := x64Layout.labelsNodup
  labelsUnique_layoutOf := x64Layout.labelsUnique_layoutOf

theorem lkSfV2TcX64LabelClean : Rega.LabelClean lkSfV2TcX64Isa := by
  have h := x64LabelClean
  cases h
  constructor <;> first
    | assumption
    | (intro _ _ _ _ hm; exact Or.inl hm)
    | (intro _ hu; exact hu)

@[expose] def lkSfV2TcX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280 else 4063232

@[expose] def lkSfV2TcX64ExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfTcEngineExterns lkSfV2TcX64BoundOf)

@[expose] def lkSfV2TcX64PlainBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280 else 1536

@[expose] def lkSfV2TcX64PlainExtBounds : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfTcEngineExterns lkSfV2TcX64PlainBoundOf)

@[expose] def lkSfV2TcX64ExtSigs : List SigEntry :=
  lkSfTcEngineSccMod.externs.map Extern.sig

@[expose] def lkSfV2TcX64ExportBounds : List (Sym × Nat) :=
  lkSfTcEngineSccMod.fns.map fun f => (f.name, 7864320)

@[expose] def lkSfV2TcX64PlainExportBounds : List (Sym × Nat) :=
  lkSfTcEngineSccMod.fns.map fun f => (f.name, 3670016)

run_cmd do
  emitSfSccPlanDual "lkSfV2TcX64" ``lkSfV2TcX64Isa ``x64LegalTarget ``lkSfTcEngineSccMod
    lkSfV2TcX64Isa x64LegalTarget 8 8126464 7864320 3932160 3670016
    lkSfV2TcX64ExtBounds lkSfV2TcX64PlainExtBounds lkSfTcEngineSccMod.fns

end

#assert_std3 lkSfV2TcX64Isa
#assert_std3 lkSfV2TcX64Target
#assert_std3 lkSfV2TcX64Layout
#assert_std3 lkSfV2TcX64LabelClean
#assert_std3 lkSfV2TcX64BoundOf
#assert_std3 lkSfV2TcX64ExtBounds
#assert_std3 lkSfV2TcX64PlainBoundOf
#assert_std3 lkSfV2TcX64PlainExtBounds
#assert_std3 lkSfV2TcX64ExtSigs
#assert_std3 lkSfV2TcX64ExportBounds
#assert_std3 lkSfV2TcX64PlainExportBounds
#assert_std3 lkSfV2TcX64BudgetMod_fns_flat_eq
#assert_std3 lkSfV2TcX64PlainBudgetMod_fns_flat_eq

end LeanQbeTest.T.Lk4fSfV2X64TcPlan
