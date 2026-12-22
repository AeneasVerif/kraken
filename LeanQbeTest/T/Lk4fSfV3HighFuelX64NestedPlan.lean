/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdCert
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk3cFullKernelAssemble
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdCert
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V3-Nested Inductive `DirectCertGen` Plan (`Lk4fSfV3HighFuelX64NestedPlan`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
emits the `DirectCertGen` plan (`lkSfV3NestedX64`) for the `19` newly authored
`SimpleInductV3Nested` functions (`lkSfSimpleInductV3NestedSrc_fns`, `maxBound = 8_257_536`)
so kernel checking shards cleanly across `Lk4fSfV3HighFuelX64NestedS0..S2` inside `-m 12G`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV3BudgetX64Cert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3HighFuelX64NestedPlan"

public section

/-- Exact external callees of the `19` newly authored `SimpleInductV3Nested` functions. -/
@[expose] def lkSfV3NestedExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfSimpleInductV3NestedSrc_fns
        (lkSfRtLive_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++ lkSfV3AdPre12_fns ++
         lkSfV3IndTcWrapSrc_fns ++ lkSfV3AdMid23_fns ++ lkSfV3IndEntrySrc_fns))

/-- Closed `DirectCertGen` segment module for the `19` new `SimpleInductV3Nested` functions. -/
@[expose] def lkSfV3NestedMod : LeanQbe.T.Module :=
  { fns := lkSfSimpleInductV3NestedSrc_fns, externs := lkSfV3NestedExterns, exits := [] }

/-- Every function in `lkSfV3NestedMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV3NestedMod_fns_wf : ∀ f ∈ lkSfV3NestedMod.fns, f.Wf :=
  lkSfSimpleInductV3NestedSrc_fns_wf

/-- Tighter stack bound witness (`≤ 8_192_000`) for `lk_sf_v3_add_inductive_budget`. -/
theorem lkSfV3IndEntry_bound_le_8192000 :
    lkSfV3IndEntryX64Cert.bound "lk_sf_v3_add_inductive_budget" ≤ 8192000 :=
  Nat.le_of_ble_eq_true (by t_kernel_rfl)

/-- Stack bound witness (`≤ 8_192_000`) for `lk_sf_v3_alloc_tc_budget`. -/
theorem lkSfV3IndTcAlloc_bound_le_8192000 :
    lkSfV3IndTcWrapX64Cert.bound "lk_sf_v3_alloc_tc_budget" ≤ 8192000 :=
  Nat.le_of_ble_eq_true (by t_kernel_rfl)

/-- Per-extern stack bound map for `lkSfV3NestedMod`. -/
@[expose] def lkSfV3NestedBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4063232
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else if (lkSfV3IndEntrySrc_fns.map Fn.name).contains nm then 8192000
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8192000

/-- External signature-and-bound environment for `lkSfV3NestedMod`. -/
@[expose] def lkSfV3NestedX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV3NestedExterns lkSfV3NestedBoundOf)

run_cmd do
  emitDirectPlan "lkSfV3NestedX64" ``lkSfRtX64Isa ``lkSfRtX64Ctx ``lkSfV3NestedX64Ext0
    (Lean.mkConst ``lkSfV3NestedExterns) lkSfRtX64Isa lkSfRtX64Ctx 8
    lkSfV3NestedX64Ext0 lkSfSimpleInductV3NestedSrc_fns 8257536 5

end

#assert_std3 lkSfV3NestedExterns
#assert_std3 lkSfV3NestedMod
#assert_std3 lkSfV3NestedMod_fns_wf
#assert_std3 lkSfV3IndEntry_bound_le_8192000
#assert_std3 lkSfV3IndTcAlloc_bound_le_8192000
#assert_std3 lkSfV3NestedBoundOf
#assert_std3 lkSfV3NestedX64Ext0

end LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
