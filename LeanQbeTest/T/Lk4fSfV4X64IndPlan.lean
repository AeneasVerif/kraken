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
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdCert
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
public import LeanQbeTest.T.Lk3cFullKernelAssemble
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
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
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Stage-4 Inductive `DirectCertGen` Plan (`Lk4fSfV4X64IndPlan`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
emits the `DirectCertGen` plan (`lkSfV4IndX64`) for the `25` newly authored Stage-4 inductive
functions (`17` `SimpleInductV4Core` + `8` `SimpleInductV4`, `maxBound = 8_257_536`) so kernel
checking shards cleanly across `Lk4fSfV4X64IndS0..S4` inside `-m 14G`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4X64IndPlan

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4X64IndPlan"

public section

/-- Exact external callees of the `25` newly authored Stage-4 inductive functions. -/
@[expose] def lkSfV4IndExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfSimpleInductV4Src_fns
        (lkSfRtLive_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++ lkSfV3AdPre12_fns ++
         lkSfV3IndTcWrapSrc_fns ++ lkSfV3AdMid23_fns ++ lkSfV3IndEntrySrc_fns ++
         lkSfSimpleInductV3NestedSrc_fns))

/-- Closed `DirectCertGen` segment module for the `25` new Stage-4 inductive functions. -/
@[expose] def lkSfV4IndMod : LeanQbe.T.Module :=
  { fns := lkSfSimpleInductV4Src_fns, externs := lkSfV4IndExterns, exits := [] }

/-- Every function in `lkSfV4IndMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4IndMod_fns_wf : ∀ f ∈ lkSfV4IndMod.fns, f.Wf :=
  lkSfSimpleInductV4Src_fns_wf

/-- Tighter stack bound witness (`≤ 8_224_768`) for `lk_sf_v3n_add_inductive_budget`. -/
theorem lkSfV3Nested_addInd_bound_le_8224768 :
    lkSfV3NestedX64Cert.bound "lk_sf_v3n_add_inductive_budget" ≤ 8224768 := by
  rw [lkSfV3NestedX64Cert_bound_eq]
  exact Nat.le_of_ble_eq_true (by t_kernel_rfl)

/-- Per-extern stack bound map for `lkSfV4IndMod`. -/
@[expose] def lkSfV4IndBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4063232
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else if (lkSfV3IndEntrySrc_fns.map Fn.name).contains nm then 8192000
  else if (lkSfSimpleInductV3NestedSrc_fns.map Fn.name).contains nm then 8224768
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8192000

/-- External signature-and-bound environment for `lkSfV4IndMod`. -/
@[expose] def lkSfV4IndX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV4IndExterns lkSfV4IndBoundOf)

run_cmd do
  emitDirectPlan "lkSfV4IndX64" ``lkSfRtX64Isa ``lkSfRtX64Ctx ``lkSfV4IndX64Ext0
    (Lean.mkConst ``lkSfV4IndExterns) lkSfRtX64Isa lkSfRtX64Ctx 8
    lkSfV4IndX64Ext0 lkSfSimpleInductV4Src_fns 8257536 5

end

#assert_std3 lkSfV4IndExterns
#assert_std3 lkSfV4IndMod
#assert_std3 lkSfV4IndMod_fns_wf
#assert_std3 lkSfV3Nested_addInd_bound_le_8224768
#assert_std3 lkSfV4IndBoundOf
#assert_std3 lkSfV4IndX64Ext0

end LeanQbeTest.T.Lk4fSfV4X64IndPlan
