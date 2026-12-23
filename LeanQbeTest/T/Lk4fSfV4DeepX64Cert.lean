/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdCert
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
public import LeanQbeTest.T.Lk4fSfV4X64IndPlan
public import LeanQbeTest.T.Lk4fSfV4X64Cert
public import LeanQbeTest.T.Lk3cFullKernelAssemble
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdCert
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
meta import LeanQbeTest.T.Lk4fSfV4X64IndPlan
meta import LeanQbeTest.T.Lk4fSfV4X64Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Stage-4 Deep-DAG Delta `8 MiB` Certs (`Lk4fSfV4DeepX64Cert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, zero `sorry`, zero `maxHeartbeats`:
certifies ONLY the `+21` newly authored `KernelV4Deep` delta functions, reusing `100%` of the
`969` `KernelV4` functions and `599` 6-solver functions (`1,568` reused / `1,589` total =
`98.7%` reused):

1. **`lkSfV4DeepPreX64Cert`** (`13` fns = `8` iterative heap-worklist DAG-memoized zero-`.mdata`
   guard fns + `5` deep-DAG TC allocator/callback fns `lk_sf_v4d_{alloc_tc,ad_*}`,
   `lkSfRtX64Ctx`, `maxBound = 8_257_536`).
2. **`lkSfV4DeepDrvX64Cert`** (`8` fns = `lk_sf_v4d_check_decl_hooks` ..
   `lk_sf_v4d_check_single_file_std3`, `CompileCtx.roInd [] [] lkSfV4DeepDrvFnAddrSyms 8257536`,
   `maxBound = 8_388_608`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4DeepX64Cert

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
open LeanQbeTest.T.Lk4fSfV4X64IndPlan
open LeanQbeTest.T.Lk4fSfV4X64Cert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4DeepX64Cert"

public section

/-! ## 1. Segment: Deep-DAG Guard & TC Callbacks (`13` fns, `DirectCertGen`) -/

/-- The `13` pre-`AddDecl` `KernelV4Deep` functions (`8` iterative DAG-memoized zero-`.mdata`
guard fns + `5` deep-DAG TC allocator/callback fns). -/
@[expose] def lkSfV4DeepPre_fns : List Fn :=
  lkSfV4DeepSrc_fns.take 13

/-- The `4` `KernelV4Deep` `AddDecl` indirect-call callbacks (`lk_sf_v4d_ad_*`). -/
@[expose] def lkSfV4DeepAdCb_fns : List Fn :=
  (lkSfV4DeepSrc_fns.drop 9).take 4

/-- Exact external callees of `lkSfV4DeepPre_fns` resolved from `RtLive`, `TcEngine`,
`AdPre12`, and `AdMid23`. -/
@[expose] def lkSfV4DeepPreExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV4DeepPre_fns
        (lkSfRtLive_fns ++ lkSfTcEngine_fns ++ lkSfV3AdPre12_fns ++ lkSfV3AdMid23_fns))

/-- Closed `DirectCertGen` segment module for the `13` pre-`AddDecl` `KernelV4Deep` fns. -/
@[expose] def lkSfV4DeepPreMod : LeanQbe.T.Module :=
  { fns := lkSfV4DeepPre_fns, externs := lkSfV4DeepPreExterns, exits := [] }

/-- Every function in `lkSfV4DeepPreMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4DeepPreMod_fns_wf : ∀ f ∈ lkSfV4DeepPreMod.fns, f.Wf :=
  fun f hf => lkSfV4DeepSrc_fns_wf f (List.mem_of_mem_take hf)

/-- Every `lk_sf_v4d_ad_*` callback belongs to `lkSfV4DeepPreMod.fns`. -/
theorem lkSfV4DeepAdCb_mem_pre : ∀ f ∈ lkSfV4DeepAdCb_fns, f ∈ lkSfV4DeepPreMod.fns := by
  intro f hf
  have hsub : lkSfV4DeepAdCb_fns = (lkSfV4DeepPre_fns.drop 9) := rfl
  rw [hsub] at hf
  exact List.mem_of_mem_drop hf

/-- Per-extern stack bound map for `lkSfV4DeepPreMod`. -/
@[expose] def lkSfV4DeepPreBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

/-- External signature-and-bound environment for `lkSfV4DeepPreMod`. -/
@[expose] def lkSfV4DeepPreX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV4DeepPreExterns lkSfV4DeepPreBoundOf)

run_cmd do
  let ns := `LeanQbeTest.T.Lk4fSfV4DeepX64Cert
  emitDirectPlan "lkSfV4DeepPreX64" ``lkSfRtX64Isa ``lkSfRtX64Ctx
    ``lkSfV4DeepPreX64Ext0 (Lean.mkConst ``lkSfV4DeepPreExterns)
    lkSfRtX64Isa lkSfRtX64Ctx 8 lkSfV4DeepPreX64Ext0
    lkSfV4DeepPre_fns 8257536 5
  emitDirectShard ns "lkSfV4DeepPreX64" ``lkSfRtX64Ctx ``lkSfRtX64Isa 8
    (List.range 13)
  emitDirectAssemble ns "lkSfV4DeepPreX64" (fun _ => ns)
    ``lkSfRtX64Targ ``lkSfRtX64Ctx ``lkSfRtX64Isa ``lkSfV4DeepPreX64Ext0
    ``lkSfV4DeepPreMod ``lkSfV4DeepPreMod_fns_wf 8 8257536
    [(0, 5), (5, 10), (10, 13)]

/-- Exact bound lookup equation for `lkSfV4DeepPreX64Cert`. -/
theorem lkSfV4DeepPreX64Cert_bound_eq (nm : Sym) :
    lkSfV4DeepPreX64Cert.bound nm = (lookupFnBound lkSfV4DeepPreX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV4DeepPreX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- All `13` pre-`AddDecl` `KernelV4Deep` x86-64 directives satisfy `abiClean`. -/
theorem lkSfV4DeepPreX64Code_abiClean : abiClean lkSfV4DeepPreX64AllCode = true := by
  have h0 : abiClean lkSfV4DeepPreX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV4DeepPreX64_g1_code = true := by t_kernel_rfl
  have h2 : abiClean lkSfV4DeepPreX64_g2_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0 (lkSfV2AdX64_abiClean_append _ _ h1 h2)

/-- All `13` pre-`AddDecl` `KernelV4Deep` x86-64 directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV4DeepPreX64Code_noBareRel : noBareRelLabelProg lkSfV4DeepPreX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV4DeepPreX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV4DeepPreX64_g1_code = true := by t_kernel_rfl
  have h2 : noBareRelLabelProg lkSfV4DeepPreX64_g2_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0 (lkSfV2AdX64_noBareRel_append _ _ h1 h2)

/-! ## 2. Segment: Stage-4 Deep-DAG Drivers (`8` fns, `DirectCertGen` + `roInd`) -/

/-- The `8` Stage-4 deep-DAG driver functions (`lk_sf_v4d_check_decl_hooks` ..
`lk_sf_v4d_check_single_file_std3`). -/
@[expose] def lkSfV4DeepDrv_fns : List Fn :=
  lkSfV4DeepSrc_fns.drop 13

/-- Exact external callees of the `8` `KernelV4Deep` driver functions. -/
@[expose] def lkSfV4DeepDrvExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV4DeepDrv_fns
        (lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
         lkSfV2NbHelper_fns ++ lkSfV3AdPre12_fns ++ lkSfV3IndTcWrapSrc_fns ++
         lkSfV3AdMid23_fns ++ lkSfV3IndEntrySrc_fns ++ lkSfSimpleInductV3NestedSrc_fns ++
         lkSfV3GuardCb_fns ++ lkSfV3HfCb_fns ++ lkSfV3AdPost68_fns ++ lkSfV3EntrySrc_fns ++
         lkSfV3HfDriver_fns ++ lkSfSimpleInductV4Src_fns ++ lkSfV4Own_fns ++
         lkSfV4DeepPre_fns))

/-- Closed `DirectCertGen` segment module for the `8` `KernelV4Deep` driver functions. -/
@[expose] def lkSfV4DeepDrvMod : LeanQbe.T.Module :=
  { fns := lkSfV4DeepDrv_fns, externs := lkSfV4DeepDrvExterns, exits := [] }

/-- Every function in `lkSfV4DeepDrvMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4DeepDrvMod_fns_wf : ∀ f ∈ lkSfV4DeepDrvMod.fns, f.Wf :=
  fun f hf => lkSfV4DeepSrc_fns_wf f (List.mem_of_mem_drop hf)

/-- All `6` `.fnAddr` symbols taken by `lkSfV4DeepDrvMod`. -/
@[expose] def lkSfV4DeepDrvFnAddrSyms : List Sym :=
  [ "lk_sf_v4d_ad_check", "lk_sf_v4d_ad_ensure_sort", "lk_sf_v4d_ad_is_prop"
  , "lk_sf_v4d_ad_is_def_eq", "lk_sf_v4_add_inductive_budget"
  , "lk_sf_corevm_exec_cb" ]

/-- `CompileCtx.roInd` context for `lkSfV4DeepDrvMod` (`indBudget = 8_257_536`). -/
@[expose] def lkSfV4DeepDrvX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] lkSfV4DeepDrvFnAddrSyms 8257536

/-- Per-extern stack bound map for `lkSfV4DeepDrvMod`. -/
@[expose] def lkSfV4DeepDrvBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfV3DecSrc_fns.map Fn.name).contains nm then 2048
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4063232
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else if (lkSfV2NbHelper_fns.map Fn.name).contains nm then 8192
  else if (lkSfV3GuardSrc_fns.map Fn.name).contains nm then 2048
  else if (lkSfV3AdCbSrc_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV3IndEntrySrc_fns.map Fn.name).contains nm then 8192000
  else if (lkSfSimpleInductV3NestedSrc_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV3HfCb_fns.map Fn.name).contains nm then 8257536
  else if (lkSfSimpleInductV4Src_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV3EntrySrc_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV3HfDriver_fns.map Fn.name).contains nm then
    (lkSfV3HfDriverX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536
  else if (lkSfV4Own_fns.map Fn.name).contains nm then
    (lkSfV4OwnX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536
  else if (lkSfV4DeepPre_fns.map Fn.name).contains nm then 8257536
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

/-- External signature-and-bound environment for `lkSfV4DeepDrvMod`. -/
@[expose] def lkSfV4DeepDrvX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV4DeepDrvExterns lkSfV4DeepDrvBoundOf)

run_cmd do
  let ns := `LeanQbeTest.T.Lk4fSfV4DeepX64Cert
  emitDirectPlan "lkSfV4DeepDrvX64" ``lkSfV2AdX64Isa ``lkSfV4DeepDrvX64Ctx
    ``lkSfV4DeepDrvX64Ext0 (Lean.mkConst ``lkSfV4DeepDrvExterns)
    lkSfV2AdX64Isa lkSfV4DeepDrvX64Ctx 8 lkSfV4DeepDrvX64Ext0
    lkSfV4DeepDrv_fns 8388608 4
  emitDirectShard ns "lkSfV4DeepDrvX64" ``lkSfV4DeepDrvX64Ctx ``lkSfV2AdX64Isa 8
    (List.range 8)
  emitDirectAssemble ns "lkSfV4DeepDrvX64" (fun _ => ns)
    ``lkSfV2AdX64Targ ``lkSfV4DeepDrvX64Ctx ``lkSfV2AdX64Isa ``lkSfV4DeepDrvX64Ext0
    ``lkSfV4DeepDrvMod ``lkSfV4DeepDrvMod_fns_wf 8 8388608 [(0, 4), (4, 8)]

/-- Exact bound lookup equation for `lkSfV4DeepDrvX64Cert`. -/
theorem lkSfV4DeepDrvX64Cert_bound_eq (nm : Sym) :
    lkSfV4DeepDrvX64Cert.bound nm = (lookupFnBound lkSfV4DeepDrvX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV4DeepDrvX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- All `8` `KernelV4Deep` driver x86-64 directives satisfy `abiClean`. -/
theorem lkSfV4DeepDrvX64Code_abiClean : abiClean lkSfV4DeepDrvX64AllCode = true := by
  have h0 : abiClean lkSfV4DeepDrvX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV4DeepDrvX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0 h1

/-- All `8` `KernelV4Deep` driver x86-64 directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV4DeepDrvX64Code_noBareRel : noBareRelLabelProg lkSfV4DeepDrvX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV4DeepDrvX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV4DeepDrvX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0 h1

end

/-! ## 3. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 lkSfV4DeepPre_fns
#assert_std3 lkSfV4DeepAdCb_fns
#assert_std3 lkSfV4DeepPreExterns
#assert_std3 lkSfV4DeepPreMod
#assert_std3 lkSfV4DeepPreMod_fns_wf
#assert_std3 lkSfV4DeepAdCb_mem_pre
#assert_std3 lkSfV4DeepPreBoundOf
#assert_std3 lkSfV4DeepPreX64Ext0
#assert_std3 lkSfV4DeepPreX64Cert
#assert_std3 lkSfV4DeepPreX64Cert_code_eq
#assert_std3 lkSfV4DeepPreX64Cert_bound_eq
#assert_std3 lkSfV4DeepPreX64Code_abiClean
#assert_std3 lkSfV4DeepPreX64Code_noBareRel
#assert_std3 lkSfV4DeepDrv_fns
#assert_std3 lkSfV4DeepDrvExterns
#assert_std3 lkSfV4DeepDrvMod
#assert_std3 lkSfV4DeepDrvMod_fns_wf
#assert_std3 lkSfV4DeepDrvFnAddrSyms
#assert_std3 lkSfV4DeepDrvX64Ctx
#assert_std3 lkSfV4DeepDrvBoundOf
#assert_std3 lkSfV4DeepDrvX64Ext0
#assert_std3 lkSfV4DeepDrvX64Cert
#assert_std3 lkSfV4DeepDrvX64Cert_code_eq
#assert_std3 lkSfV4DeepDrvX64Cert_bound_eq
#assert_std3 lkSfV4DeepDrvX64Code_abiClean
#assert_std3 lkSfV4DeepDrvX64Code_noBareRel

end LeanQbeTest.T.Lk4fSfV4DeepX64Cert
