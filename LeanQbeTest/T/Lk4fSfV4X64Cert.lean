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
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdCert
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
public import LeanQbeTest.T.Lk4fSfV4X64IndPlan
public import LeanQbeTest.T.Lk4fSfV4X64IndS0
public import LeanQbeTest.T.Lk4fSfV4X64IndS1
public import LeanQbeTest.T.Lk4fSfV4X64IndS2
public import LeanQbeTest.T.Lk4fSfV4X64IndS3
public import LeanQbeTest.T.Lk4fSfV4X64IndS4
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
meta import LeanQbeTest.T.Lk4fSfV4X64IndS0
meta import LeanQbeTest.T.Lk4fSfV4X64IndS1
meta import LeanQbeTest.T.Lk4fSfV4X64IndS2
meta import LeanQbeTest.T.Lk4fSfV4X64IndS3
meta import LeanQbeTest.T.Lk4fSfV4X64IndS4
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Stage-4 Delta `8 MiB` Certs (`Lk4fSfV4X64Cert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
certifies ONLY the `+34` newly authored Stage-4 delta functions (`25` `SimpleInductV4` +
`9` `KernelV4`), reusing `100%` of the `935` `KernelV3HighFuel` functions and `599` 6-solver
functions (`1,534` reused / `1,568` total = `97.8%` reused!):

1. **`lkSfV4IndX64Cert`** (`25` `SimpleInductV4` fns, `maxBound = 8_257_536`, assembled from
   shards `Lk4fSfV4X64IndS0..S4`, proving `lkSfV4Ind_addInd_bound_le` for indirect dispatch).
2. **`lkSfV4OwnX64Cert`** (`9` `KernelV4` fns = `1` large-closure decoder + `8` `lk_sf_v4_*`
   drivers, `CompileCtx.roInd [] [] lkSfV4OwnFnAddrSyms 8257536`, `maxBound = 8_388_608`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4X64Cert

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
open LeanQbeTest.T.Lk4fSfV4X64IndS0
open LeanQbeTest.T.Lk4fSfV4X64IndS1
open LeanQbeTest.T.Lk4fSfV4X64IndS2
open LeanQbeTest.T.Lk4fSfV4X64IndS3
open LeanQbeTest.T.Lk4fSfV4X64IndS4

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4X64Cert"

public section

/-! ## 1. Segment: Stage-4 Big Single & 2-Type Mutual Inductives (`25` fns, `DirectCertGen`) -/

run_cmd do
  let shardOf (i : Nat) : Lean.Name :=
    if i < 13 then `LeanQbeTest.T.Lk4fSfV4X64IndS0
    else if i < 16 then `LeanQbeTest.T.Lk4fSfV4X64IndS1
    else if i < 19 then `LeanQbeTest.T.Lk4fSfV4X64IndS2
    else if i < 21 then `LeanQbeTest.T.Lk4fSfV4X64IndS3
    else `LeanQbeTest.T.Lk4fSfV4X64IndS4
  emitDirectAssemble `LeanQbeTest.T.Lk4fSfV4X64IndPlan "lkSfV4IndX64" shardOf
    ``lkSfRtX64Targ ``lkSfRtX64Ctx ``lkSfRtX64Isa ``lkSfV4IndX64Ext0
    ``Lk4fSfV4X64IndPlan.lkSfV4IndMod ``lkSfV4IndMod_fns_wf 8 8257536
    [(0, 5), (5, 10), (10, 15), (15, 20), (20, 25)]

/-- Exact bound lookup equation for `lkSfV4IndX64Cert`. -/
theorem lkSfV4IndX64Cert_bound_eq (nm : Sym) :
    lkSfV4IndX64Cert.bound nm = (lookupFnBound lkSfV4IndX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV4IndX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- `lk_sf_v4_add_inductive_budget` fits inside the `8_257_536 B` indirect-call ceiling. -/
theorem lkSfV4Ind_addInd_bound_le :
    lkSfV4IndX64Cert.bound "lk_sf_v4_add_inductive_budget" ≤ 8257536 :=
  lkSfV4IndX64Cert.bound_le_max "lk_sf_v4_add_inductive_budget"

/-- All `25` Stage-4 inductive x86-64 directives satisfy `abiClean`. -/
theorem lkSfV4IndX64Code_abiClean : abiClean lkSfV4IndX64AllCode = true := by
  have h0 : abiClean lkSfV4IndX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV4IndX64_g1_code = true := by t_kernel_rfl
  have h2 : abiClean lkSfV4IndX64_g2_code = true := by t_kernel_rfl
  have h3 : abiClean lkSfV4IndX64_g3_code = true := by t_kernel_rfl
  have h4 : abiClean lkSfV4IndX64_g4_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0
    (lkSfV2AdX64_abiClean_append _ _ h1
      (lkSfV2AdX64_abiClean_append _ _ h2
        (lkSfV2AdX64_abiClean_append _ _ h3 h4)))

/-- All `25` Stage-4 inductive x86-64 directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV4IndX64Code_noBareRel : noBareRelLabelProg lkSfV4IndX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV4IndX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV4IndX64_g1_code = true := by t_kernel_rfl
  have h2 : noBareRelLabelProg lkSfV4IndX64_g2_code = true := by t_kernel_rfl
  have h3 : noBareRelLabelProg lkSfV4IndX64_g3_code = true := by t_kernel_rfl
  have h4 : noBareRelLabelProg lkSfV4IndX64_g4_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0
    (lkSfV2AdX64_noBareRel_append _ _ h1
      (lkSfV2AdX64_noBareRel_append _ _ h2
        (lkSfV2AdX64_noBareRel_append _ _ h3 h4)))

/-! ## 2. Segment: Stage-4 Decoder + Unified Drivers (`9` fns, `DirectCertGen` + `roInd`) -/

/-- Exact external callees of the `9` newly authored `KernelV4` driver functions. -/
@[expose] def lkSfV4OwnExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV4Own_fns
        (lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
         lkSfV2NbHelper_fns ++ lkSfV3AdPre12_fns ++ lkSfV3IndTcWrapSrc_fns ++
         lkSfV3AdMid23_fns ++ lkSfV3IndEntrySrc_fns ++ lkSfSimpleInductV3NestedSrc_fns ++
         lkSfV3GuardCb_fns ++ lkSfV3HfCb_fns ++ lkSfV3AdPost68_fns ++ lkSfV3EntrySrc_fns ++
         lkSfV3HfDriver_fns ++ lkSfSimpleInductV4Src_fns))

/-- Closed `DirectCertGen` segment module for the `9` `KernelV4` driver functions. -/
@[expose] def lkSfV4OwnMod : LeanQbe.T.Module :=
  { fns := lkSfV4Own_fns, externs := lkSfV4OwnExterns, exits := [] }

/-- Every function in `lkSfV4OwnMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4OwnMod_fns_wf : ∀ f ∈ lkSfV4OwnMod.fns, f.Wf :=
  lkSfV4Own_fns_wf

/-- All `6` `.fnAddr` symbols taken by `lkSfV4OwnMod`. -/
@[expose] def lkSfV4OwnFnAddrSyms : List Sym :=
  [ "lk_sf_v3hf_ad_check", "lk_sf_v3hf_ad_ensure_sort", "lk_sf_v3hf_ad_is_prop"
  , "lk_sf_v3hf_ad_is_def_eq", "lk_sf_v4_add_inductive_budget"
  , "lk_sf_corevm_exec_cb" ]

/-- `CompileCtx.roInd` context for `lkSfV4OwnMod` (`indBudget = 8_257_536`). -/
@[expose] def lkSfV4OwnX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] lkSfV4OwnFnAddrSyms 8257536

/-- Per-extern stack bound map for `lkSfV4OwnMod`. -/
@[expose] def lkSfV4OwnBoundOf (nm : Sym) : Nat :=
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
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

/-- External signature-and-bound environment for `lkSfV4OwnMod`. -/
@[expose] def lkSfV4OwnX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV4OwnExterns lkSfV4OwnBoundOf)

run_cmd do
  let ns := `LeanQbeTest.T.Lk4fSfV4X64Cert
  emitDirectPlan "lkSfV4OwnX64" ``lkSfV2AdX64Isa ``lkSfV4OwnX64Ctx
    ``lkSfV4OwnX64Ext0 (Lean.mkConst ``lkSfV4OwnExterns)
    lkSfV2AdX64Isa lkSfV4OwnX64Ctx 8 lkSfV4OwnX64Ext0
    lkSfV4Own_fns 8388608 5
  emitDirectShard ns "lkSfV4OwnX64" ``lkSfV4OwnX64Ctx ``lkSfV2AdX64Isa 8
    (List.range 9)
  emitDirectAssemble ns "lkSfV4OwnX64" (fun _ => ns)
    ``lkSfV2AdX64Targ ``lkSfV4OwnX64Ctx ``lkSfV2AdX64Isa ``lkSfV4OwnX64Ext0
    ``lkSfV4OwnMod ``lkSfV4OwnMod_fns_wf 8 8388608 [(0, 5), (5, 9)]

/-- Exact bound lookup equation for `lkSfV4OwnX64Cert`. -/
theorem lkSfV4OwnX64Cert_bound_eq (nm : Sym) :
    lkSfV4OwnX64Cert.bound nm = (lookupFnBound lkSfV4OwnX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV4OwnX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- All `9` `KernelV4` driver x86-64 directives satisfy `abiClean`. -/
theorem lkSfV4OwnX64Code_abiClean : abiClean lkSfV4OwnX64AllCode = true := by
  have h0 : abiClean lkSfV4OwnX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV4OwnX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0 h1

/-- All `9` `KernelV4` driver x86-64 directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV4OwnX64Code_noBareRel : noBareRelLabelProg lkSfV4OwnX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV4OwnX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV4OwnX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0 h1

end

/-! ## 3. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 lkSfV4IndX64Cert
#assert_std3 lkSfV4IndX64Cert_code_eq
#assert_std3 lkSfV4IndX64Cert_bound_eq
#assert_std3 lkSfV4Ind_addInd_bound_le
#assert_std3 lkSfV4IndX64Code_abiClean
#assert_std3 lkSfV4IndX64Code_noBareRel
#assert_std3 lkSfV4OwnExterns
#assert_std3 lkSfV4OwnMod
#assert_std3 lkSfV4OwnMod_fns_wf
#assert_std3 lkSfV4OwnFnAddrSyms
#assert_std3 lkSfV4OwnX64Ctx
#assert_std3 lkSfV4OwnBoundOf
#assert_std3 lkSfV4OwnX64Ext0
#assert_std3 lkSfV4OwnX64Cert
#assert_std3 lkSfV4OwnX64Cert_code_eq
#assert_std3 lkSfV4OwnX64Cert_bound_eq
#assert_std3 lkSfV4OwnX64Code_abiClean
#assert_std3 lkSfV4OwnX64Code_noBareRel

end LeanQbeTest.T.Lk4fSfV4X64Cert
