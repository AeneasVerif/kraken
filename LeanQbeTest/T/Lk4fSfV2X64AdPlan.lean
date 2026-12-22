/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbeTest.T.Lk4fSingleFileCommon
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 8 MiB Layer 1b (`Acc`), Layer 2nb (`NbHelper`), Layer 3b (`Ad`), & Pass-1 Plan
(`Lk4fSfV2X64AdPlan`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`, ZERO Layer-3a
`Env/Inductive*` functions:
- `lkSfV2AccX64` (`13` fns, `indBudget := 4_060_000`, `maxBound ≤ 4_063_232`, matching
  `Lk4fSfV2X64TcPlan.lkSfV2TcX64BoundOf` and sharing the EXACT SAME x86-64 code as
  `lkSfAccX64PlainCert`!)
- `lkSfV2NbHelperX64` (`13` fns, `indBudget := 4096`, `maxBound ≤ 8192`, externs `1280`/`1536`)
- `lkSfV2AdX64` (`108` fns, `indBudget := 8_257_536`, `maxBound ≤ 8_388_608 = maxNativeStack8M`,
  externs `1280`/`4_063_232`/`8_126_464`/`8192`)
- Pass-1 sub-plans reusing the EXACT SAME compiled `lkSfV2AdX64` code:
  - `lkSfV2SyncX64Plain` (`1` fn `lk_sf_v2_sync_ctx_env`, index `1`, `allowCallInd := false`,
    `maxBound ≤ 3_936_256`)
  - `lkSfV2CbCoreX64` (`17` fns `lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns`, indices `69..85`,
    `indBudget := 4096`, `maxBound ≤ 4_000_000`)
  - `lkSfV2AccelCbX64` (`1` fn `lk_sf_v2_accel_cb`, index `95`, `allowCallInd := false`,
    `maxBound ≤ 4_060_000 ≤ lkSfV2AccX64Ctx.indBudget`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64AdPlan

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64AdPlan"

public section

@[expose] def lkSfV2AdX64Targ : Target := targetNoPostPair x64Target

@[reducible, expose] def lkSfV2AdX64Isa : Isa := { x64Isa with postPair? := none }

/-- Layer 1b Mode-V `CompileCtx` with `indBudget := 4_060_000` covering Pass-1 `lk_sf_v2_accel_cb`
(`≤ 4_060_000` B) inside the `8 MiB` stack layout. -/
@[expose] def lkSfV2AccX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 4060000

@[expose] def lkSfV2AccX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBounds x64LegalTarget lkSfAccHookExterns 1280)

/-- Layer 2nb pure NativeBin helper `CompileCtx` (`indBudget := 4096` covering `bvSolve = 2048`,
`cec = 2072`, `arisca = 784`). -/
@[expose] def lkSfV2NbHelperX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 4096

@[expose] def lkSfV2NbHelperX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280 else 1536

@[expose] def lkSfV2NbHelperX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV2NbHelperExterns lkSfV2NbHelperX64BoundOf)

/-- Code-only view of `lkSfV2AdLayerMod` (`rodata := []`, definitionally identical `fns` and
`externs`) for `DirectCertGen` compilation. -/
@[expose] def lkSfV2AdLayerCodeMod : LeanQbe.T.Module :=
  { fns := lkSfV2AdLayer_fns, externs := lkSfV2AdLayerExterns, exits := [], rodata := [] }

/-- Layer 3b Pass-2 `CompileCtx` (`indBudget := 8_257_536` = `7.875 MiB`, `128 KiB` above
`L2 = 8_126_464` and `128 KiB` below `maxNativeStack8M = 8_388_608`). -/
@[expose] def lkSfV2AdX64Ctx : CompileCtx :=
  CompileCtx.roInd []
    [ "lk_sf_native_bin_table", "lk_sf_native_bin_count"
    , "lk_sf_v2_builtin_mv_bytes", "lk_sf_v2_builtin_mv_len_val" ]
    [ "lk_sf_v2_ad_check", "lk_sf_v2_ad_ensure_sort", "lk_sf_v2_ad_is_prop"
    , "lk_sf_v2_ad_is_def_eq", "lk_sf_v2_ad_add_inductive"
    , "lk_sf_corevm_exec_cb", "lk_sf_v2_accel_cb" ]
    8257536

@[expose] def lkSfV2AdX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4063232
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else 8192

@[expose] def lkSfV2AdX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfV2AdLayerExterns lkSfV2AdX64BoundOf)

/-- Pass-1 `SyncPlain` module (`1` fn `lk_sf_v2_sync_ctx_env`, index `1` of `lkSfV2AdLayer_fns`). -/
@[expose] def lkSfV2SyncExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns [lk_sf_v2_sync_ctx_env] (lkSfRtCoreEnv_fns ++ lkSfTcEngine_fns))

@[expose] def lkSfV2SyncMod : LeanQbe.T.Module :=
  { fns := [lk_sf_v2_sync_ctx_env], externs := lkSfV2SyncExterns, exits := [] }

theorem lkSfV2Sync_fns_wf : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV2SyncMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  exact lk_sf_v2_sync_ctx_env_wf

@[expose] def lkSfV2SyncX64PlainCtx : CompileCtx :=
  { CompileCtx.roInd [] [] [] 0 with caps := { allowTables := false, allowCallInd := false } }

@[expose] def lkSfV2SyncX64PlainExt0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBounds x64LegalTarget lkSfV2SyncExterns 3932160)

/-- Pass-1 `CbCore` module (`17` fns: `lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns`, indices
`69..85` of `lkSfV2AdLayer_fns`). -/
@[expose] def lkSfV2CbCore_fns : List Fn :=
  lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns

@[expose] def lkSfV2CbCoreExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV2CbCore_fns
        (lkSfRtCoreEnv_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
          lkSfV2NbHelper_fns ++ [lk_sf_v2_sync_ctx_env]))

@[expose] def lkSfV2CbCoreMod : LeanQbe.T.Module :=
  { fns := lkSfV2CbCore_fns, externs := lkSfV2CbCoreExterns, exits := [] }

theorem lkSfV2CbCore_fns_wf : ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV2ModeVSrc_fns_wf f h1
  · exact lkSfV2NbCbSrc_fns_wf f h2

@[expose] def lkSfV2CbCoreX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 4096

@[expose] def lkSfV2CbCoreX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 1536
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 3932160
  else if (lkSfV2NbHelper_fns.map Fn.name).contains nm then 8192
  else 3936256

@[expose] def lkSfV2CbCoreX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfV2CbCoreExterns lkSfV2CbCoreX64BoundOf)

/-- Pass-1 `AccelCb` module (`1` fn `lk_sf_v2_accel_cb`, index `95` of `lkSfV2AdLayer_fns`). -/
@[expose] def lkSfV2AccelCbExterns : List Extern :=
  by_elab
    return mkSfExternListExpr (collectUsedExterns [lk_sf_v2_accel_cb] lkSfV2CbCore_fns)

@[expose] def lkSfV2AccelCbMod : LeanQbe.T.Module :=
  { fns := [lk_sf_v2_accel_cb], externs := lkSfV2AccelCbExterns, exits := [] }

theorem lkSfV2AccelCb_fns_wf : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV2AccelCbMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  exact lk_sf_v2_accel_cb_wf

@[expose] def lkSfV2AccelCbX64Ctx : CompileCtx :=
  { CompileCtx.roInd [] [] [] 0 with caps := { allowTables := false, allowCallInd := false } }

@[expose] def lkSfV2AccelCbX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBounds x64LegalTarget lkSfV2AccelCbExterns 4000000)

/-- Balanced 4-shard assignment for Option-B Layer 3b (`lkSfV2AdX64`, `108` fns = `27`/shard). -/
@[expose] def lkSfV2AdX64ShardOfIdx (idx : Nat) : Nat :=
  idx % 4

run_cmd do
  emitDirectPlan "lkSfV2AccX64" ``lkSfV2AdX64Isa ``lkSfV2AccX64Ctx ``lkSfV2AccX64Ext0
    (Lean.mkConst ``lkSfAccHookExterns) lkSfV2AdX64Isa lkSfV2AccX64Ctx 8
    lkSfV2AccX64Ext0 lkSfAccHook_fns 4063232 13
  emitDirectPlan "lkSfV2NbHelperX64" ``lkSfV2AdX64Isa ``lkSfV2NbHelperX64Ctx
    ``lkSfV2NbHelperX64Ext0 (Lean.mkConst ``lkSfV2NbHelperExterns)
    lkSfV2AdX64Isa lkSfV2NbHelperX64Ctx 8 lkSfV2NbHelperX64Ext0 lkSfV2NbHelper_fns 8192 13
  emitDirectPlan "lkSfV2AdX64" ``lkSfV2AdX64Isa ``lkSfV2AdX64Ctx ``lkSfV2AdX64Ext0
    (Lean.mkConst ``lkSfV2AdLayerExterns) lkSfV2AdX64Isa lkSfV2AdX64Ctx 8
    lkSfV2AdX64Ext0 lkSfV2AdLayer_fns 8388608 18
  emitDirectSubPlan "lkSfV2AdX64" "lkSfV2SyncX64Plain" ``lkSfV2AdX64Isa ``lkSfV2SyncX64PlainExt0
    (Lean.mkConst ``lkSfV2SyncExterns) lkSfV2AdX64Isa lkSfV2SyncX64PlainCtx 8
    lkSfV2SyncX64PlainExt0 lkSfV2SyncMod.fns [1] 3936256
  emitDirectSubPlan "lkSfV2AdX64" "lkSfV2CbCoreX64" ``lkSfV2AdX64Isa ``lkSfV2CbCoreX64Ext0
    (Lean.mkConst ``lkSfV2CbCoreExterns) lkSfV2AdX64Isa lkSfV2CbCoreX64Ctx 8
    lkSfV2CbCoreX64Ext0 lkSfV2CbCoreMod.fns (List.range' 69 17) 4000000
  emitDirectSubPlan "lkSfV2AdX64" "lkSfV2AccelCbX64" ``lkSfV2AdX64Isa ``lkSfV2AccelCbX64Ext0
    (Lean.mkConst ``lkSfV2AccelCbExterns) lkSfV2AdX64Isa lkSfV2AccelCbX64Ctx 8
    lkSfV2AccelCbX64Ext0 lkSfV2AccelCbMod.fns [95] 4060000

end

#assert_std3 lkSfV2AdX64Targ
#assert_std3 lkSfV2AdX64Isa
#assert_std3 lkSfV2AccX64Ctx
#assert_std3 lkSfV2AccX64Ext0
#assert_std3 lkSfV2NbHelperX64Ctx
#assert_std3 lkSfV2NbHelperX64BoundOf
#assert_std3 lkSfV2NbHelperX64Ext0
#assert_std3 lkSfV2AdLayerCodeMod
#assert_std3 lkSfV2AdX64Ctx
#assert_std3 lkSfV2AdX64BoundOf
#assert_std3 lkSfV2AdX64Ext0
#assert_std3 lkSfV2SyncExterns
#assert_std3 lkSfV2SyncMod
#assert_std3 lkSfV2Sync_fns_wf
#assert_std3 lkSfV2SyncX64PlainCtx
#assert_std3 lkSfV2SyncX64PlainExt0
#assert_std3 lkSfV2CbCore_fns
#assert_std3 lkSfV2CbCoreExterns
#assert_std3 lkSfV2CbCoreMod
#assert_std3 lkSfV2CbCore_fns_wf
#assert_std3 lkSfV2CbCoreX64Ctx
#assert_std3 lkSfV2CbCoreX64BoundOf
#assert_std3 lkSfV2CbCoreX64Ext0
#assert_std3 lkSfV2AccelCbExterns
#assert_std3 lkSfV2AccelCbMod
#assert_std3 lkSfV2AccelCb_fns_wf
#assert_std3 lkSfV2AccelCbX64Ctx
#assert_std3 lkSfV2AccelCbX64Ext0
#assert_std3 lkSfV2AdX64ShardOfIdx

end LeanQbeTest.T.Lk4fSfV2X64AdPlan
