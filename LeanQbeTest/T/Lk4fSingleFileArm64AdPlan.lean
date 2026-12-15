/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk4fSingleFileCommon
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 3a (`Ind`) + Layer 3b (`Ad`) Verified `DirectCertGen` Plan

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: lowers Layer 3a
(`108` fns, `indBudget := 18432`, `maxBound <= 22528`, stratified extern bounds
`2048`/`4096`/`16384`) and Layer 3b (`50` fns, `indBudget := 24576`,
`maxBound <= 32768 = maxNativeStack`, stratified extern bounds `2048`/`4096`/`16384`/`22528`),
eliminating all `callInd` cycles while fitting strictly within `maxNativeStack`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64AdPlan

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64AdPlan"

public section

@[expose] def lkSfAdArm64Targ : Target := targetNoPostPair armTarget

@[reducible, expose] def lkSfAdArm64Isa : Isa := { armIsa with postPair? := none }

@[expose] def lkSfIndArm64Ctx : CompileCtx :=
  CompileCtx.roInd [] []
    [ "lk_sf_ind_whnf", "lk_sf_ind_infer", "lk_sf_ind_check"
    , "lk_sf_ind_ensure_sort", "lk_sf_ind_ensure_type", "lk_sf_ind_is_def_eq" ]
    18432

@[expose] def lkSfIndArm64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 2048
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4096
  else 16384

@[expose] def lkSfIndArm64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy armLegalTarget lkSfIndLayerExterns lkSfIndArm64BoundOf)

@[expose] def lkSfAdArm64Ctx : CompileCtx :=
  CompileCtx.roInd [] []
    [ "lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop"
    , "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive"
    , "lk_sf_corevm_exec_cb", "lk_sf_mode_v_cb" ]
    24576

@[expose] def lkSfAdArm64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 2048
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4096
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 16384
  else 22528

@[expose] def lkSfAdArm64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy armLegalTarget lkSfAdLayerExterns lkSfAdArm64BoundOf)

/-- Balanced 4-shard assignment for Layer 3a (`Ind`, isolating heavy `mk_rec_infos` (`66`) in
shard 0 and `mk_rec_rules` (`75`) in shard 1 so parallel builds stay well below 24 GB RSS). -/
@[expose] def lkSfIndArm64ShardOfIdx (idx : Nat) : Nat :=
  if idx == 66 then 0
  else if idx == 75 then 1
  else if idx == 89 then 2
  else if idx == 77 then 3
  else 2 + (idx % 2)

/-- Balanced 4-shard assignment for Layer 3b (`Ad`). -/
@[expose] def lkSfAdArm64ShardOfIdx (idx : Nat) : Nat :=
  idx % 4

run_cmd do
  emitDirectPlan "lkSfIndArm64" ``lkSfAdArm64Isa ``lkSfIndArm64Ctx ``lkSfIndArm64Ext0
    (Lean.mkConst ``lkSfIndLayerExterns) lkSfAdArm64Isa lkSfIndArm64Ctx 0
    lkSfIndArm64Ext0 lkSfIndLayer_fns 22528 20
  emitDirectPlan "lkSfAdArm64" ``lkSfAdArm64Isa ``lkSfAdArm64Ctx ``lkSfAdArm64Ext0
    (Lean.mkConst ``lkSfAdLayerExterns) lkSfAdArm64Isa lkSfAdArm64Ctx 0
    lkSfAdArm64Ext0 lkSfAdLayer_fns 32768 14

end

end LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
