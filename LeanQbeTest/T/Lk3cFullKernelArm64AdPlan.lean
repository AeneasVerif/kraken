/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Layer 3a (`Ind`) + Layer 3b (`Ad`) Verified `DirectCertGen` Plan

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: lowers Layer 3a
(`106` fns, `indBudget := 163840`, `maxBound ≤ 262144`, stratified extern bounds
`4096`/`8192`/`131072`) and Layer 3b (`57` fns, `indBudget := 278528`, `maxBound ≤ 524288`,
stratified extern bounds `4096`/`8192`/`131072`/`262144`), eliminating all `callInd` cycles!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64AdPlan"

public section

@[expose] def lkFkAdArm64Targ : Target := targetNoPostPair armTarget

@[reducible, expose] def lkFkAdArm64Isa : Isa := { armIsa with postPair? := none }

@[expose] def lkFkIndArm64Ctx : CompileCtx :=
  CompileCtx.roInd [] []
    [ "lk_fk_ind_whnf", "lk_fk_ind_infer", "lk_fk_ind_check"
    , "lk_fk_ind_ensure_sort", "lk_fk_ind_ensure_type", "lk_fk_ind_is_def_eq" ]
    163840

@[expose] def lkFkIndArm64BoundOf (nm : Sym) : Nat :=
  if lkFkRtLiveNames.contains nm then 4096
  else if (lkFkAccHook_fns.map Fn.name).contains nm then 8192
  else 131072

@[expose] def lkFkIndArm64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkExtBoundsBy armLegalTarget lkFkIndLayerExterns lkFkIndArm64BoundOf)

@[expose] def lkFkAdArm64Ctx : CompileCtx :=
  CompileCtx.roInd [] []
    [ "lk_fk_ad_check", "lk_fk_ad_ensure_sort", "lk_fk_ad_is_prop"
    , "lk_fk_ad_is_def_eq", "lk_fk_ad_add_inductive" ]
    278528

@[expose] def lkFkAdArm64BoundOf (nm : Sym) : Nat :=
  if lkFkRtLiveNames.contains nm then 4096
  else if (lkFkAccHook_fns.map Fn.name).contains nm then 8192
  else if (lkFkTcEngine_fns.map Fn.name).contains nm then 131072
  else 262144

@[expose] def lkFkAdArm64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkExtBoundsBy armLegalTarget lkFkAdLayerExterns lkFkAdArm64BoundOf)

/-- Balanced 4-shard assignment for Layer 3a (`Ind`, isolating heavy `mk_rec_infos` (`65`) in
shard 0 and `mk_rec_rules` (`74`) in shard 1 so parallel builds stay well below 24 GB RSS). -/
@[expose] def lkFkIndArm64ShardOfIdx (idx : Nat) : Nat :=
  if idx == 65 then 0
  else if idx == 74 then 1
  else if idx == 88 then 2
  else if idx == 76 then 3
  else 2 + (idx % 2)

/-- Balanced 4-shard assignment for Layer 3b (`Ad`). -/
@[expose] def lkFkAdArm64ShardOfIdx (idx : Nat) : Nat :=
  idx % 4

run_cmd do
  emitDirectPlan "lkFkIndArm64" ``lkFkAdArm64Isa ``lkFkIndArm64Ctx ``lkFkIndArm64Ext0
    (Lean.mkConst ``lkFkIndLayerExterns) lkFkAdArm64Isa lkFkIndArm64Ctx 0
    lkFkIndArm64Ext0 lkFkIndLayer_fns 262144 20
  emitDirectPlan "lkFkAdArm64" ``lkFkAdArm64Isa ``lkFkAdArm64Ctx ``lkFkAdArm64Ext0
    (Lean.mkConst ``lkFkAdLayerExterns) lkFkAdArm64Isa lkFkAdArm64Ctx 0
    lkFkAdArm64Ext0 lkFkAdLayer_fns 524288 14

end

end LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
