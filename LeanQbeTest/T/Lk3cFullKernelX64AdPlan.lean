/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Layer 3a (`Ind`) + Layer 3b (`Ad`) Verified `DirectCertGen` Plan

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: lowers Layer 3a
(`106` fns, `indBudget := 163840`, `maxBound ≤ 262144`, stratified extern bounds
`4096`/`8192`/`131072`) and Layer 3b (`57` fns, `indBudget := 278528`, `maxBound ≤ 524288`,
stratified extern bounds `4096`/`8192`/`131072`/`262144`), eliminating all `callInd` cycles!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64AdPlan

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3cFullKernelX64AdPlan"

public section

@[expose] def lkFkAdX64Targ : Target := targetNoPostPair x64Target

@[reducible, expose] def lkFkAdX64Isa : Isa := { x64Isa with postPair? := none }

@[expose] def lkFkIndX64Ctx : CompileCtx :=
  CompileCtx.roInd [] []
    [ "lk_fk_ind_whnf", "lk_fk_ind_infer", "lk_fk_ind_check"
    , "lk_fk_ind_ensure_sort", "lk_fk_ind_ensure_type", "lk_fk_ind_is_def_eq" ]
    163840

@[expose] def lkFkIndX64BoundOf (nm : Sym) : Nat :=
  if lkFkRtLiveNames.contains nm then 4096
  else if (lkFkAccHook_fns.map Fn.name).contains nm then 8192
  else 131072

@[expose] def lkFkIndX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkExtBoundsBy x64LegalTarget lkFkIndLayerExterns lkFkIndX64BoundOf)

@[expose] def lkFkAdX64Ctx : CompileCtx :=
  CompileCtx.roInd [] []
    [ "lk_fk_ad_check", "lk_fk_ad_ensure_sort", "lk_fk_ad_is_prop"
    , "lk_fk_ad_is_def_eq", "lk_fk_ad_add_inductive" ]
    278528

@[expose] def lkFkAdX64BoundOf (nm : Sym) : Nat :=
  if lkFkRtLiveNames.contains nm then 4096
  else if (lkFkAccHook_fns.map Fn.name).contains nm then 8192
  else if (lkFkTcEngine_fns.map Fn.name).contains nm then 131072
  else 262144

@[expose] def lkFkAdX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkExtBoundsBy x64LegalTarget lkFkAdLayerExterns lkFkAdX64BoundOf)

/-- Balanced 4-shard assignment for Layer 3a (`Ind`, isolating heavy `mk_rec_infos` (`65`) in
shard 0 and `mk_rec_rules` (`74`) in shard 1 so parallel builds stay well below 24 GB RSS). -/
@[expose] def lkFkIndX64ShardOfIdx (idx : Nat) : Nat :=
  if idx == 65 then 0
  else if idx == 74 then 1
  else if idx == 88 then 2
  else if idx == 76 then 3
  else 2 + (idx % 2)

/-- Balanced 4-shard assignment for Layer 3b (`Ad`). -/
@[expose] def lkFkAdX64ShardOfIdx (idx : Nat) : Nat :=
  idx % 4

run_cmd do
  emitDirectPlan "lkFkIndX64" ``lkFkAdX64Isa ``lkFkIndX64Ctx ``lkFkIndX64Ext0
    (Lean.mkConst ``lkFkIndLayerExterns) lkFkAdX64Isa lkFkIndX64Ctx 8
    lkFkIndX64Ext0 lkFkIndLayer_fns 262144 20
  emitDirectPlan "lkFkAdX64" ``lkFkAdX64Isa ``lkFkAdX64Ctx ``lkFkAdX64Ext0
    (Lean.mkConst ``lkFkAdLayerExterns) lkFkAdX64Isa lkFkAdX64Ctx 8
    lkFkAdX64Ext0 lkFkAdLayer_fns 524288 14

end

end LeanQbeTest.T.Lk3cFullKernelX64AdPlan
