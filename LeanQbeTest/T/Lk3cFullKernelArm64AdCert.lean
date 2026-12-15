/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS0
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS1
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS2
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS3
public import LeanQbeTest.T.Lk3cFullKernelAssemble
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Layer 3a (`Ind`) + Layer 3b (`Ad`) Assembled Certificates (`Lk3cFullKernelArm64AdCert`)

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkFkIndArm64Cert` on `lkFkIndLayerMod` and `lkFkAdArm64Cert` on `lkFkAdLayerMod` in an
isolated kernel session so `Emit` stays well below 18 GB peak RSS.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdCert

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64AdCert"

public section

run_cmd do
  let indShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelArm64AdS{lkFkIndArm64ShardOfIdx i}"
  let adShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelArm64AdS{lkFkAdArm64ShardOfIdx i}"
  emitDirectAssemble `LeanQbeTest.T.Lk3cFullKernelArm64AdPlan "lkFkIndArm64" indShard
    ``lkFkAdArm64Targ ``lkFkIndArm64Ctx ``lkFkAdArm64Isa ``lkFkIndArm64Ext0
    ``lkFkIndLayerMod ``lkFkIndLayer_fns_wf 0 262144 lkFkIndArm64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk3cFullKernelArm64AdPlan "lkFkAdArm64" adShard
    ``lkFkAdArm64Targ ``lkFkAdArm64Ctx ``lkFkAdArm64Isa ``lkFkAdArm64Ext0
    ``lkFkAdLayerMod ``lkFkAdLayer_fns_wf 0 524288 lkFkAdArm64PlanGroups

@[expose] def lkFkIndArm64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkFkIndArm64AllBnds.map Prod.fst)

theorem lkFkIndArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkFkIndArm64AllCode, lkFkIndArm64AllBnds))
      (lkFkIndArm64AllBnds.map Prod.fst) [] [] 262144 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 262144
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkFkIndArm64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkFkIndArm64All_bnds_all_true

theorem lkFkAdArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkFkAdArm64AllCode, lkFkAdArm64AllBnds))
      (lkFkAdArm64AllBnds.map Prod.fst) [] [] 524288 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 524288
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkFkAdArm64All_bnds_all_true

end

end LeanQbeTest.T.Lk3cFullKernelArm64AdCert
