/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
public import LeanQbeTest.T.Lk3cFullKernelArm64RtFlat
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS0
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS1
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS2
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS3
public import LeanQbeTest.T.Lk3cFullKernelAssemble
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Layer 1 (`Rt`) + Layer 1b (`Acc`) Assembled Certificates (`Lk3cFullKernelArm64RtCert`)

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkFkRtArm64Cert` on `lkFkRtLiveSwarMod` and `lkFkAccArm64Cert` on `lkFkAccHookMod` in an
isolated kernel session so `Emit` stays well below 18 GB peak RSS.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtCert

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
open LeanQbeTest.T.Lk3cFullKernelArm64RtFlat
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64RtCert"

public section

run_cmd do
  let rtShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelArm64RtS{i % 4}"
  emitDirectAssembleWithFlat `LeanQbeTest.T.Lk3cFullKernelArm64RtPlan "lkFkRtArm64" rtShard
    ``lkFkRtArm64Targ ``lkFkRtArm64Ctx ``lkFkRtArm64Isa ``lkFkRtArm64Ext0
    ``lkFkRtLiveSwarMod ``lkFkRtLiveSwar_fns_wf ``lkFkRtArm64AllFlat_eq
    0 4096 lkFkRtArm64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk3cFullKernelArm64RtPlan "lkFkAccArm64"
    (fun _ => `LeanQbeTest.T.Lk3cFullKernelArm64RtS0)
    ``lkFkRtArm64Targ ``lkFkAccArm64Ctx ``lkFkRtArm64Isa ``lkFkAccArm64Ext0
    ``lkFkAccHookMod ``lkFkAccHook_fns_wf 0 8192 lkFkAccArm64PlanGroups

@[expose] def lkFkRtArm64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkFkRtArm64AllBnds.map Prod.fst)

theorem lkFkRtArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkFkRtArm64AllCode, lkFkRtArm64AllBnds))
      (lkFkRtArm64AllBnds.map Prod.fst) [] [] 4096 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 4096
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkFkRtArm64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkFkRtArm64All_bnds_all_true

theorem lkFkAccArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkFkAccArm64AllCode, lkFkAccArm64AllBnds))
      (lkFkAccArm64AllBnds.map Prod.fst) [] [] 8192 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 8192
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkFkAccArm64All_bnds_all_true

end

end LeanQbeTest.T.Lk3cFullKernelArm64RtCert
