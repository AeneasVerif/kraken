/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
public import LeanQbeTest.T.Lk3cFullKernelX64RtFlat
public import LeanQbeTest.T.Lk3cFullKernelX64RtS0
public import LeanQbeTest.T.Lk3cFullKernelX64RtS1
public import LeanQbeTest.T.Lk3cFullKernelX64RtS2
public import LeanQbeTest.T.Lk3cFullKernelX64RtS3
public import LeanQbeTest.T.Lk3cFullKernelAssemble
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Layer 1 (`Rt`) + Layer 1b (`Acc`) Assembled Certificates (`Lk3cFullKernelX64RtCert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkFkRtX64Cert` on `lkFkRtLiveMod` and `lkFkAccX64Cert` on `lkFkAccHookMod` in an
isolated kernel session so `Emit` stays well below 18 GB peak RSS.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64RtCert

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelX64RtFlat
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3cFullKernelX64RtCert"

public section

run_cmd do
  let rtShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelX64RtS{i % 4}"
  emitDirectAssembleWithFlat `LeanQbeTest.T.Lk3cFullKernelX64RtPlan "lkFkRtX64" rtShard
    ``lkFkRtX64Targ ``lkFkRtX64Ctx ``lkFkRtX64Isa ``lkFkRtX64Ext0
    ``lkFkRtLiveMod ``lkFkRtLive_fns_wf ``lkFkRtX64AllFlat_eq
    8 4096 lkFkRtX64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk3cFullKernelX64RtPlan "lkFkAccX64"
    (fun _ => `LeanQbeTest.T.Lk3cFullKernelX64RtS0)
    ``lkFkRtX64Targ ``lkFkAccX64Ctx ``lkFkRtX64Isa ``lkFkAccX64Ext0
    ``lkFkAccHookMod ``lkFkAccHook_fns_wf 8 8192 lkFkAccX64PlanGroups

@[expose] def lkFkRtX64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkFkRtX64AllBnds.map Prod.fst)

theorem lkFkRtX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkFkRtX64AllCode, lkFkRtX64AllBnds))
      (lkFkRtX64AllBnds.map Prod.fst) [] [] 4096 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 4096
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkFkRtX64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkFkRtX64All_bnds_all_true

theorem lkFkAccX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkFkAccX64AllCode, lkFkAccX64AllBnds))
      (lkFkAccX64AllBnds.map Prod.fst) [] [] 8192 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 8192
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkFkAccX64All_bnds_all_true

end

end LeanQbeTest.T.Lk3cFullKernelX64RtCert
