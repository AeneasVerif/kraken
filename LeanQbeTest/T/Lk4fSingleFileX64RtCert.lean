/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSingleFileX64RtFlat
public import LeanQbeTest.T.Lk4fSingleFileX64RtS0
public import LeanQbeTest.T.Lk4fSingleFileX64RtS1
public import LeanQbeTest.T.Lk4fSingleFileX64RtS2
public import LeanQbeTest.T.Lk4fSingleFileX64RtS3
public import LeanQbeTest.T.Lk3cFullKernelAssemble
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Layer 1 (`Rt`) + Layer 1b (`Acc`) Assembled Certificates

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkSfRtX64Cert` (`lkSfRtLiveMod`, `maxBound ≤ 2048`) and `lkSfAccX64Cert` (`lkSfAccHookMod`,
`maxBound ≤ 4096`), and proves `checkCompileGenResult` and chunked `noBareRelLabelProg` for both.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64RtCert

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtFlat
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileX64RtCert"

public section

run_cmd do
  let rtShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSingleFileX64RtS{i % 4}"
  emitDirectAssembleWithFlat `LeanQbeTest.T.Lk4fSingleFileX64RtPlan "lkSfRtX64" rtShard
    ``lkSfRtX64Targ ``lkSfRtX64Ctx ``lkSfRtX64Isa ``lkSfRtX64Ext0
    ``lkSfRtLiveMod ``lkSfRtLive_fns_wf ``lkSfRtX64AllFlat_eq
    8 2048 lkSfRtX64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk4fSingleFileX64RtPlan "lkSfAccX64"
    (fun _ => `LeanQbeTest.T.Lk4fSingleFileX64RtS0)
    ``lkSfRtX64Targ ``lkSfAccX64Ctx ``lkSfRtX64Isa ``lkSfAccX64Ext0
    ``lkSfAccHookMod ``lkSfAccHook_fns_wf 8 4096 lkSfAccX64PlanGroups

@[expose] def lkSfRtX64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfRtX64AllBnds.map Prod.fst)

theorem lkSfRtX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfRtX64AllCode, lkSfRtX64AllBnds))
      (lkSfRtX64AllBnds.map Prod.fst) [] [] 2048 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 2048
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkSfRtX64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkSfRtX64All_bnds_all_true

theorem lkSfAccX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfAccX64AllCode, lkSfAccX64AllBnds))
      (lkSfAccX64AllBnds.map Prod.fst) [] [] 4096 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 4096
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfAccX64All_bnds_all_true

theorem lkSfRtX64_noBareRel_append (a b : _root_.Program)
    (ha : Amd64.Native.noBareRelLabelProg a = true)
    (hb : Amd64.Native.noBareRelLabelProg b = true) :
    Amd64.Native.noBareRelLabelProg (a ++ b) = true := by
  rw [Amd64.Native.noBareRelLabelProg_append, ha, hb]; rfl

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk4fSingleFileX64RtPlan
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfRtX64Isa)
  let noBareC := Lean.mkConst ``Amd64.Native.noBareRelLabelProg
  let appThmC := Lean.mkConst ``lkSfRtX64_noBareRel_append
  let nG := lkSfRtX64PlanGroups.length
  Lean.Elab.Command.liftCoreM do
    let mut gCodeEs : Array Lean.Expr := #[]
    let mut gPfNs : Array Lean.Name := #[]
    for gIdx in [:nG] do
      let gc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfRtX64_g{gIdx}_code")
      let hNm := ns ++ Lean.Name.mkSimple s!"lkSfRtX64_g{gIdx}_noBareRel"
      addKernelEqThm hNm boolTy (Lean.mkApp noBareC gc) trueE .zero
      gCodeEs := gCodeEs.push gc
      gPfNs := gPfNs.push hNm
    let mut accCode := gCodeEs[nG - 1]!
    let mut accPf := Lean.mkConst gPfNs[nG - 1]!
    for revI in [1:nG] do
      let gIdx := nG - 1 - revI
      let gc := gCodeEs[gIdx]!
      let gPf := Lean.mkConst gPfNs[gIdx]!
      accPf := Lean.mkAppN appThmC #[gc, accCode, gPf, accPf]
      accCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy gc accCode
    let allCodeE := Lean.mkConst (planNs ++ `lkSfRtX64AllCode)
    let allTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy
      (Lean.mkApp noBareC allCodeE) trueE
    addCertThm (ns ++ `lkSfRtX64AllCode_noBareRel) allTy accPf

theorem lkSfAccX64AllCode_noBareRel :
    Amd64.Native.noBareRelLabelProg lkSfAccX64AllCode = true := by
  t_kernel_rfl

end

end LeanQbeTest.T.Lk4fSingleFileX64RtCert
