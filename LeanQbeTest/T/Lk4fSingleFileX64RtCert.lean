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
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Layer 1 (`Rt`) + Layer 1b (`Acc` & `AccPlain`) Assembled Certificates

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkSfRtX64Cert` (`1280` B), `lkSfAccX64Cert` (`8704` B, `indBudget := 8192`), and
`lkSfAccX64PlainCert` (`1536` B, `indBudget := 0`, sharing the EXACT SAME `lkSfAccX64AllCode`),
proving `checkCompileGenResult`, `lkSfCoreVmX64_bound_le_indMv`, and chunked `noBareRelLabelProg`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64RtCert

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtFlat
open LeanQbeTest.T.Lk4fSingleFileSccElab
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
    8 1280 lkSfRtX64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk4fSingleFileX64RtPlan "lkSfAccX64"
    (fun _ => `LeanQbeTest.T.Lk4fSingleFileX64RtS0)
    ``lkSfRtX64Targ ``lkSfAccX64Ctx ``lkSfRtX64Isa ``lkSfAccX64Ext0
    ``lkSfAccHookMod ``lkSfAccHook_fns_wf 8 8704 lkSfAccX64PlanGroups
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSingleFileX64RtPlan "lkSfAccX64" "lkSfAccX64Plain"
    `LeanQbeTest.T.Lk4fSingleFileX64RtS0
    ``lkSfRtX64Targ ``lkSfAccX64PlainCtx ``lkSfRtX64Isa ``lkSfAccX64Ext0
    ``lkSfAccHookMod ``lkSfAccHook_fns_wf 8 1536 lkSfAccX64PlainSrcIdxs

@[expose] def lkSfRtX64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfRtX64AllBnds.map Prod.fst)

theorem lkSfRtX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfRtX64AllCode, lkSfRtX64AllBnds))
      (lkSfRtX64AllBnds.map Prod.fst) [] [] 1280 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 1280
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkSfRtX64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkSfRtX64All_bnds_all_true

theorem lkSfAccX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfAccX64AllCode, lkSfAccX64AllBnds))
      (lkSfAccX64AllBnds.map Prod.fst) [] [] 8704 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 8704
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfAccX64All_bnds_all_true

theorem lkSfAccX64Plain_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfAccX64PlainAllCode, lkSfAccX64PlainAllBnds))
      (lkSfAccX64PlainAllBnds.map Prod.fst) [] [] 1536 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 1536
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfAccX64PlainAll_bnds_all_true

theorem lkSfAccX64PlainCert_code_eq_acc :
    lkSfAccX64PlainCert.code = lkSfAccX64Cert.code := by
  rw [lkSfAccX64PlainCert_code_eq, lkSfAccX64Cert_code_eq]
  rfl

private theorem lkSfRtX64Cert_bound_eq (nm : Sym) :
    lkSfRtX64Cert.bound nm = (lookupFnBound lkSfRtX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfRtX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

theorem lkSfCoreVmX64_bound_le_indMv :
    lkSfRtX64Cert.bound "lk_sf_corevm_exec_cb" ≤ 1024 := by
  have hle : ∀ (bs : List (Sym × Nat)) (nm : Sym) (k : Nat),
      Nat.ble ((lookupFnBound bs nm).getD 0) k = true → (lookupFnBound bs nm).getD 0 ≤ k :=
    fun _ _ _ h => Nat.le_of_ble_eq_true h
  rw [lkSfRtX64Cert_bound_eq]
  exact hle lkSfRtX64AllBnds "lk_sf_corevm_exec_cb" 1024 (by t_kernel_rfl)

theorem lkSfRtX64_noBareRel_append (a b : Kraken.X64.Program)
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
