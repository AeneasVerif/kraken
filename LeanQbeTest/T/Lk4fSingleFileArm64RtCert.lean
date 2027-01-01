/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
public import LeanQbeTest.T.Lk4fSingleFileArm64RtFlat
public import LeanQbeTest.T.Lk4fSingleFileArm64RtS0
public import LeanQbeTest.T.Lk4fSingleFileArm64RtS1
public import LeanQbeTest.T.Lk4fSingleFileArm64RtS2
public import LeanQbeTest.T.Lk4fSingleFileArm64RtS3
public import LeanQbeTest.T.Lk3cFullKernelAssemble
public import LeanQbe.T.Arm64.Native.ByteSemRo
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 1 (`Rt`) + Layer 1b (`Acc` & `AccPlain`) Assembled Certificates

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkSfRtArm64Cert` (`1280` B), `lkSfAccArm64Cert` (`8704` B, `indBudget := 8192`), and
`lkSfAccArm64PlainCert` (`1536` B, `indBudget := 0`, sharing the EXACT SAME `lkSfAccArm64AllCode`),
proving `checkCompileGenResult`, `lkSfCoreVmArm64_bound_le_indMv`, and chunked `noLitAddrProgRo`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64RtCert

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
open LeanQbeTest.T.Lk4fSingleFileArm64RtFlat
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64RtCert"

public section

run_cmd do
  let rtShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSingleFileArm64RtS{i % 4}"
  emitDirectAssembleWithFlat `LeanQbeTest.T.Lk4fSingleFileArm64RtPlan "lkSfRtArm64" rtShard
    ``lkSfRtArm64Targ ``lkSfRtArm64Ctx ``lkSfRtArm64Isa ``lkSfRtArm64Ext0
    ``lkSfRtLiveSwarMod ``lkSfRtLiveSwar_fns_wf ``lkSfRtArm64AllFlat_eq
    0 1280 lkSfRtArm64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk4fSingleFileArm64RtPlan "lkSfAccArm64"
    (fun _ => `LeanQbeTest.T.Lk4fSingleFileArm64RtS0)
    ``lkSfRtArm64Targ ``lkSfAccArm64Ctx ``lkSfRtArm64Isa ``lkSfAccArm64Ext0
    ``lkSfAccHookMod ``lkSfAccHook_fns_wf 0 8704 lkSfAccArm64PlanGroups
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSingleFileArm64RtPlan "lkSfAccArm64" "lkSfAccArm64Plain"
    `LeanQbeTest.T.Lk4fSingleFileArm64RtS0
    ``lkSfRtArm64Targ ``lkSfAccArm64PlainCtx ``lkSfRtArm64Isa ``lkSfAccArm64Ext0
    ``lkSfAccHookMod ``lkSfAccHook_fns_wf 0 1536 lkSfAccArm64PlainSrcIdxs

@[expose] def lkSfRtArm64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfRtArm64AllBnds.map Prod.fst)

theorem lkSfRtArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkSfRtArm64AllCode, lkSfRtArm64AllBnds))
      (lkSfRtArm64AllBnds.map Prod.fst) [] [] 1280 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 1280
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkSfRtArm64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkSfRtArm64All_bnds_all_true

theorem lkSfAccArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkSfAccArm64AllCode, lkSfAccArm64AllBnds))
      (lkSfAccArm64AllBnds.map Prod.fst) [] [] 8704 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 8704
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfAccArm64All_bnds_all_true

theorem lkSfAccArm64Plain_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkSfAccArm64PlainAllCode, lkSfAccArm64PlainAllBnds))
      (lkSfAccArm64PlainAllBnds.map Prod.fst) [] [] 1536 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 1536
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfAccArm64PlainAll_bnds_all_true

theorem lkSfAccArm64PlainCert_code_eq_acc :
    lkSfAccArm64PlainCert.code = lkSfAccArm64Cert.code := by
  rw [lkSfAccArm64PlainCert_code_eq, lkSfAccArm64Cert_code_eq]
  rfl

private theorem lkSfRtArm64Cert_bound_eq (nm : Sym) :
    lkSfRtArm64Cert.bound nm = (lookupFnBound lkSfRtArm64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfRtArm64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

theorem lkSfCoreVmArm64_bound_le_indMv :
    lkSfRtArm64Cert.bound "lk_sf_corevm_exec_cb" ≤ 1024 := by
  have hle : ∀ (bs : List (Sym × Nat)) (nm : Sym) (k : Nat),
      Nat.ble ((lookupFnBound bs nm).getD 0) k = true → (lookupFnBound bs nm).getD 0 ≤ k :=
    fun _ _ _ h => Nat.le_of_ble_eq_true h
  rw [lkSfRtArm64Cert_bound_eq]
  exact hle lkSfRtArm64AllBnds "lk_sf_corevm_exec_cb" 1024 (by t_kernel_rfl)

private theorem noLitAddrProgRo_nil :
    Arm64.Native.noLitAddrProgRo ([] : Kraken.AArch64.Program) = true := rfl

private theorem noLitAddrProgRo_append_true {a b : Kraken.AArch64.Program}
    (ha : Arm64.Native.noLitAddrProgRo a = true)
    (hb : Arm64.Native.noLitAddrProgRo b = true) :
    Arm64.Native.noLitAddrProgRo (List.append a b) = true := by
  unfold Arm64.Native.noLitAddrProgRo at ha hb ⊢
  change (a ++ b).all Arm64.Native.noLitAddrDirRo = true
  rw [List.all_append, ha, hb]
  rfl

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
  let pfx := "lkSfRtArm64"
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfRtArm64Isa)
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let noLitC := Lean.mkConst ``LeanQbe.T.Arm64.Native.noLitAddrProgRo
  let appThm := Lean.mkConst ``noLitAddrProgRo_append_true
  let nilThm := Lean.mkConst ``noLitAddrProgRo_nil
  let nilCode := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  Lean.Elab.Command.liftCoreM do
    let env ← Lean.getEnv
    let mut gItems : Array (Lean.Expr × Lean.Expr) := #[]
    for ((lo, hi), gIdx) in lkSfRtArm64PlanGroups.zipIdx do
      let mut curCode := nilCode
      let mut curPrf := nilThm
      for revI in [:(hi - lo)] do
        let idx := hi - 1 - revI
        let cNm := planNs ++ Lean.Name.mkSimple s!"{pfx}_c{idx}"
        let cThmNm ←
          if !env.contains (cNm ++ `p0) then
            let nm := Lean.mkPrivateName env (ns ++ Lean.Name.mkSimple s!"{pfx}_c{idx}_noLit")
            addKernelEqThm nm boolTy (Lean.mkApp noLitC (Lean.mkConst cNm)) trueE .zero
            pure nm
          else
            let mut parts : Array (Lean.Expr × Lean.Expr) := #[]
            let mut pi : Nat := 0
            while env.contains (cNm ++ Lean.Name.mkSimple s!"p{pi}") do
              let pNm := cNm ++ Lean.Name.mkSimple s!"p{pi}"
              let pThm := Lean.mkPrivateName env
                (ns ++ Lean.Name.mkSimple s!"{pfx}_c{idx}_p{pi}_noLit")
              addKernelEqThm pThm boolTy (Lean.mkApp noLitC (Lean.mkConst pNm)) trueE .zero
              parts := parts.push (Lean.mkConst pNm, Lean.mkConst pThm)
              pi := pi + 1
            let nP := parts.size
            let mut (pCurC, pCurP) := parts[nP - 1]!
            for revP in [1:nP] do
              let (pC, pP) := parts[nP - 1 - revP]!
              pCurP := Lean.mkApp4 appThm pC pCurC pP pCurP
              pCurC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy pC pCurC
            let nm := Lean.mkPrivateName env (ns ++ Lean.Name.mkSimple s!"{pfx}_c{idx}_noLit")
            let ty := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy
              (Lean.mkApp noLitC (Lean.mkConst cNm)) trueE
            addCertThm nm ty pCurP
            pure nm
        curPrf := Lean.mkApp4 appThm (Lean.mkConst cNm) curCode (Lean.mkConst cThmNm) curPrf
        curCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy
          (Lean.mkConst cNm) curCode
      let gCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_code")
      let gThmNm := Lean.mkPrivateName env (ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_noLit")
      let gTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp noLitC gCodeE) trueE
      addCertThm gThmNm gTy curPrf
      gItems := gItems.push (gCodeE, Lean.mkConst gThmNm)
    let nG := gItems.size
    let mut (accC, accP) := gItems[nG - 1]!
    for revG in [1:nG] do
      let (gC, gP) := gItems[nG - 1 - revG]!
      accP := Lean.mkApp4 appThm gC accC gP accP
      accC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy gC accC
    let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllCode")
    let allTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp noLitC allCodeE) trueE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}AllCode_noLit") allTy accP

theorem lkSfAccArm64AllCode_noLit :
    Arm64.Native.noLitAddrProgRo lkSfAccArm64AllCode = true := by
  t_kernel_rfl

end

end LeanQbeTest.T.Lk4fSingleFileArm64RtCert
