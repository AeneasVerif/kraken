/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
public import LeanQbeTest.T.Lk4fSingleFileArm64AdS0
public import LeanQbeTest.T.Lk4fSingleFileArm64AdS1
public import LeanQbeTest.T.Lk4fSingleFileArm64AdS2
public import LeanQbeTest.T.Lk4fSingleFileArm64AdS3
public import LeanQbeTest.T.Lk3cFullKernelAssemble
public import LeanQbe.T.Arm64.Native.ByteSemRo
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 3a (`Ind`) + Layer 3b (`Ad`) Assembled Certificates

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkSfIndArm64Cert` (`22528` B) on `lkSfIndLayerMod` and `lkSfAdArm64Cert`
(`32768 = maxNativeStack` B) on `lkSfAdLayerMod`, proves `checkCompileGenResult`, and proves
chunked `noLitAddrProgRo` for both layers.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64AdCert

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64AdCert"

public section

run_cmd do
  let indShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSingleFileArm64AdS{lkSfIndArm64ShardOfIdx i}"
  let adShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSingleFileArm64AdS{lkSfAdArm64ShardOfIdx i}"
  emitDirectAssemble `LeanQbeTest.T.Lk4fSingleFileArm64AdPlan "lkSfIndArm64" indShard
    ``lkSfAdArm64Targ ``lkSfIndArm64Ctx ``lkSfAdArm64Isa ``lkSfIndArm64Ext0
    ``lkSfIndLayerMod ``lkSfIndLayer_fns_wf 0 22528 lkSfIndArm64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk4fSingleFileArm64AdPlan "lkSfAdArm64" adShard
    ``lkSfAdArm64Targ ``lkSfAdArm64Ctx ``lkSfAdArm64Isa ``lkSfAdArm64Ext0
    ``lkSfAdLayerMod ``lkSfAdLayer_fns_wf 0 32768 lkSfAdArm64PlanGroups

@[expose] def lkSfIndArm64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfIndArm64AllBnds.map Prod.fst)

theorem lkSfIndArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkSfIndArm64AllCode, lkSfIndArm64AllBnds))
      (lkSfIndArm64AllBnds.map Prod.fst) [] [] 22528 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 22528
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkSfIndArm64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkSfIndArm64All_bnds_all_true

theorem lkSfAdArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkSfAdArm64AllCode, lkSfAdArm64AllBnds))
      (lkSfAdArm64AllBnds.map Prod.fst) [] [] 32768 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 32768
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfAdArm64All_bnds_all_true

private theorem noLitAddrProgRo_nil :
    Arm64.Native.noLitAddrProgRo ([] : _root_.Program) = true := rfl

private theorem noLitAddrProgRo_append_true {a b : _root_.Program}
    (ha : Arm64.Native.noLitAddrProgRo a = true)
    (hb : Arm64.Native.noLitAddrProgRo b = true) :
    Arm64.Native.noLitAddrProgRo (List.append a b) = true := by
  unfold Arm64.Native.noLitAddrProgRo at ha hb ⊢
  change (a ++ b).all Arm64.Native.noLitAddrDirRo = true
  rw [List.all_append, ha, hb]
  rfl

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfAdArm64Isa)
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let noLitC := Lean.mkConst ``LeanQbe.T.Arm64.Native.noLitAddrProgRo
  let appThm := Lean.mkConst ``noLitAddrProgRo_append_true
  let nilThm := Lean.mkConst ``noLitAddrProgRo_nil
  let nilCode := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let emitLayerNoLit (pfx : String) (groups : List (Nat × Nat)) : Lean.CoreM Unit := do
    let env ← Lean.getEnv
    let mut gItems : Array (Lean.Expr × Lean.Expr) := #[]
    for ((lo, hi), gIdx) in groups.zipIdx do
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
  Lean.Elab.Command.liftCoreM do
    emitLayerNoLit "lkSfIndArm64" lkSfIndArm64PlanGroups
    emitLayerNoLit "lkSfAdArm64" lkSfAdArm64PlanGroups

end

end LeanQbeTest.T.Lk4fSingleFileArm64AdCert
