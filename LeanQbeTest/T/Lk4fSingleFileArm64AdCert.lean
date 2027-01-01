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
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 3a (`Ind`), Layer 3b (`Ad`), `SyncPlain` & `ModeV` Certificates

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkSfIndArm64Cert` (`22528` B), `lkSfAdArm64Cert` (`32768 = maxNativeStack` B),
`lkSfSyncArm64PlainCert` (`7424` B, exact infix of `lkSfIndArm64Cert.code`), and
`lkSfModeVArm64Cert` (`8192` B, exact infix of `lkSfAdArm64Cert.code`), proving
`checkCompileGenResult`, `lkSfModeVArm64_bound_le_ind1b`, and chunked `noLitAddrProgRo`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64AdCert

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab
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
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSingleFileArm64AdPlan "lkSfIndArm64"
    "lkSfSyncArm64Plain" `LeanQbeTest.T.Lk4fSingleFileArm64AdS2
    ``lkSfAdArm64Targ ``lkSfSyncArm64PlainCtx ``lkSfAdArm64Isa ``lkSfSyncArm64PlainExt0
    ``lkSfSyncMod ``lkSfSync_fns_wf 0 7424 lkSfSyncArm64PlainSrcIdxs
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSingleFileArm64AdPlan "lkSfAdArm64"
    "lkSfModeVArm64" `LeanQbeTest.T.Lk4fSingleFileArm64AdS3
    ``lkSfAdArm64Targ ``lkSfModeVArm64Ctx ``lkSfAdArm64Isa ``lkSfModeVArm64Ext0
    ``lkSfModeVMod ``lkSfModeV_fns_wf 0 8192 lkSfModeVArm64SrcIdxs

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

theorem lkSfSyncArm64Plain_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkSfSyncArm64PlainAllCode, lkSfSyncArm64PlainAllBnds))
      (lkSfSyncArm64PlainAllBnds.map Prod.fst) [] [] 7424 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 7424
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfSyncArm64PlainAll_bnds_all_true

theorem lkSfModeVArm64_checkCompileGenResult :
    checkCompileGenResult armTarget.frame.label armLayout.progSmall
      (.ok (lkSfModeVArm64AllCode, lkSfModeVArm64AllBnds))
      (lkSfModeVArm64AllBnds.map Prod.fst) [] [] 8192 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 8192
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfModeVArm64All_bnds_all_true

theorem lkSfModeVArm64_bound_le_ind1b :
    lkSfModeVArm64Cert.bound "lk_sf_mode_v_cb" ≤ 8192 :=
  lkSfModeVArm64Cert.bound_le_max "lk_sf_mode_v_cb"

private theorem sf_list_append_eq {α : Type _} (a b : List α) : List.append a b = a ++ b := rfl

theorem lkSfSyncArm64PlainCert_sub :
    ∃ pre suf, lkSfIndArm64Cert.code = pre ++ lkSfSyncArm64PlainCert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfAdArm64Isa.Directive,
      lkSfIndArm64AllCode = pre ++ lkSfSyncArm64PlainAllCode ++ suf := by
    refine ⟨lkSfIndArm64_c0 ++ lkSfIndArm64_c1 ++ lkSfIndArm64_c2,
      (lkSfIndArm64_c4 ++ lkSfIndArm64_c5 ++ lkSfIndArm64_c6 ++ lkSfIndArm64_c7 ++
       lkSfIndArm64_c8 ++ lkSfIndArm64_c9 ++ lkSfIndArm64_c10 ++ lkSfIndArm64_c11 ++
       lkSfIndArm64_c12 ++ lkSfIndArm64_c13 ++ lkSfIndArm64_c14 ++ lkSfIndArm64_c15 ++
       lkSfIndArm64_c16 ++ lkSfIndArm64_c17 ++ lkSfIndArm64_c18 ++ lkSfIndArm64_c19 ++ []) ++
      (lkSfIndArm64_g1_code ++ lkSfIndArm64_g2_code ++ lkSfIndArm64_g3_code ++
       lkSfIndArm64_g4_code ++ lkSfIndArm64_g5_code), ?_⟩
    dsimp only [lkSfIndArm64AllCode, lkSfIndArm64_g0_code,
      lkSfSyncArm64PlainAllCode, lkSfSyncArm64Plain_g0_code]
    simp only [sf_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfIndArm64Cert_code_eq, lkSfSyncArm64PlainCert_code_eq]
  exact hsub

theorem lkSfModeVArm64Cert_sub :
    ∃ pre suf, lkSfAdArm64Cert.code = pre ++ lkSfModeVArm64Cert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfAdArm64Isa.Directive,
      lkSfAdArm64AllCode = pre ++ lkSfModeVArm64AllCode ++ suf := by
    refine ⟨lkSfAdArm64_g0_code ++ lkSfAdArm64_g1_code ++
      (lkSfAdArm64_c28 ++ lkSfAdArm64_c29 ++ lkSfAdArm64_c30 ++ lkSfAdArm64_c31 ++ lkSfAdArm64_c32),
      (lkSfAdArm64_c40 ++ lkSfAdArm64_c41 ++ []) ++ lkSfAdArm64_g3_code, ?_⟩
    dsimp only [lkSfAdArm64AllCode, lkSfAdArm64_g2_code,
      lkSfModeVArm64AllCode, lkSfModeVArm64_g0_code]
    simp only [sf_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfAdArm64Cert_code_eq, lkSfModeVArm64Cert_code_eq]
  exact hsub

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
