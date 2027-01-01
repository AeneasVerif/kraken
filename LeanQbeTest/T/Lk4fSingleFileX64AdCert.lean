/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
public import LeanQbeTest.T.Lk4fSingleFileX64AdS0
public import LeanQbeTest.T.Lk4fSingleFileX64AdS1
public import LeanQbeTest.T.Lk4fSingleFileX64AdS2
public import LeanQbeTest.T.Lk4fSingleFileX64AdS3
public import LeanQbeTest.T.Lk3cFullKernelAssemble
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Layer 3a (`Ind`), Layer 3b (`Ad`), `SyncPlain` & `ModeV` Certificates

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: assembles
`lkSfIndX64Cert` (`22528` B), `lkSfAdX64Cert` (`32768 = maxNativeStack` B),
`lkSfSyncX64PlainCert` (`7424` B, exact infix of `lkSfIndX64Cert.code`), and
`lkSfModeVX64Cert` (`8192` B, exact infix of `lkSfAdX64Cert.code`), proving
`checkCompileGenResult`, `lkSfModeVX64_bound_le_ind1b`, and chunked `noBareRelLabelProg`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64AdCert

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileX64AdCert"

public section

run_cmd do
  let indShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSingleFileX64AdS{lkSfIndX64ShardOfIdx i}"
  let adShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSingleFileX64AdS{lkSfAdX64ShardOfIdx i}"
  emitDirectAssemble `LeanQbeTest.T.Lk4fSingleFileX64AdPlan "lkSfIndX64" indShard
    ``lkSfAdX64Targ ``lkSfIndX64Ctx ``lkSfAdX64Isa ``lkSfIndX64Ext0
    ``lkSfIndLayerMod ``lkSfIndLayer_fns_wf 8 22528 lkSfIndX64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk4fSingleFileX64AdPlan "lkSfAdX64" adShard
    ``lkSfAdX64Targ ``lkSfAdX64Ctx ``lkSfAdX64Isa ``lkSfAdX64Ext0
    ``lkSfAdLayerMod ``lkSfAdLayer_fns_wf 8 32768 lkSfAdX64PlanGroups
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSingleFileX64AdPlan "lkSfIndX64" "lkSfSyncX64Plain"
    `LeanQbeTest.T.Lk4fSingleFileX64AdS2
    ``lkSfAdX64Targ ``lkSfSyncX64PlainCtx ``lkSfAdX64Isa ``lkSfSyncX64PlainExt0
    ``lkSfSyncMod ``lkSfSync_fns_wf 8 7424 lkSfSyncX64PlainSrcIdxs
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSingleFileX64AdPlan "lkSfAdX64" "lkSfModeVX64"
    `LeanQbeTest.T.Lk4fSingleFileX64AdS3
    ``lkSfAdX64Targ ``lkSfModeVX64Ctx ``lkSfAdX64Isa ``lkSfModeVX64Ext0
    ``lkSfModeVMod ``lkSfModeV_fns_wf 8 8192 lkSfModeVX64SrcIdxs

@[expose] def lkSfIndX64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfIndX64AllBnds.map Prod.fst)

theorem lkSfIndX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfIndX64AllCode, lkSfIndX64AllBnds))
      (lkSfIndX64AllBnds.map Prod.fst) [] [] 22528 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 22528
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkSfIndX64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkSfIndX64All_bnds_all_true

theorem lkSfAdX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfAdX64AllCode, lkSfAdX64AllBnds))
      (lkSfAdX64AllBnds.map Prod.fst) [] [] 32768 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 32768
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfAdX64All_bnds_all_true

theorem lkSfSyncX64Plain_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfSyncX64PlainAllCode, lkSfSyncX64PlainAllBnds))
      (lkSfSyncX64PlainAllBnds.map Prod.fst) [] [] 7424 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 7424
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfSyncX64PlainAll_bnds_all_true

theorem lkSfModeVX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfModeVX64AllCode, lkSfModeVX64AllBnds))
      (lkSfModeVX64AllBnds.map Prod.fst) [] [] 8192 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 8192
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfModeVX64All_bnds_all_true

theorem lkSfModeVX64_bound_le_ind1b :
    lkSfModeVX64Cert.bound "lk_sf_mode_v_cb" ≤ 8192 :=
  lkSfModeVX64Cert.bound_le_max "lk_sf_mode_v_cb"

private theorem sf_list_append_eq {α : Type _} (a b : List α) : List.append a b = a ++ b := rfl

theorem lkSfSyncX64PlainCert_sub :
    ∃ pre suf, lkSfIndX64Cert.code = pre ++ lkSfSyncX64PlainCert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfAdX64Isa.Directive,
      lkSfIndX64AllCode = pre ++ lkSfSyncX64PlainAllCode ++ suf := by
    refine ⟨lkSfIndX64_c0 ++ lkSfIndX64_c1 ++ lkSfIndX64_c2,
      (lkSfIndX64_c4 ++ lkSfIndX64_c5 ++ lkSfIndX64_c6 ++ lkSfIndX64_c7 ++
       lkSfIndX64_c8 ++ lkSfIndX64_c9 ++ lkSfIndX64_c10 ++ lkSfIndX64_c11 ++
       lkSfIndX64_c12 ++ lkSfIndX64_c13 ++ lkSfIndX64_c14 ++ lkSfIndX64_c15 ++
       lkSfIndX64_c16 ++ lkSfIndX64_c17 ++ lkSfIndX64_c18 ++ lkSfIndX64_c19 ++ []) ++
      (lkSfIndX64_g1_code ++ lkSfIndX64_g2_code ++ lkSfIndX64_g3_code ++
       lkSfIndX64_g4_code ++ lkSfIndX64_g5_code), ?_⟩
    dsimp only [lkSfIndX64AllCode, lkSfIndX64_g0_code,
      lkSfSyncX64PlainAllCode, lkSfSyncX64Plain_g0_code]
    simp only [sf_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfIndX64Cert_code_eq, lkSfSyncX64PlainCert_code_eq]
  exact hsub

theorem lkSfModeVX64Cert_sub :
    ∃ pre suf, lkSfAdX64Cert.code = pre ++ lkSfModeVX64Cert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfAdX64Isa.Directive,
      lkSfAdX64AllCode = pre ++ lkSfModeVX64AllCode ++ suf := by
    refine ⟨lkSfAdX64_g0_code ++ lkSfAdX64_g1_code ++
      (lkSfAdX64_c28 ++ lkSfAdX64_c29 ++ lkSfAdX64_c30 ++ lkSfAdX64_c31 ++ lkSfAdX64_c32),
      (lkSfAdX64_c40 ++ lkSfAdX64_c41 ++ []) ++ lkSfAdX64_g3_code, ?_⟩
    dsimp only [lkSfAdX64AllCode, lkSfAdX64_g2_code,
      lkSfModeVX64AllCode, lkSfModeVX64_g0_code]
    simp only [sf_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfAdX64Cert_code_eq, lkSfModeVX64Cert_code_eq]
  exact hsub

theorem lkSfAdX64_noBareRel_append (a b : Kraken.X64.Program)
    (ha : Amd64.Native.noBareRelLabelProg a = true)
    (hb : Amd64.Native.noBareRelLabelProg b = true) :
    Amd64.Native.noBareRelLabelProg (a ++ b) = true := by
  rw [Amd64.Native.noBareRelLabelProg_append, ha, hb]; rfl

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk4fSingleFileX64AdPlan
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfAdX64Isa)
  let noBareC := Lean.mkConst ``Amd64.Native.noBareRelLabelProg
  let appThmC := Lean.mkConst ``lkSfAdX64_noBareRel_append
  let emitLayer (pfx : String) (nG : Nat) : Lean.CoreM Unit := do
    let mut gCodeEs : Array Lean.Expr := #[]
    let mut gPfNs : Array Lean.Name := #[]
    for gIdx in [:nG] do
      let gc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_code")
      let hNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_noBareRel"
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
    let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllCode")
    let allTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy
      (Lean.mkApp noBareC allCodeE) trueE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}AllCode_noBareRel") allTy accPf
  Lean.Elab.Command.liftCoreM do
    emitLayer "lkSfIndX64" lkSfIndX64PlanGroups.length
    emitLayer "lkSfAdX64" lkSfAdX64PlanGroups.length

end

end LeanQbeTest.T.Lk4fSingleFileX64AdCert
