/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdS0
public import LeanQbeTest.T.Lk4fSfV2X64AdS1
public import LeanQbeTest.T.Lk4fSfV2X64AdS2
public import LeanQbeTest.T.Lk4fSfV2X64AdS3
public import LeanQbeTest.T.Lk4fSingleFileX64RtCert
public import LeanQbeTest.T.Lk3cFullKernelAssemble
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 8 MiB `Acc`, `NbHelper`, `Ad` & Pass-1 Certificates (`Lk4fSfV2X64AdCert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: assembles:
- `lkSfV2AccX64Cert` (`13` fns, `indBudget := 4_060_000`, `maxBound ≤ 4_063_232`, sharing the
  EXACT SAME machine code as `lkSfAccX64PlainCert` via `lkSfV2AccX64Cert_code_eq_acc`!)
- `lkSfV2NbHelperX64Cert` (`13` fns, `indBudget := 4096`, `maxBound ≤ 8192`)
- `lkSfV2AdX64Cert` (`108` fns, `indBudget := 8_257_536`, `maxBound ≤ 8_388_608 = maxNativeStack8M`)
- Pass-1 sub-certificates (exact contiguous infixes of `lkSfV2AdX64Cert.code`, ZERO extra code!):
  - `lkSfV2SyncX64PlainCert` (`1` fn `lk_sf_v2_sync_ctx_env`, `≤ 3_936_256` B)
  - `lkSfV2CbCoreX64Cert` (`17` fns `ModeV ++ NbCb`, `indBudget := 4096`, `≤ 4_000_000` B)
  - `lkSfV2AccelCbX64Cert` (`1` fn `lk_sf_v2_accel_cb`, `≤ 4_060_000 ≤ lkSfV2AccX64Ctx.indBudget`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64AdCert

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64AdCert"

public section

run_cmd do
  let adShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSfV2X64AdS{lkSfV2AdX64ShardOfIdx i}"
  emitDirectAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AccX64"
    (fun _ => `LeanQbeTest.T.Lk4fSfV2X64AdS0)
    ``lkSfV2AdX64Targ ``lkSfV2AccX64Ctx ``lkSfV2AdX64Isa ``lkSfV2AccX64Ext0
    ``lkSfAccHookMod ``lkSfAccHook_fns_wf 8 4063232 lkSfV2AccX64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2NbHelperX64"
    (fun _ => `LeanQbeTest.T.Lk4fSfV2X64AdS1)
    ``lkSfV2AdX64Targ ``lkSfV2NbHelperX64Ctx ``lkSfV2AdX64Isa ``lkSfV2NbHelperX64Ext0
    ``lkSfV2NbHelperMod ``lkSfV2NbHelper_fns_wf 8 8192 lkSfV2NbHelperX64PlanGroups
  emitDirectAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64" adShard
    ``lkSfV2AdX64Targ ``lkSfV2AdX64Ctx ``lkSfV2AdX64Isa ``lkSfV2AdX64Ext0
    ``lkSfV2AdLayerCodeMod ``lkSfV2AdLayer_fns_wf 8 8388608 lkSfV2AdX64PlanGroups
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64" "lkSfV2SyncX64Plain"
    `LeanQbeTest.T.Lk4fSfV2X64AdS2
    ``lkSfV2AdX64Targ ``lkSfV2SyncX64PlainCtx ``lkSfV2AdX64Isa ``lkSfV2SyncX64PlainExt0
    ``lkSfV2SyncMod ``lkSfV2Sync_fns_wf 8 3936256 lkSfV2SyncX64PlainSrcIdxs
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64" "lkSfV2CbCoreX64"
    `LeanQbeTest.T.Lk4fSfV2X64AdS3
    ``lkSfV2AdX64Targ ``lkSfV2CbCoreX64Ctx ``lkSfV2AdX64Isa ``lkSfV2CbCoreX64Ext0
    ``lkSfV2CbCoreMod ``lkSfV2CbCore_fns_wf 8 4000000 lkSfV2CbCoreX64SrcIdxs
  emitDirectSubAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64" "lkSfV2AccelCbX64"
    `LeanQbeTest.T.Lk4fSfV2X64AdS2
    ``lkSfV2AdX64Targ ``lkSfV2AccelCbX64Ctx ``lkSfV2AdX64Isa ``lkSfV2AccelCbX64Ext0
    ``lkSfV2AccelCbMod ``lkSfV2AccelCb_fns_wf 8 4060000 lkSfV2AccelCbX64SrcIdxs

theorem lkSfV2AccX64AllCode_eq_acc :
    lkSfV2AccX64AllCode = lkSfAccX64AllCode := by
  t_kernel_rfl

theorem lkSfV2AccX64Cert_code_eq_acc :
    lkSfV2AccX64Cert.code = lkSfAccX64AllCode :=
  lkSfV2AccX64Cert_code_eq.trans lkSfV2AccX64AllCode_eq_acc

theorem lkSfAccX64PlainCert_code_eq_v2Acc :
    lkSfAccX64PlainCert.code = lkSfV2AccX64Cert.code := by
  rw [lkSfAccX64PlainCert_code_eq_acc, lkSfAccX64Cert_code_eq, lkSfV2AccX64Cert_code_eq_acc]

@[expose] def lkSfV2AdX64NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2AdX64AllBnds.map Prod.fst)

theorem lkSfV2AccX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfV2AccX64AllCode, lkSfV2AccX64AllBnds))
      (lkSfV2AccX64AllBnds.map Prod.fst) [] [] 4063232 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 4063232
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfV2AccX64All_bnds_all_true

theorem lkSfV2NbHelperX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfV2NbHelperX64AllCode, lkSfV2NbHelperX64AllBnds))
      (lkSfV2NbHelperX64AllBnds.map Prod.fst) [] [] 8192 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 8192
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfV2NbHelperX64All_bnds_all_true

theorem lkSfV2AdX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfV2AdX64AllCode, lkSfV2AdX64AllBnds))
      (lkSfV2AdX64AllBnds.map Prod.fst) [] [] 8388608 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 8388608
    (by t_kernel_rfl)
    (stringsNodup_of_left_inv (fun s => lkSfV2AdX64NamesBst.lookup s) _ (by t_kernel_rfl))
    (by t_kernel_rfl)
    lkSfV2AdX64All_bnds_all_true

theorem lkSfV2SyncX64Plain_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfV2SyncX64PlainAllCode, lkSfV2SyncX64PlainAllBnds))
      (lkSfV2SyncX64PlainAllBnds.map Prod.fst) [] [] 3936256 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 3936256
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfV2SyncX64PlainAll_bnds_all_true

theorem lkSfV2CbCoreX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfV2CbCoreX64AllCode, lkSfV2CbCoreX64AllBnds))
      (lkSfV2CbCoreX64AllBnds.map Prod.fst) [] [] 4000000 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 4000000
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfV2CbCoreX64All_bnds_all_true

theorem lkSfV2AccelCbX64_checkCompileGenResult :
    checkCompileGenResult x64Target.frame.label x64Layout.progSmall
      (.ok (lkSfV2AccelCbX64AllCode, lkSfV2AccelCbX64AllBnds))
      (lkSfV2AccelCbX64AllBnds.map Prod.fst) [] [] 4060000 = true :=
  checkCompileGenResult_of_parts _ _ _ _ 4060000
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) lkSfV2AccelCbX64All_bnds_all_true

theorem lkSfV2AccX64_bound_le (nm : Sym) : lkSfV2AccX64Cert.bound nm ≤ 4063232 :=
  lkSfV2AccX64Cert.bound_le_max nm

theorem lkSfV2NbHelperX64_bound_le (nm : Sym) : lkSfV2NbHelperX64Cert.bound nm ≤ 8192 :=
  lkSfV2NbHelperX64Cert.bound_le_max nm

theorem lkSfV2AdX64_bound_le (nm : Sym) : lkSfV2AdX64Cert.bound nm ≤ 8388608 :=
  lkSfV2AdX64Cert.bound_le_max nm

theorem lkSfV2SyncX64Plain_bound_le (nm : Sym) : lkSfV2SyncX64PlainCert.bound nm ≤ 3936256 :=
  lkSfV2SyncX64PlainCert.bound_le_max nm

theorem lkSfV2CbCoreX64_bound_le (nm : Sym) : lkSfV2CbCoreX64Cert.bound nm ≤ 4000000 :=
  lkSfV2CbCoreX64Cert.bound_le_max nm

theorem lkSfV2AccelCbX64_bound_le_ind1b :
    lkSfV2AccelCbX64Cert.bound "lk_sf_v2_accel_cb" ≤ 4060000 :=
  lkSfV2AccelCbX64Cert.bound_le_max "lk_sf_v2_accel_cb"

private theorem lkSfV2AdX64Cert_bound_eq (nm : Sym) :
    lkSfV2AdX64Cert.bound nm = (lookupFnBound lkSfV2AdX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV2AdX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

private theorem lkSfV2AdX64_bound_le_8257536_of_ble (nm : Sym)
    (h : Nat.ble ((lookupFnBound lkSfV2AdX64AllBnds nm).getD 0) 8257536 = true) :
    lkSfV2AdX64Cert.bound nm ≤ 8257536 := by
  rw [lkSfV2AdX64Cert_bound_eq]
  exact Nat.le_of_ble_eq_true h

theorem lkSfV2AdCbX64_bounds :
    ∀ g ∈ lkSfV2AdCbSrc_fns, lkSfV2AdX64Cert.bound g.name ≤ 8257536 := by
  have hchk :
      (lkSfV2AdCbSrc_fns.map Fn.name).all
        (fun nm => Nat.ble ((lookupFnBound lkSfV2AdX64AllBnds nm).getD 0) 8257536) = true := by
    t_kernel_rfl
  intro g hg
  exact lkSfV2AdX64_bound_le_8257536_of_ble g.name
    (List.all_eq_true.mp hchk g.name (List.mem_map_of_mem hg))

theorem lkSfV2AdAddInd_bound_le :
    lkSfV2AdX64Cert.bound "lk_sf_v2_ad_add_inductive" ≤ 8257536 :=
  lkSfV2AdX64_bound_le_8257536_of_ble "lk_sf_v2_ad_add_inductive" (by t_kernel_rfl)

private theorem sf_v2_list_append_eq {α : Type _} (a b : List α) : List.append a b = a ++ b := rfl

theorem lkSfV2SyncX64PlainCert_sub :
    ∃ pre suf, lkSfV2AdX64Cert.code = pre ++ lkSfV2SyncX64PlainCert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfV2AdX64Isa.Directive,
      lkSfV2AdX64AllCode = pre ++ lkSfV2SyncX64PlainAllCode ++ suf := by
    refine ⟨lkSfV2AdX64_c0,
      (lkSfV2AdX64_c2 ++ lkSfV2AdX64_c3 ++ lkSfV2AdX64_c4 ++ lkSfV2AdX64_c5 ++
       lkSfV2AdX64_c6 ++ lkSfV2AdX64_c7 ++ lkSfV2AdX64_c8 ++ lkSfV2AdX64_c9 ++
       lkSfV2AdX64_c10 ++ lkSfV2AdX64_c11 ++ lkSfV2AdX64_c12 ++ lkSfV2AdX64_c13 ++
       lkSfV2AdX64_c14 ++ lkSfV2AdX64_c15 ++ lkSfV2AdX64_c16 ++ lkSfV2AdX64_c17 ++ []) ++
      (lkSfV2AdX64_g1_code ++ lkSfV2AdX64_g2_code ++ lkSfV2AdX64_g3_code ++
       lkSfV2AdX64_g4_code ++ lkSfV2AdX64_g5_code), ?_⟩
    dsimp only [lkSfV2AdX64AllCode, lkSfV2AdX64_g0_code,
      lkSfV2SyncX64PlainAllCode, lkSfV2SyncX64Plain_g0_code]
    simp only [sf_v2_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfV2AdX64Cert_code_eq, lkSfV2SyncX64PlainCert_code_eq]
  exact hsub

theorem lkSfV2CbCoreX64Cert_sub :
    ∃ pre suf, lkSfV2AdX64Cert.code = pre ++ lkSfV2CbCoreX64Cert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfV2AdX64Isa.Directive,
      lkSfV2AdX64AllCode = pre ++ lkSfV2CbCoreX64AllCode ++ suf := by
    refine ⟨lkSfV2AdX64_g0_code ++ lkSfV2AdX64_g1_code ++ lkSfV2AdX64_g2_code ++
      (lkSfV2AdX64_c54 ++ lkSfV2AdX64_c55 ++ lkSfV2AdX64_c56 ++ lkSfV2AdX64_c57 ++
       lkSfV2AdX64_c58 ++ lkSfV2AdX64_c59 ++ lkSfV2AdX64_c60 ++ lkSfV2AdX64_c61 ++
       lkSfV2AdX64_c62 ++ lkSfV2AdX64_c63 ++ lkSfV2AdX64_c64 ++ lkSfV2AdX64_c65 ++
       lkSfV2AdX64_c66 ++ lkSfV2AdX64_c67 ++ lkSfV2AdX64_c68),
      (lkSfV2AdX64_c86 ++ lkSfV2AdX64_c87 ++ lkSfV2AdX64_c88 ++ lkSfV2AdX64_c89 ++ []) ++
      lkSfV2AdX64_g5_code, ?_⟩
    dsimp only [lkSfV2AdX64AllCode, lkSfV2AdX64_g3_code, lkSfV2AdX64_g4_code,
      lkSfV2CbCoreX64AllCode, lkSfV2CbCoreX64_g0_code]
    simp only [sf_v2_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfV2AdX64Cert_code_eq, lkSfV2CbCoreX64Cert_code_eq]
  exact hsub

theorem lkSfV2AccelCbX64Cert_sub :
    ∃ pre suf, lkSfV2AdX64Cert.code = pre ++ lkSfV2AccelCbX64Cert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfV2AdX64Isa.Directive,
      lkSfV2AdX64AllCode = pre ++ lkSfV2AccelCbX64AllCode ++ suf := by
    refine ⟨lkSfV2AdX64_g0_code ++ lkSfV2AdX64_g1_code ++ lkSfV2AdX64_g2_code ++
      lkSfV2AdX64_g3_code ++ lkSfV2AdX64_g4_code ++
      (lkSfV2AdX64_c90 ++ lkSfV2AdX64_c91 ++ lkSfV2AdX64_c92 ++ lkSfV2AdX64_c93 ++
       lkSfV2AdX64_c94),
      lkSfV2AdX64_c96 ++ lkSfV2AdX64_c97 ++ lkSfV2AdX64_c98 ++ lkSfV2AdX64_c99 ++
      lkSfV2AdX64_c100 ++ lkSfV2AdX64_c101 ++ lkSfV2AdX64_c102 ++ lkSfV2AdX64_c103 ++
      lkSfV2AdX64_c104 ++ lkSfV2AdX64_c105 ++ lkSfV2AdX64_c106 ++ lkSfV2AdX64_c107 ++ [], ?_⟩
    dsimp only [lkSfV2AdX64AllCode, lkSfV2AdX64_g5_code,
      lkSfV2AccelCbX64AllCode, lkSfV2AccelCbX64_g0_code]
    simp only [sf_v2_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfV2AdX64Cert_code_eq, lkSfV2AccelCbX64Cert_code_eq]
  exact hsub

theorem lkSfV2AdX64_noBareRel_append (a b : Kraken.X64.Program)
    (ha : noBareRelLabelProg a = true) (hb : noBareRelLabelProg b = true) :
    noBareRelLabelProg (a ++ b) = true := by
  rw [noBareRelLabelProg_append, ha, hb]; rfl

theorem lkSfV2AdX64_abiClean_append (a b : Kraken.X64.Program)
    (ha : abiClean a = true) (hb : abiClean b = true) :
    abiClean (a ++ b) = true := by
  rw [abiClean_append, ha, hb]; rfl

theorem lkSfV2NbHelperX64AllCode_noBareRel :
    noBareRelLabelProg lkSfV2NbHelperX64AllCode = true := by
  t_kernel_rfl

theorem lkSfV2NbHelperX64AllCode_abiClean :
    abiClean lkSfV2NbHelperX64AllCode = true := by
  t_kernel_rfl

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk4fSfV2X64AdPlan
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfV2AdX64Isa)
  let emitProp (predC appThmC : Lean.Expr) (suf : String) (nG : Nat) : Lean.CoreM Unit := do
    let mut gCodeEs : Array Lean.Expr := #[]
    let mut gPfNs : Array Lean.Name := #[]
    for gIdx in [:nG] do
      let gc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2AdX64_g{gIdx}_code")
      let hNm := ns ++ Lean.Name.mkSimple s!"lkSfV2AdX64_g{gIdx}_{suf}"
      addKernelEqThm hNm boolTy (Lean.mkApp predC gc) trueE .zero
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
    let allCodeE := Lean.mkConst (planNs ++ `lkSfV2AdX64AllCode)
    let allTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp predC allCodeE) trueE
    addCertThm (ns ++ Lean.Name.mkSimple s!"lkSfV2AdX64AllCode_{suf}") allTy accPf
  Lean.Elab.Command.liftCoreM do
    let nG := lkSfV2AdX64PlanGroups.length
    emitProp (Lean.mkConst ``noBareRelLabelProg) (Lean.mkConst ``lkSfV2AdX64_noBareRel_append)
      "noBareRel" nG
    emitProp (Lean.mkConst ``abiClean) (Lean.mkConst ``lkSfV2AdX64_abiClean_append)
      "abiClean" nG

end

#assert_std3 lkSfV2AccX64Cert
#assert_std3 lkSfV2NbHelperX64Cert
#assert_std3 lkSfV2AdX64Cert
#assert_std3 lkSfV2SyncX64PlainCert
#assert_std3 lkSfV2CbCoreX64Cert
#assert_std3 lkSfV2AccelCbX64Cert
#assert_std3 lkSfV2AccX64AllCode_eq_acc
#assert_std3 lkSfV2AccX64Cert_code_eq_acc
#assert_std3 lkSfAccX64PlainCert_code_eq_v2Acc
#assert_std3 lkSfV2AdX64NamesBst
#assert_std3 lkSfV2AccX64_checkCompileGenResult
#assert_std3 lkSfV2NbHelperX64_checkCompileGenResult
#assert_std3 lkSfV2AdX64_checkCompileGenResult
#assert_std3 lkSfV2SyncX64Plain_checkCompileGenResult
#assert_std3 lkSfV2CbCoreX64_checkCompileGenResult
#assert_std3 lkSfV2AccelCbX64_checkCompileGenResult
#assert_std3 lkSfV2AccX64_bound_le
#assert_std3 lkSfV2NbHelperX64_bound_le
#assert_std3 lkSfV2AdX64_bound_le
#assert_std3 lkSfV2SyncX64Plain_bound_le
#assert_std3 lkSfV2CbCoreX64_bound_le
#assert_std3 lkSfV2AccelCbX64_bound_le_ind1b
#assert_std3 lkSfV2AdCbX64_bounds
#assert_std3 lkSfV2AdAddInd_bound_le
#assert_std3 lkSfV2SyncX64PlainCert_sub
#assert_std3 lkSfV2CbCoreX64Cert_sub
#assert_std3 lkSfV2AccelCbX64Cert_sub
#assert_std3 lkSfV2AdX64_noBareRel_append
#assert_std3 lkSfV2AdX64_abiClean_append
#assert_std3 lkSfV2NbHelperX64AllCode_noBareRel
#assert_std3 lkSfV2NbHelperX64AllCode_abiClean
#assert_std3 lkSfV2AdX64AllCode_noBareRel
#assert_std3 lkSfV2AdX64AllCode_abiClean

end LeanQbeTest.T.Lk4fSfV2X64AdCert
