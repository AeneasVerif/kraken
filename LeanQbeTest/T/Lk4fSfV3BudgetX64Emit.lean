/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
public import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
import LeanQbe.T.MainCertGen
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainLinkScc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import Kraken.Separation
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
meta import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V3-Budget Multi-Binary `8 MiB` Native Emitter (`Lk4fSfV3BudgetX64Emit`)

Links ALL **`1,494` functions** of the Stage-3 budgeted single-file Lean 4.38.0 kernel
(`KernelV3Budget`: `LKSF v2` `IndFlags` + `MAX_EXPR_DEPTH = 512` + `SimpleInductV3`
`budget_packed`, `895` kernel fns) + ALL **`6` statically linked verified 3-`ByteArray` solvers**
(`599` deduplicated solver fns from `MR 143`: Kissat/Bitblast, CEC, CEC-FD, Arisca, LRAT, Order)
into a SINGLE closed NX `8 MiB` x86-64 `RoCodeImage` verified on `Amd64.Native.byteSemRoRel8M`!

- **ZERO** recompilation of L1 (`592`), L1b (`13`), L2 TC (`136`), L2nb (`13`), untouched V2 `Ad`
  (`103`), Kissat/Bitblast (`483`), and 5-solver tail (`116`) — `1,456 / 1,494` (`97.5%`) reused!
- **6-entry `.data.rel.ro` `lk_sf_native_bin_table`** (`12` relocs = `6` `.roPtr` + `6` `.fnPtr`)
  + baked-in `2,018 B` `mv_kissat` `.rodata`.
- **`<= std3`**, `100%` `#assert_std3`, `0` Arm64 imports, `0` open structures, `0` `sorry`,
  `0` `unsafe`, `0` `maxHeartbeats`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3BudgetX64Emit

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
open LeanQbeTest.T.Lk3cFullKernelMeta LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtFlat LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcAbi LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit LeanQbeTest.T.Lk4fSfV3BudgetX64Cert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3BudgetX64Emit"

private local instance : PostPairOkGen lkSfRtX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkGen lkSfV2AdX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkTables (targetNoPostPair x64Target) :=
  lkSfV2TcX64PostPairOkTables

public section

/-! ## 1. Exports, `.rodata` / `.data.rel.ro`, `1,494`-Fn Stream & Built Predicate -/

/-- The `5` new Stage-3 `.fnAddr` indirect-call callbacks (`4` `lk_sf_v3_ad_*` +
`lk_sf_v3_add_inductive_budget`). -/
@[expose] def lkSfV3NewFnAddrSyms : List Sym :=
  [ "lk_sf_v3_ad_check", "lk_sf_v3_ad_ensure_sort", "lk_sf_v3_ad_is_prop"
  , "lk_sf_v3_ad_is_def_eq", "lk_sf_v3_add_inductive_budget" ]

/-- All `12` `.fnAddr` indirect-call callbacks (`7` V2 + `5` V3-budget). -/
@[expose] def lkSfV3BudgetAllFnAddrSyms : List Sym :=
  lkSfV2AllFnAddrSyms ++ lkSfV3NewFnAddrSyms

/-- Complete `71`-symbol export table (`38` V2 multi-bin + `22` V3 + `11` V3-budget). -/
@[expose] def lkSfV3BudgetMultiBinRoExports : List Sym :=
  lkSfV2MultiBinRoExports ++ lkSfV3PublicSyms ++ lkSfV3BudgetPublicSyms

theorem lkSfV3BudgetMultiBinRoExports_nodup : lkSfV3BudgetMultiBinRoExports.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfV3BudgetMultiBinRoExports = true)

theorem lkSfV3BudgetAllFnAddrSyms_sub_roExports :
    ∀ s ∈ lkSfV3BudgetAllFnAddrSyms, s ∈ lkSfV3BudgetMultiBinRoExports := by
  have hchk : lkSfV3BudgetAllFnAddrSyms.all
      (fun s => lkSfV3BudgetMultiBinRoExports.contains s) = true := by t_kernel_rfl
  intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk s hs)

theorem lkSfV3BudgetExtraCodeSyms_sub_roExports :
    ∀ s ∈ lkSfV2MultiBinExtraCodeSyms, s ∈ lkSfV3BudgetMultiBinRoExports := by
  have hchk : lkSfV2MultiBinExtraCodeSyms.all
      (fun s => lkSfV3BudgetMultiBinRoExports.contains s) = true := by t_kernel_rfl
  intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk s hs)

/-- Non-null code-address witnesses for ALL `12` `.fnAddr` callbacks (`7` V2 + `5` V3-budget),
all `3` V2 accelerator hooks, and all `6` statically linked verified 3-`ByteArray` solvers. -/
@[expose] def LkSfV3BudgetMultiBinCodeAddrsNonNull (ro : RoState) : Prop :=
  LkSfV2MultiBinCodeAddrsNonNull ro ∧
  ∀ s ∈ lkSfV3NewFnAddrSyms, ∃ p, ro.codeAddr s = some p ∧ p ≠ 0#64

/-- Complete `.rodata` + `.data.rel.ro` definitions (`6`-entry `lk_sf_native_bin_table` +
`lk_sf_native_bin_count = 6` + baked-in `2,018 B` `mv_kissat`). -/
@[expose] def lkSfV3BudgetMultiBinRoDefs : List RodataDef :=
  lkSfV2MultiBinRoDefs

/-- Full V3-budget module carrying `lkSfV3BudgetMultiBinRoDefs`. -/
@[expose] def lkSfV3BudgetMultiBinMod : LeanQbe.T.Module :=
  lkSfV3BudgetFullModWithRodata "lk_sf_native_bin_table" multi6TableEntries

/-- Complete `1,494`-fn function list in exact emission order (`895` V3-budget kernel fns +
`599` deduplicated 6-solver fns). -/
def lkSfV3BudgetMultiBinAllFns : List Fn :=
  lkSfRtLiveMod.fns ++ lkSfV3DecMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
  lkSfV2NbHelperMod.fns ++ lkSfV3AdPre12Mod.fns ++ lkSfV3IndTcWrapMod.fns ++
  lkSfV3AdMid23Mod.fns ++ lkSfV3IndEntryMod.fns ++ lkSfV3GuardCbMod.fns ++
  lkSfV3AdPost68Mod.fns ++ lkSfV3EntryAllMod.fns ++ lkSfV2MultiSolverFns

/-- Complete `1,494`-fn x86-64 directive stream (`1,456` reused fns + `38` V3 delta fns). -/
noncomputable def lkSfV3BudgetMultiBinAllX64Code : List x64Target.Directive :=
  lkSfRtX64AllCode ++ lkSfV3DecX64Cert.code ++ lkSfAccX64AllCode ++ lkSfV2TcX64AllCode ++
  lkSfV2NbHelperX64AllCode ++ lkSfV3AdPre12X64AllCode ++ lkSfV3IndTcWrapX64Cert.code ++
  lkSfV3AdMid23X64AllCode ++ lkSfV3IndEntryX64Cert.code ++ lkSfV3GuardCbX64Cert.code ++
  lkSfV3AdPost68X64AllCode ++ lkSfV3EntryX64AllCode ++
  lkSfV2BvSolveFlatCode ++ lkSfV2MultiSolverTailCode

theorem lkSfV3BudgetMultiBinAllX64Code_eq_certs :
    lkSfV3BudgetMultiBinAllX64Code =
      @List.append x64Target.Directive
        (@List.append x64Target.Directive
          (@List.append x64Target.Directive
            (@List.append x64Target.Directive
              (@List.append x64Target.Directive
                (@List.append x64Target.Directive
                  (@List.append x64Target.Directive
                    (@List.append x64Target.Directive
                      (@List.append x64Target.Directive
                        (@List.append x64Target.Directive
                          (@List.append x64Target.Directive
                            (@List.append x64Target.Directive
                              (@List.append x64Target.Directive
                                lkSfRtX64Cert.code lkSfV3DecX64Cert.code)
                              lkSfV2AccX64Cert.code)
                            lkSfV2TcX64SccCert.code)
                          lkSfV2NbHelperX64Cert.code)
                        lkSfV3AdPre12X64Cert.code)
                      lkSfV3IndTcWrapX64Cert.code)
                    lkSfV3AdMid23X64Cert.code)
                  lkSfV3IndEntryX64Cert.code)
                lkSfV3GuardCbX64Cert.code)
              lkSfV3AdPost68X64Cert.code)
            lkSfV3EntryX64Cert.code)
          NativeBvSolve.bvSolveNativeCert.code)
        lkSfV2MultiSolverTailCode := by
  dsimp only [lkSfV3BudgetMultiBinAllX64Code, lkSfV2BvSolveFlatCode]
  rw [lkSfRtX64Cert_code_eq, lkSfV2AccX64Cert_code_eq_acc, lkSfV2TcX64SccCert_code_eq,
    lkSfV2NbHelperX64Cert_code_eq, lkSfV3AdPre12X64Cert_code_eq,
    lkSfV3AdMid23X64Cert_code_eq, lkSfV3AdPost68X64Cert_code_eq,
    lkSfV3EntryX64Cert_code_eq, NativeBvSolve.bvSolveCode_eq_flatten]
  rfl

/-- All-6-conjuncts build predicate for the closed `1,494`-fn V3-budget NX `RoCodeImage`. -/
@[expose] def lkSfV3BudgetMultiBinX64Built (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} lkSfV3BudgetMultiBinRoExports lkSfV3BudgetMultiBinAllX64Code
      lkSfV3BudgetMultiBinRoDefs = .ok img ∧
  img.toCodeImage.checkValid lkSfV3BudgetMultiBinRoExports = .ok img.toCodeImage ∧
  img.nxValid lkSfV3BudgetMultiBinRoExports = true ∧
  checkRoImgConformsAt img lkSfV3BudgetMultiBinRoDefs = true ∧
  checkCodeOffsetsPosGen img lkSfV3BudgetAllFnAddrSyms = true ∧
  checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms = true

/-! ## 2. Pairwise-Distinct `1,494` Names, `abiClean`, & `noBareRelLabelProg` -/

private theorem v3Rt_fns_eq_flat : lkSfRtLiveMod.fns = lkSfRtX64AllFlat.map TFlatFn.toFn :=
  lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq
private theorem v3Acc_fns_eq_flat : lkSfAccHookMod.fns = lkSfV2AccX64AllFlat.map TFlatFn.toFn :=
  lkSfV2AccX64MatMod_fns_eq.symm.trans lkSfV2AccX64MatMod_fns_flat_eq
private theorem v3Nb_fns_eq_flat :
    lkSfV2NbHelperMod.fns = lkSfV2NbHelperX64AllFlat.map TFlatFn.toFn :=
  lkSfV2NbHelperX64MatMod_fns_eq.symm.trans lkSfV2NbHelperX64MatMod_fns_flat_eq
private theorem v3Pre12_fns_eq_flat :
    lkSfV3AdPre12Mod.fns = lkSfV3AdPre12X64AllFlat.map TFlatFn.toFn :=
  lkSfV3AdPre12X64MatMod_fns_eq.symm.trans lkSfV3AdPre12X64MatMod_fns_flat_eq
private theorem v3Mid23_fns_eq_flat :
    lkSfV3AdMid23Mod.fns = lkSfV3AdMid23X64AllFlat.map TFlatFn.toFn :=
  lkSfV3AdMid23X64MatMod_fns_eq.symm.trans lkSfV3AdMid23X64MatMod_fns_flat_eq
private theorem v3Post68_fns_eq_flat :
    lkSfV3AdPost68Mod.fns = lkSfV3AdPost68X64AllFlat.map TFlatFn.toFn :=
  lkSfV3AdPost68X64MatMod_fns_eq.symm.trans lkSfV3AdPost68X64MatMod_fns_flat_eq
private theorem v3Entry_fns_eq_flat :
    lkSfV3EntryAllMod.fns = lkSfV3EntryX64AllFlat.map TFlatFn.toFn :=
  lkSfV3EntryX64MatMod_fns_eq.symm.trans lkSfV3EntryX64MatMod_fns_flat_eq

private def v3DecSigsLit : List SigEntry := by_elab
  return Lean.toExpr (lkSfV3DecMod.fns.map Fn.sig)
private def v3IndTcWrapSigsLit : List SigEntry := by_elab
  return Lean.toExpr (lkSfV3IndTcWrapMod.fns.map Fn.sig)
private def v3IndEntrySigsLit : List SigEntry := by_elab
  return Lean.toExpr (lkSfV3IndEntryMod.fns.map Fn.sig)
private def v3GuardCbSigsLit : List SigEntry := by_elab
  return Lean.toExpr (lkSfV3GuardCbMod.fns.map Fn.sig)

private theorem v3Dec_sigs_eq : lkSfV3DecMod.fns.map Fn.sig = v3DecSigsLit := by t_kernel_rfl
private theorem v3IndTcWrap_sigs_eq :
    lkSfV3IndTcWrapMod.fns.map Fn.sig = v3IndTcWrapSigsLit := by t_kernel_rfl
private theorem v3IndEntry_sigs_eq :
    lkSfV3IndEntryMod.fns.map Fn.sig = v3IndEntrySigsLit := by t_kernel_rfl
private theorem v3GuardCb_sigs_eq :
    lkSfV3GuardCbMod.fns.map Fn.sig = v3GuardCbSigsLit := by t_kernel_rfl

private def v3Pre12BndsLit : List (Sym × Nat) := lkSfV2AdX64AllBnds.take 12
private def v3Mid23BndsLit : List (Sym × Nat) := (lkSfV2AdX64AllBnds.drop 17).take 23
private def v3Post68BndsLit : List (Sym × Nat) := lkSfV2AdX64AllBnds.drop 40

private theorem v3Pre12Bnds_eq : lkSfV3AdPre12X64AllBnds = v3Pre12BndsLit := by t_kernel_rfl
private theorem v3Mid23Bnds_eq : lkSfV3AdMid23X64AllBnds = v3Mid23BndsLit := by t_kernel_rfl
private theorem v3Post68Bnds_eq : lkSfV3AdPost68X64AllBnds = v3Post68BndsLit := by t_kernel_rfl

private def v3IndTcWrapBndLit (nm : Sym) : Nat :=
  if nm == "lk_v2_ind_tc_whnf" then lkSfV2AdX64_b12
  else if nm == "lk_v2_ind_tc_infer" then lkSfV2AdX64_b13
  else if nm == "lk_v2_ind_tc_check" then lkSfV2AdX64_b14
  else if nm == "lk_v2_ind_tc_ensure_sort" then lkSfV2AdX64_b15
  else if nm == "lk_v2_ind_tc_is_def_eq" then lkSfV2AdX64_b16
  else 8257536

private theorem v3IndTcWrap_bound_le_lit (nm : Sym) :
    lkSfV3IndTcWrapX64Cert.bound nm ≤ v3IndTcWrapBndLit nm := by
  unfold v3IndTcWrapBndLit
  by_cases h1 : (nm == "lk_v2_ind_tc_whnf") = true
  · simp only [h1, ↓reduceIte]; rw [beq_iff_eq.mp h1]; exact lkSfV3IndTcWrap_le_v2_bounds.1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (nm == "lk_v2_ind_tc_infer") = true
    · simp only [h2, ↓reduceIte]; rw [beq_iff_eq.mp h2]; exact lkSfV3IndTcWrap_le_v2_bounds.2.1
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (nm == "lk_v2_ind_tc_check") = true
      · simp only [h3, ↓reduceIte]; rw [beq_iff_eq.mp h3]; exact lkSfV3IndTcWrap_le_v2_bounds.2.2.1
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (nm == "lk_v2_ind_tc_ensure_sort") = true
        · simp only [h4, ↓reduceIte]; rw [beq_iff_eq.mp h4]
          exact lkSfV3IndTcWrap_le_v2_bounds.2.2.2.1
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (nm == "lk_v2_ind_tc_is_def_eq") = true
          · simp only [h5, ↓reduceIte]; rw [beq_iff_eq.mp h5]
            exact lkSfV3IndTcWrap_le_v2_bounds.2.2.2.2
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            exact lkSfV3IndTcWrapX64Cert.bound_le_max nm

private def v3GuardNamesLit : List String := by_elab
  return Lean.toExpr (lkSfV3GuardSrc_fns.map Fn.name)

private def v3GuardCbBndLit (nm : Sym) : Nat :=
  if v3GuardNamesLit.contains nm then 2048 else 8257536

private theorem v3GuardCb_bound_le_lit (g : Fn) (_hg : g ∈ lkSfV3GuardCbMod.fns) :
    lkSfV3GuardCbX64Cert.bound g.name ≤ v3GuardCbBndLit g.name := by
  unfold v3GuardCbBndLit
  by_cases h : v3GuardNamesLit.contains g.name = true
  · simp only [h, ↓reduceIte]
    have hmem : g.name ∈ lkSfV3GuardSrc_fns.map Fn.name := by
      have heq : lkSfV3GuardSrc_fns.map Fn.name = v3GuardNamesLit := by t_kernel_rfl
      rw [heq]; exact List.contains_iff_mem.mp h
    obtain ⟨g', hg', hnm⟩ := List.mem_map.mp hmem
    rw [← hnm]; exact lkSfV3Guard_bound_le g' hg'
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact lkSfV3GuardCbX64Cert.bound_le_max g.name

private noncomputable def v3Multi1494NamesFlat : List String :=
  lkSfRtX64AllFlat.map TFlatFn.name ++ v3DecSigsLit.map Prod.fst ++
  lkSfV2AccX64AllFlat.map TFlatFn.name ++ lkSfTcEngine_fns.map Fn.name ++
  lkSfV2NbHelperX64AllFlat.map TFlatFn.name ++ lkSfV3AdPre12X64AllFlat.map TFlatFn.name ++
  v3IndTcWrapSigsLit.map Prod.fst ++ lkSfV3AdMid23X64AllFlat.map TFlatFn.name ++
  v3IndEntrySigsLit.map Prod.fst ++ v3GuardCbSigsLit.map Prod.fst ++
  lkSfV3AdPost68X64AllFlat.map TFlatFn.name ++ lkSfV3EntryX64AllFlat.map TFlatFn.name ++
  NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst ++ lkSfV2MultiSolverTailNames

private def v3Multi1494NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfRtLiveMod.fns.map Fn.name ++ lkSfV3DecMod.fns.map Fn.name ++
     lkSfAccHookMod.fns.map Fn.name ++ lkSfTcEngine_fns.map Fn.name ++
     lkSfV2NbHelperMod.fns.map Fn.name ++ lkSfV3AdPre12Mod.fns.map Fn.name ++
     lkSfV3IndTcWrapMod.fns.map Fn.name ++ lkSfV3AdMid23Mod.fns.map Fn.name ++
     lkSfV3IndEntryMod.fns.map Fn.name ++ lkSfV3GuardCbMod.fns.map Fn.name ++
     lkSfV3AdPost68Mod.fns.map Fn.name ++ lkSfV3EntryAllMod.fns.map Fn.name ++
     KEmitData.fns.map Fn.name ++ ["bv_solve_bytes_buf"] ++ lkSfV2MultiSolverTailNames)

private theorem v3_map_name_of_sigs {fns : List Fn} {sigs : List SigEntry}
    (h : fns.map Fn.sig = sigs) : fns.map Fn.name = sigs.map Prod.fst := by
  rw [← h, List.map_map]; rfl

private theorem v3Multi1494Names_eq_flat :
    lkSfV3BudgetMultiBinAllFns.map Fn.name = v3Multi1494NamesFlat := by
  dsimp only [lkSfV3BudgetMultiBinAllFns, v3Multi1494NamesFlat]
  simp only [List.map_append]
  rw [v3Rt_fns_eq_flat, v3_map_name_of_sigs v3Dec_sigs_eq, v3Acc_fns_eq_flat, v3Nb_fns_eq_flat,
    v3Pre12_fns_eq_flat, v3_map_name_of_sigs v3IndTcWrap_sigs_eq, v3Mid23_fns_eq_flat,
    v3_map_name_of_sigs v3IndEntry_sigs_eq, v3_map_name_of_sigs v3GuardCb_sigs_eq,
    v3Post68_fns_eq_flat, v3Entry_fns_eq_flat, lkSfV2MultiSolverFns_map_name]
  simp only [List.map_map, List.append_assoc]; rfl

theorem lkSfV3BudgetMultiBinAllX64_namesNodup :
    (lkSfV3BudgetMultiBinAllFns.map Fn.name).Nodup := by
  rw [v3Multi1494Names_eq_flat]
  exact nodup_of_left_inv (fun s => v3Multi1494NamesBst.lookup s) _ 0 (by t_kernel_rfl)

theorem lkSfV3BudgetMultiBinAllX64_total_fns : lkSfV3BudgetMultiBinAllFns.length = 1494 := by
  have hlen : v3Multi1494NamesFlat.length = 1494 := by t_kernel_rfl
  have hmap := congrArg List.length v3Multi1494Names_eq_flat
  simp only [List.length_map] at hmap; omega

theorem lkSfV3BudgetMultiBinAllX64Code_abiClean :
    abiClean lkSfV3BudgetMultiBinAllX64Code = true := by
  dsimp only [lkSfV3BudgetMultiBinAllX64Code]
  simp only [abiClean_append, lkSfV2RtX64AllCode_abiClean, lkSfV3DecX64Code_abiClean,
    lkSfV2AccX64AllCode_abiClean, lkSfV2TcX64AllCode_abiClean, lkSfV2NbHelperX64AllCode_abiClean,
    lkSfV3AdPre12X64Code_abiClean, lkSfV3IndTcWrapX64Code_abiClean,
    lkSfV3AdMid23X64Code_abiClean, lkSfV3IndEntryX64Code_abiClean,
    lkSfV3GuardCbX64Code_abiClean, lkSfV3AdPost68X64Code_abiClean,
    lkSfV3EntryX64Code_abiClean, lkSfV2BvSolveFlatCode_abiClean,
    lkSfV2MultiSolverTailCode_abiClean, Bool.and_self]

theorem lkSfV3BudgetMultiBinAllX64Code_noBareRel :
    noBareRelLabelProg lkSfV3BudgetMultiBinAllX64Code = true := by
  dsimp only [lkSfV3BudgetMultiBinAllX64Code]
  simp only [noBareRelLabelProg_append, lkSfRtX64AllCode_noBareRel, lkSfV3DecX64Code_noBareRel,
    lkSfAccX64AllCode_noBareRel, lkSfV2TcX64AllCode_noBareRel,
    lkSfV2NbHelperX64AllCode_noBareRel, lkSfV3AdPre12X64Code_noBareRel,
    lkSfV3IndTcWrapX64Code_noBareRel, lkSfV3AdMid23X64Code_noBareRel,
    lkSfV3IndEntryX64Code_noBareRel, lkSfV3GuardCbX64Code_noBareRel,
    lkSfV3AdPost68X64Code_noBareRel, lkSfV3EntryX64Code_noBareRel,
    lkSfV2BvSolveFlatCode_noBareRel, lkSfV2MultiSolverTailCode_noBareRel, Bool.and_self]

/-! ## 3. Rodata + Non-Null Code-Address Extraction -/

private theorem v3_codeAddr_ne_zero_of_check {img : RoCodeImage} {syms : List Sym}
    (hchk : checkCodeOffsetsPosGen img syms = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∀ s ∈ syms, ∃ p : BitVec 64,
      (img.roStateAtWith baseAddr (fun _ => none)).codeAddr s = some p ∧ p ≠ 0#64 := by
  dsimp only [checkCodeOffsetsPosGen] at hchk
  obtain ⟨hszB, hallB⟩ := Bool.and_eq_true _ _ |>.mp hchk
  have hcodeLe : img.codeSize ≤ img.text.size := of_decide_eq_true hszB
  intro s hs; have hall := List.all_eq_true.mp hallB s hs
  cases he : img.entry? s with
  | none => rw [he] at hall; cases hall
  | some off =>
    rw [he] at hall; obtain ⟨h0, hlt⟩ := of_decide_eq_true hall
    refine ⟨baseAddr.toBitVec + BitVec.ofNat 64 off,
      by simp [RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt, he], fun hz => ?_⟩
    have htn := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    have hbase : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
    have hoff : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    rw [hbase, hoff, Nat.mod_eq_of_lt (by omega)] at htn; omega

/-- From any built `1,494`-fn V3-budget 6-solver `RoCodeImage`, extracts
`LkSfV3BudgetMultiBinCodeAddrsNonNull`, `RoConformsAt lkSfV3BudgetMultiBinMod ro`, and
spatially-disjoint `6`-entry table + count `6` + `2,018 B` `mv_kissat` in `ro.mem`. -/
theorem ro_v3BudgetMultiBin_codeAddrs_and_rodata_of_built {img : RoCodeImage}
    (hbuilt : lkSfV3BudgetMultiBinX64Built img)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro ∧ RoConformsAt lkSfV3BudgetMultiBinMod ro ∧
    ∃ (tblPtr cntPtr mvPtr mvLenPtr : BitVec 64)
      (vals : List NativeBinEntryVal) (hlen : vals.length = 6) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      mv_kissat.length = 2018 ∧
      ((SfNativeBinTableMem ro multi6VerifiedBins tblPtr ⋆ cell64 cntPtr 6#64) ⋆
       (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) ro.mem ∧
      (∀ i (hi : i < 6),
        let e := multi6TableEntries[i]'hi; let v := vals[i]'(hlen ▸ hi)
        ro.addr e.roNameSym = some v.trigPtr ∧
        v.trigLen = BitVec.ofNat 64 e.triggerName.utf8ByteSize ∧
        ro.codeAddr e.fnSym = some v.fnPtr ∧ v.fnPtr ≠ 0#64 ∧
        v.maxWork = BitVec.ofNat 64 e.maxWorkCap ∧ v.outLen = 0#64) := by
  intro ro
  have hA := v3_codeAddr_ne_zero_of_check hbuilt.2.2.2.2.1 baseAddr hfit
  have hB := v3_codeAddr_ne_zero_of_check hbuilt.2.2.2.2.2 baseAddr hfit
  have hSubE : ∀ s ∈ lkSfV2ExtraCodeSyms, s ∈ lkSfV2MultiBinExtraCodeSyms := by
    have hc : lkSfV2ExtraCodeSyms.all
        (fun s => lkSfV2MultiBinExtraCodeSyms.contains s) = true := by t_kernel_rfl
    intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs)
  have hAddrs : LkSfV3BudgetMultiBinCodeAddrsNonNull ro :=
    ⟨⟨⟨fun s hs => hA s (List.mem_append_left _ hs), fun s hs => hB s (hSubE s hs)⟩,
      fun s hs => hB s (List.mem_append_right _ hs)⟩,
     fun s hs => hA s (List.mem_append_right _ hs)⟩
  have hconfV2 : RoConformsAt lkSfV2MultiBinMod ro :=
    (RoImgConformsAt.of_check hbuilt.2.2.2.1) baseAddr halign hfit
  have hconfV3 : RoConformsAt lkSfV3BudgetMultiBinMod ro := by
    have hro : lkSfV3BudgetMultiBinMod.rodata = lkSfV2MultiBinMod.rodata := by
      dsimp only [lkSfV3BudgetMultiBinMod, lkSfV3BudgetFullModWithRodata,
        lkSfV2MultiBinMod, lkSfV2FullModWithRodata]
    dsimp only [RoConformsAt, Module.roNames] at hconfV2 ⊢
    rw [hro]; exact hconfV2
  obtain ⟨tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
      haTbl, haCnt, haMv, haMvL, hmvLen, hm, hall⟩ :=
    rodataMemAt_extract_v2MultiBinTable_and_builtinMv hconfV2
  refine ⟨hAddrs, hconfV3, tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
    haTbl, haCnt, haMv, haMvL, hmvLen, hm, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall i hi
  have hfnMem : (multi6TableEntries[i]'hi).fnSym ∈ multi6EntrySyms := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp [multi6TableEntries, multi6EntrySyms, VerifiedNativeBin.toTableEntry,
        bvSolveVerifiedBin, cecVerifiedBin, cecFdVerifiedBin, ariscaVerifiedBin,
        lratVerifiedBin, orderVerifiedBin]
    | _ + 6, h => omega
  obtain ⟨_, hpFn, hpNe⟩ := hAddrs.1.2 _ hfnMem
  exact ⟨h1, h2, h3, (Option.some.inj (h3.symm.trans hpFn)) ▸ hpNe, h4, h5⟩

/-! ## 4. Stage-3 Multi-Binary `CodeSpecEnv` & Compact DAG Extern Plumbing -/

/-- Layer-3b Pass-2 V3-budget multi-binary indirect-call `CodeSpecEnv` (`≤ 8_257_536 B`):
covers ALL `7` V2 callbacks + `5` new V3 callbacks (`4` `lk_sf_v3_ad_*` +
`lk_sf_v3_add_inductive_budget`) + ALL `6` verified static 3-`ByteArray` solvers + `Ψjit`! -/
@[expose] def lkSfV3BudgetMultiBinAdCodeSpec (Γplain Γ : RoState → Env)
    (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    lkSfV2MultiBinAdCodeSpec Γplain Γ Ψjit ro p as bs xs m Q X ∨
    (∃ g ∈ lkSfV3AdCbSrc_fns, ro.codeAddr g.name = some p ∧
      ∃ (has : g.as = as) (hbs : g.rs = bs), Γ ro g.name g.as g.rs (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_v3_add_inductive_budget" = some p ∧
      ∃ (has : lk_sf_v3_add_inductive_budget.as = as)
        (hbs : lk_sf_v3_add_inductive_budget.rs = bs),
        Γ ro "lk_sf_v3_add_inductive_budget"
          lk_sf_v3_add_inductive_budget.as lk_sf_v3_add_inductive_budget.rs
          (has ▸ xs) m (hbs ▸ Q) X)

private def v3FlatAt? : List TFlatFn → Nat → Option TFlatFn
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => v3FlatAt? xs n

private theorem v3FlatAt?_mem : ∀ {xs : List TFlatFn} {n : Nat} {x : TFlatFn},
    v3FlatAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, y, h => by cases h; exact List.Mem.head _
  | _ :: xs, n + 1, y, h => List.Mem.tail _ (v3FlatAt?_mem h)

private def v3SigAt? : List SigEntry → Nat → Option SigEntry
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => v3SigAt? xs n

private theorem v3SigAt?_mem : ∀ {xs : List SigEntry} {n : Nat} {x : SigEntry},
    v3SigAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, y, h => by cases h; exact List.Mem.head _
  | _ :: xs, n + 1, y, h => List.Mem.tail _ (v3SigAt?_mem h)

private def v3CheckZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true | a :: as, b :: bs => f a b && v3CheckZip f as bs | _, _ => false

private theorem v3CheckZip_mem {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, v3CheckZip f xs ys = true →
      ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => nomatch hx
  | _ :: _, [], h, _, _ => by cases h
  | [], _ :: _, h, _, _ => by cases h
  | x :: xs, y :: ys, h, a, ha => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    cases ha with | head => exact ⟨y, h1⟩ | tail _ hm => exact v3CheckZip_mem h2 a hm

private def v3CheckFlat (tfs : List TFlatFn) (b : Nat) (p : SigEntry × Nat) (idx : Nat) : Bool :=
  (Nat.ble b p.2 && Nat.ble p.2 8388608) &&
  (match v3FlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)

private theorem v3CheckFlat_sound {fns : List Fn} {tfs : List TFlatFn} {b : Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : v3CheckFlat tfs b p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v3CheckFlat] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v3FlatAt? tfs idx with
  | none => rw [hget] at hsig; cases hsig
  | some tf =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    cases p with | mk s bd => cases s with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      refine ⟨⟨tf.toFn, hflat ▸ List.mem_map_of_mem (v3FlatAt?_mem hget), rfl, rfl, rfl,
        Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle
      change bd + 8 ≤ 2 ^ 64; omega

private def v3CheckFlatBy (tfs : List TFlatFn) (bOf : Sym → Nat) (p : SigEntry × Nat)
    (idx : Nat) : Bool :=
  (Nat.ble (bOf p.1.1) p.2 && Nat.ble p.2 8388608) &&
  (match v3FlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)

private theorem v3CheckFlatBy_sound {fns : List Fn} {tfs : List TFlatFn} {bOf : Sym → Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : v3CheckFlatBy tfs bOf p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ bOf p.1.1 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v3CheckFlatBy] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v3FlatAt? tfs idx with
  | none => rw [hget] at hsig; cases hsig
  | some tf =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    cases p with | mk s bd => cases s with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      refine ⟨⟨tf.toFn, hflat ▸ List.mem_map_of_mem (v3FlatAt?_mem hget), rfl, rfl, rfl,
        Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle
      change bd + 8 ≤ 2 ^ 64; omega

private def v3CheckSigBy (sigs : List SigEntry) (bOf : Sym → Nat) (p : SigEntry × Nat)
    (idx : Nat) : Bool :=
  (Nat.ble (bOf p.1.1) p.2 && Nat.ble p.2 8388608) &&
  (match v3SigAt? sigs idx with
   | some s => SigEntry.beq s p.1
   | none => false)

private theorem v3CheckSigBy_sound {fns : List Fn} {sigs : List SigEntry} {bOf : Sym → Nat}
    (hsigEq : fns.map Fn.sig = sigs) {p : SigEntry × Nat} {idx : Nat}
    (h : v3CheckSigBy sigs bOf p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ bOf p.1.1 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v3CheckSigBy] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v3SigAt? sigs idx with
  | none => rw [hget] at hsig; cases hsig
  | some s =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    have hmem : s ∈ fns.map Fn.sig := hsigEq ▸ v3SigAt?_mem hget
    obtain ⟨fn, hfn, hfsig⟩ := List.mem_map.mp hmem
    cases p with | mk sp bd => cases sp with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      have h1 : fn.name = nm := congrArg Prod.fst hfsig
      have h2 : fn.as = as := congrArg (fun x => x.2.1) hfsig
      have h3 : fn.rs = rs := congrArg (fun x => x.2.2) hfsig
      refine ⟨⟨fn, hfn, h1, h2, h3, Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle
      change bd + 8 ≤ 2 ^ 64; omega

private theorem v3_extEq {ext : List (SigEntry × Nat)} (h : (ext.map (·.1.1)).Nodup) :
    ∀ p ∈ ext, ∀ q ∈ ext, p.1.1 = q.1.1 → p.2 = q.2 := by
  intro p hp q hq hnm
  induction ext with
  | nil => nomatch hp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases hp with
    | head =>
      cases hq with
      | head => rfl
      | tail _ hqm => exact absurd (hnm ▸ List.mem_map_of_mem hqm) h.1
    | tail _ hpm =>
      cases hq with
      | head => exact absurd (hnm.symm ▸ List.mem_map_of_mem hpm) h.1
      | tail _ hqm => exact ih h.2 hpm hqm

private theorem v3_extDisj {ext : List (SigEntry × Nat)} {fns : List Fn}
    (h : (ext.map (·.1.1) ++ fns.map Fn.name).Nodup) :
    ∀ p ∈ ext, p.1.1 ∉ fns.map Fn.name := fun p hp hf =>
  (List.nodup_append.mp h).2.2 p.1.1 (List.mem_map_of_mem hp) p.1.1 hf rfl

private theorem v3_isInfixAt_14 {α : Type _}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 tail p : List α}
    (h : p = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++
             c10 ++ c11 ++ c12 ++ c13 ++ tail) :
    (∃ k, c0.IsInfixAt p k) ∧ (∃ k, c1.IsInfixAt p k) ∧ (∃ k, c2.IsInfixAt p k) ∧
    (∃ k, c3.IsInfixAt p k) ∧ (∃ k, c4.IsInfixAt p k) ∧ (∃ k, c5.IsInfixAt p k) ∧
    (∃ k, c6.IsInfixAt p k) ∧ (∃ k, c7.IsInfixAt p k) ∧ (∃ k, c8.IsInfixAt p k) ∧
    (∃ k, c9.IsInfixAt p k) ∧ (∃ k, c10.IsInfixAt p k) ∧ (∃ k, c11.IsInfixAt p k) ∧
    (∃ k, c12.IsInfixAt p k) ∧ (∃ k, c13.IsInfixAt p k) := by
  have hL : ∀ (pre mid suf : List α), p = pre ++ mid ++ suf → ∃ k, mid.IsInfixAt p k :=
    fun pre mid suf heq => ⟨pre.length, suf, by rw [heq, List.append_assoc, List.drop_left]⟩
  refine ⟨hL [] c0 _ (by simpa [List.append_assoc] using h),
    hL c0 c1 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1) c2 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2) c3 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3) c4 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4) c5 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5) c6 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6) c7 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) c8 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8) c9 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9) c10 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10) c11 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11) c12 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12) c13 _
      (by simpa [List.append_assoc] using h)⟩

private theorem v3_isInfixAt_sub {α : Type _} {a b p : List α} {k : Nat}
    (hab : ∃ pre suf, a = pre ++ b ++ suf) (ha : a.IsInfixAt p k) :
    ∃ k', b.IsInfixAt p k' := by
  obtain ⟨pre, suf, rfl⟩ := hab
  obtain ⟨tail, htail⟩ := ha
  refine ⟨k + pre.length, suf ++ tail, ?_⟩
  rw [← List.drop_drop, ← htail, List.append_assoc, List.append_assoc, List.drop_left]

private theorem v3_mem_union_comm {a b : Mem 64} (hd : a.inter b = ∅) :
    a.union b = b.union a := by
  apply ExtHashMap.ext_getElem?; intro k
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  by_cases h1 : k ∈ b
  · have h2 : k ∉ a := fun ha =>
      ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, h1⟩)
    rw [ExtHashMap.getElem?_eq_none h2, Option.none_or]
    cases hget : b[k]? with
    | none => rw [ExtHashMap.mem_iff_isSome_getElem?, hget] at h1; cases h1
    | some _ => simp
  · rw [ExtHashMap.getElem?_eq_none h1, Option.or_none, Option.none_or]

private theorem v3_env_le_unframe_frameRo (ro : RoState) {Γ : Env}
    (hnoex : ∀ g as bs xs m Q X, Γ g as bs xs m Q X → Γ g as bs xs m Q (fun _ _ _ _ => False)) :
    Env.le Γ (unframeEnv ro.mem (frameRoEnv ro Γ)) := by
  intro g as bs xs m Q X hΓ hdisj
  refine ⟨m, Q, sep_cast (sep_iff.mpr ⟨m, ro.mem, rfl, hdisj, rfl, rfl⟩) (sep_comm _ _),
    hnoex g as bs xs m Q X hΓ, fun _ _ hm' => sep_cast hm' (sep_comm _ _)⟩

/-- Generic `LinkedCert` -> `x64Target.FnSpecRo` bridge via `Func.wp_frame` + `frameRoEnv`. -/
private theorem v3_linkedCert_fnSpecRo
    {mod : LeanQbe.T.Module} {ext₀ : List (SigEntry × Nat)} {maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod ext₀ [] 0 maxBound)
    {h : x64Target.mach.Host} {ro : RoState} {Γ : RoState → Env} {k₀ : Nat}
    (hnoex : ∀ g as bs xs m Q X, Γ ro g as bs xs m Q X →
      Γ ro g as bs xs m Q (fun _ _ _ _ => False))
    (hc : cert.code.IsInfixAt (x64Target.mach.prog h) k₀) (hu : x64Target.LabelsUnique h)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hlegMod : ∀ f ∈ mod.fns,
      x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
    (hext : ∀ p ∈ ext₀,
      x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ mod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2))
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name)) :
    ∀ g ∈ mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) (cert.bound g.name) 0 := by
  have hwpFr : ∀ f ∈ mod.fns, ∀ xs m Q X,
      frameRoEnv ro (Γ ro) f.name f.as f.rs xs m Q X →
      Func.wp (frameRoEnv ro (Γ ro)) f.body xs m Q X := by
    intro f hf xs m Q X ⟨m_mut, Q_mut, hsep, hS, hQ⟩
    rcases sep_iff.mp hsep with ⟨_, _, rfl, hdisj, rfl, rfl⟩
    have hdisjS : m_mut.inter ro.mem = ∅ := by
      apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr
      intro k hk
      exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk ⊢; exact ⟨hk.2, hk.1⟩)
    rw [v3_mem_union_comm hdisj]
    have hfr := Func.wp_frame (r := ro.mem) (Γ₁ := Γ ro) (Γ₂ := frameRoEnv ro (Γ ro))
      (fun g as' bs' args m₁ P E hd hG =>
        v3_env_le_unframe_frameRo ro hnoex g as' bs' args m₁ P E hG hd)
      (hwf f hf) hdisjS (hwp f hf xs m_mut Q_mut _ hS)
    unfold Func.wp at hfr ⊢
    exact wp_mono (fun vs m' hm => hQ vs m' (sep_cast hm (sep_comm _ _)))
      (fun g cs ys m' hm => by
        rcases sep_iff.mp hm with ⟨_, _, _, _, hF, _⟩; exact False.elim hF) _ _ hfr
  have hExtFr : ∀ p ∈ ext₀,
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule mod (frameRoEnv ro (Γ ro)))
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hspec, has, hrs, huniq⟩ := hext p hp
    have hnotmem := hext_uniq.2 p hp
    refine fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) ?_ has hrs
      (fnSpec_frameRoSpec_of_fnSpecRo hspec)
    intro e he hnm
    rcases List.mem_append.mp he with hf | hex
    · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hf
      exact absurd (hnm ▸ List.mem_map_of_mem hfn) hnotmem
    · obtain ⟨ex, hexm, rfl⟩ := List.mem_map.mp hex
      exact huniq ex hexm hnm
  intro g hg
  have hraw := (cert.fnSpec h (frameRoEnv ro (Γ ro)) k₀ hc hu hacyc hwf hwpFr hExtFr hext_uniq
    (fun _ hx => nomatch hx) hg).2
  obtain ⟨has, hrs⟩ := hlegMod g hg
  have hfnSpec : x64Target.FnSpec h g.name (frameRoEnv ro (Γ ro) g.name g.as g.rs)
      (cert.bound g.name) 0 := by
    intro args m Q X hG s ra R hargs hra hsp hm
    let args' : Tup Val (x64LegalTarget.legalSig g.as) := cast (congrArg (Tup Val) has.symm) args
    let Q' : Post (x64LegalTarget.legalSig g.rs) :=
      fun ys m' => Q (cast (congrArg (Tup Val) hrs) ys) m'
    have hmemSig : g.sig ∈ mod.sigs := List.mem_append_left _ (List.mem_map_of_mem hg)
    have hle : legalEnv x64LegalTarget (Env.ofModule mod (frameRoEnv ro (Γ ro)))
        g.name (x64LegalTarget.legalSig g.as) (x64LegalTarget.legalSig g.rs)
        args' m Q' (fun _ _ _ _ => False) := by
      refine ⟨g.as, g.rs, rfl, rfl, args, Q, (fun _ _ _ _ => False), ?_, ?_, ?_, hmemSig, ?_⟩
      · rw [cast_eq]; exact encodeTup_eq_cast_of_legalSig_eq has args
      · rintro r m₁ ⟨xs, rfl, hq⟩
        dsimp only [Q']
        rw [cast_eq, encodeTup_eq_cast_of_legalSig_eq hrs xs]
        simpa [cast_cast] using hq
      · rintro _ _ _ _ ⟨_, _, _, _, hF⟩; exact False.elim hF
      · rcases hG with ⟨m_mut, Q_mut, hsep, hS, hQ⟩
        exact ⟨m_mut, Q_mut, hsep, hS, hQ⟩
    have hargs' : x64Target.ArgsIn args' s := (x64Target.argsIn_cast has.symm args s).mpr hargs
    refine eventually_weaken _ _ _ _ ?_ (hraw args' m Q' _ hle s ra R hargs' hra hsp hm)
    rintro st (⟨hpc, rets', m1, hP, hrets', hrest, hm1⟩ | ⟨_, _, _, _, hF, _⟩)
    · exact Or.inl ⟨hpc, cast (congrArg (Tup Val) hrs) rets', m1, hP,
        (x64Target.retsIn_cast hrs rets' (x64Target.mach.data st)).mpr hrets', hrest, hm1⟩
    · exact False.elim hF
  refine fnSpecRo_of_fnSpec_framed hfnSpec ?_
  intro args m_mut Q X hdisj hG
  refine ⟨m_mut, Q, sep_cast (sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, rfl, rfl⟩) (sep_comm _ _),
    hnoex _ _ _ _ _ _ _ hG, fun _ _ hm => sep_cast hm (sep_comm _ _)⟩

/-! ## 5. Extern Lookup Tables, Acyclicity, & Nodup Witnesses -/

private meta def findIdxOf (names : List String) (s : String) : Option Nat :=
  let rec go : List String → Nat → Option Nat
    | [], _ => none | x :: xs, i => if x == s then some i else go xs (i + 1)
  go names 0

private meta def tagListExpr (tags : List (Nat × Nat)) : Lean.Expr :=
  Lean.toExpr tags

private meta def mkTaggedSrc (ext : List (SigEntry × Nat)) (pools : List (List String)) :
    Lean.MetaM Lean.Expr := do
  let mut out : List (Nat × Nat) := []
  for p in ext do
    let mut found : Option (Nat × Nat) := none
    for (pool, tid) in pools.zipIdx do
      if found.isNone then
        if let some idx := findIdxOf pool p.1.1 then
          found := some (tid, idx)
    match found with
    | some ti => out := out ++ [ti]
    | none => throwError "v3 mkTaggedSrc: unresolved extern {p.1.1}"
  return tagListExpr out

private meta def mkTaggedNamesSrc (extNames : List String) (pools : List (List String)) :
    Lean.MetaM Lean.Expr := do
  let mut out : List (Nat × Nat) := []
  for nm in extNames do
    let mut found : Option (Nat × Nat) := none
    for (pool, tid) in pools.zipIdx do
      if found.isNone then
        if let some idx := findIdxOf pool nm then
          found := some (tid, idx)
    match found with
    | some ti => out := out ++ [ti]
    | none => throwError "v3 mkTaggedNamesSrc: unresolved extern {nm}"
  return tagListExpr out

private def v3L2AndExtBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfV2TcX64ExtSigs.map Prod.fst)
private def v3Ext1bAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2AccX64Ext0.map (·.1.1) ++ lkSfAccHookMod.fns.map Fn.name)
private def v3Ext2nbAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2NbHelperX64Ext0.map (·.1.1) ++ lkSfV2NbHelperMod.fns.map Fn.name)
private def v3ExtCbCoreAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2CbCoreX64Ext0.map (·.1.1) ++ lkSfV2CbCoreMod.fns.map Fn.name)
private def v3ExtPre12AndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2AdX64Ext0.map (·.1.1) ++ lkSfV3AdPre12Mod.fns.map Fn.name)
private def v3ExtMid23AndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (((lkSfV2AdLayer_fns.take 17).map Fn.name).reverse ++ lkSfV2AdX64Ext0.map (·.1.1) ++
     lkSfV3AdMid23Mod.fns.map Fn.name)
private def v3ExtPost68AndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (((lkSfV2AdLayer_fns.take 40).map Fn.name).reverse ++ lkSfV2AdX64Ext0.map (·.1.1) ++
     lkSfV3AdPost68Mod.fns.map Fn.name)
private def v3ExtEntryAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV3EntryX64Ext0.map (·.1.1) ++ lkSfV3EntryAllMod.fns.map Fn.name)

private theorem v3L2AndExt_nodup :
    (lkSfV2TcX64FlatFns.map TFlatFn.name ++ lkSfV2TcX64ExtSigs.map Prod.fst).Nodup :=
  nodup_of_left_inv (fun s => v3L2AndExtBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem v3Ext1b_nodup :
    (lkSfV2AccX64Ext0.map (·.1.1) ++ lkSfAccHookMod.fns.map Fn.name).Nodup := by
  rw [v3Acc_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3Ext1bAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem v3Ext2nb_nodup :
    (lkSfV2NbHelperX64Ext0.map (·.1.1) ++ lkSfV2NbHelperMod.fns.map Fn.name).Nodup := by
  rw [v3Nb_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3Ext2nbAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem v3ExtSync_nodup :
    (lkSfV2SyncX64PlainExt0.map (·.1.1) ++ lkSfV2SyncMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV2SyncX64PlainExt0.map (·.1.1) ++ lkSfV2SyncMod.fns.map Fn.name) = true)
private theorem v3ExtCbCore_nodup :
    (lkSfV2CbCoreX64Ext0.map (·.1.1) ++ lkSfV2CbCoreMod.fns.map Fn.name).Nodup := by
  rw [lkSfV2CbCoreX64MatMod_fns_eq.symm.trans lkSfV2CbCoreX64MatMod_fns_flat_eq, List.map_map]
  exact nodup_of_left_inv (fun s => v3ExtCbCoreAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem v3ExtAccelCb_nodup :
    (lkSfV2AccelCbX64Ext0.map (·.1.1) ++ lkSfV2AccelCbMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV2AccelCbX64Ext0.map (·.1.1) ++ lkSfV2AccelCbMod.fns.map Fn.name) = true)
private theorem v3ExtPre12_nodup :
    (lkSfV2AdX64Ext0.map (·.1.1) ++ lkSfV3AdPre12Mod.fns.map Fn.name).Nodup := by
  rw [v3Pre12_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3ExtPre12AndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem v3ExtMid23_nodup :
    (lkSfV2AdX64_ext17.map (·.1.1) ++ lkSfV3AdMid23Mod.fns.map Fn.name).Nodup := by
  rw [v3Mid23_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3ExtMid23AndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem v3ExtPost68_nodup :
    (lkSfV2AdX64_ext40.map (·.1.1) ++ lkSfV3AdPost68Mod.fns.map Fn.name).Nodup := by
  rw [v3Post68_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3ExtPost68AndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem v3ExtEntry_nodup :
    (lkSfV3EntryX64Ext0.map (·.1.1) ++ lkSfV3EntryAllMod.fns.map Fn.name).Nodup := by
  rw [v3Entry_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3ExtEntryAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem v3ExtDec_nodup :
    (lkSfV3DecX64Ext0.map (·.1.1) ++ lkSfV3DecMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV3DecX64Ext0.map (·.1.1) ++ lkSfV3DecMod.fns.map Fn.name) = true)
private theorem v3ExtIndTcWrap_nodup :
    (lkSfV3IndTcWrapX64Ext0.map (·.1.1) ++ lkSfV3IndTcWrapMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV3IndTcWrapX64Ext0.map (·.1.1) ++ lkSfV3IndTcWrapMod.fns.map Fn.name) = true)
private theorem v3ExtIndEntry_nodup :
    (lkSfV3IndEntryX64Ext0.map (·.1.1) ++ lkSfV3IndEntryMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV3IndEntryX64Ext0.map (·.1.1) ++ lkSfV3IndEntryMod.fns.map Fn.name) = true)
private theorem v3ExtGuardCb_nodup :
    (lkSfV3GuardCbX64Ext0.map (·.1.1) ++ lkSfV3GuardCbMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV3GuardCbX64Ext0.map (·.1.1) ++ lkSfV3GuardCbMod.fns.map Fn.name) = true)

private theorem v3Rt_fns_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  have h := lkSfV3BudgetMultiBinAllX64_namesNodup
  dsimp only [lkSfV3BudgetMultiBinAllFns] at h
  simp only [List.map_append, List.append_assoc] at h
  exact (List.nodup_append.mp h).1
private theorem v3Nb_fns_nodup : (lkSfV2NbHelperMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3Ext2nb_nodup).2.1
private theorem v3Sync_fns_nodup : (lkSfV2SyncMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3ExtSync_nodup).2.1
private theorem v3CbCore_fns_nodup : (lkSfV2CbCoreMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3ExtCbCore_nodup).2.1
private theorem v3AccelCb_fns_nodup : (lkSfV2AccelCbMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3ExtAccelCb_nodup).2.1
private theorem v3Pre12_fns_nodup : (lkSfV3AdPre12Mod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3ExtPre12_nodup).2.1
private theorem v3Mid23_fns_nodup : (lkSfV3AdMid23Mod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3ExtMid23_nodup).2.1
private theorem v3Post68_fns_nodup : (lkSfV3AdPost68Mod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3ExtPost68_nodup).2.1
private theorem v3Entry_fns_nodup : (lkSfV3EntryAllMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3ExtEntry_nodup).2.1

private theorem v3Dec_acyc : lkSfV3DecMod.checkAcyclic = true := by t_kernel_rfl
private theorem v3IndTcWrap_acyc : lkSfV3IndTcWrapMod.checkAcyclic = true := by t_kernel_rfl
private theorem v3IndEntry_acyc : lkSfV3IndEntryMod.checkAcyclic = true := by t_kernel_rfl
private theorem v3GuardCb_acyc : lkSfV3GuardCbMod.checkAcyclic = true := by t_kernel_rfl

private theorem v3_legalSig_of_all {fns : List Fn}
    (h : fns.all (fun f =>
      (x64LegalTarget.legalSig f.as == f.as) && (x64LegalTarget.legalSig f.rs == f.rs)) = true) :
    ∀ f ∈ fns, x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  intro f hf
  have hc := List.all_eq_true.mp h f hf
  obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp hc
  exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hr⟩

private theorem v3Dec_leg : ∀ f ∈ lkSfV3DecMod.fns,
    x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs :=
  v3_legalSig_of_all (by t_kernel_rfl)
private theorem v3IndTcWrap_leg : ∀ f ∈ lkSfV3IndTcWrapMod.fns,
    x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs :=
  v3_legalSig_of_all (by t_kernel_rfl)
private theorem v3IndEntry_leg : ∀ f ∈ lkSfV3IndEntryMod.fns,
    x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs :=
  v3_legalSig_of_all (by t_kernel_rfl)
private theorem v3GuardCb_leg : ∀ f ∈ lkSfV3GuardCbMod.fns,
    x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs :=
  v3_legalSig_of_all (by t_kernel_rfl)

private def v3Ext1bSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2AccX64Ext0 [lkSfRtLiveMod.fns.map Fn.name]
private def v3Ext2PlainSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2TcX64PlainExtBounds
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name]
private def v3Ext2Src : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2TcX64ExtBounds [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name]
private def v3Ext2nbSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2NbHelperX64Ext0 [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name]
private def v3ExtSyncSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2SyncX64PlainExt0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name]
private def v3ExtCbCoreSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2CbCoreX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelperMod.fns.map Fn.name,
     lkSfV2SyncMod.fns.map Fn.name]
private def v3ExtAccelCbSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2AccelCbX64Ext0 [lkSfV2CbCoreMod.fns.map Fn.name]
private def v3ExtDecSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3DecX64Ext0 [lkSfRtLiveMod.fns.map Fn.name]
private def v3ExtPre12Src : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2AdX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelperMod.fns.map Fn.name]
private def v3ExtIndTcWrapSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3IndTcWrapX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name]
private def v3ExtMid23Src : List (Nat × Nat) := by_elab
  mkTaggedNamesSrc
    (((lkSfV2AdLayer_fns.take 17).map Fn.name).reverse ++ lkSfV2AdX64Ext0.map (·.1.1))
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelperMod.fns.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3IndTcWrapMod.fns.map Fn.name]
private def v3ExtIndEntrySrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3IndEntryX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3IndTcWrapMod.fns.map Fn.name,
     lkSfV3AdMid23Mod.fns.map Fn.name]
private def v3ExtGuardCbSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3GuardCbX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name]
private def v3ExtPost68Src : List (Nat × Nat) := by_elab
  mkTaggedNamesSrc
    (((lkSfV2AdLayer_fns.take 40).map Fn.name).reverse ++ lkSfV2AdX64Ext0.map (·.1.1))
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelperMod.fns.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3IndTcWrapMod.fns.map Fn.name,
     lkSfV3AdMid23Mod.fns.map Fn.name]
private def v3ExtEntrySrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3EntryX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfV3DecMod.fns.map Fn.name,
     lkSfAccHookMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV2NbHelperMod.fns.map Fn.name, lkSfV3AdPre12Mod.fns.map Fn.name,
     lkSfV3IndTcWrapMod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name,
     lkSfV3IndEntryMod.fns.map Fn.name, lkSfV3GuardCbMod.fns.map Fn.name,
     lkSfV3AdPost68Mod.fns.map Fn.name]

private theorem v3_tcWf {M : List Fn}
    (hflat : ∀ f ∈ M, f ∈ lkSfV2TcX64FlatFns.map TFlatFn.toFn) :
    ∀ f ∈ M, f.Wf := fun f hf => by
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp (hflat f hf); exact Func.wf_of_denote tf.body rfl

private theorem v3_tcLeg {M : List Fn}
    (hflat : ∀ f ∈ M, f ∈ lkSfV2TcX64FlatFns.map TFlatFn.toFn) :
    ∀ f ∈ M, x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  have hc : lkSfV2TcX64FlatFns.all (fun tf =>
      (x64LegalTarget.legalSig tf.as == tf.as) &&
      (x64LegalTarget.legalSig tf.rs == tf.rs)) = true := by t_kernel_rfl
  intro f hf; obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp (hflat f hf)
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc tf htf)
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩

private theorem v3_checkExtLegalUniq {ext : List (SigEntry × Nat)} {exts : List Extern}
    (h : ext.all (fun p =>
      (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
      (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2) &&
      exts.all (fun e =>
        if e.name == p.1.1 then (e.as == p.1.2.1) && (e.rs == p.1.2.2) else true)) = true) :
    ∀ p ∈ ext,
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ exts, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) := by
  intro p hp
  have hc := List.all_eq_true.mp h p hp
  obtain ⟨h1, hall⟩ := Bool.and_eq_true _ _ |>.mp hc
  obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp h1
  refine ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hr, fun e he hnm => ?_⟩
  have h2 := List.all_eq_true.mp hall e he
  rw [hnm] at h2
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

private theorem v3_hExt1bMem : ∀ p ∈ lkSfV2AccX64Ext0,
    (∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p t => v3CheckFlat lkSfRtX64AllFlat 1280 p t.2)
      lkSfV2AccX64Ext0 v3Ext1bSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  exact v3CheckFlat_sound v3Rt_fns_eq_flat h

private theorem v3_hExt2Aux {ext : List (SigEntry × Nat)} {src : List (Nat × Nat)} {b1b : Nat}
    (hc : v3CheckZip (fun p tag =>
      (match tag.1 with
       | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
       | _ => v3CheckFlat lkSfV2AccX64AllFlat b1b p tag.2) &&
      (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
      (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2) &&
      lkSfV2TcX64ExtSigs.all (fun s =>
        if s.1 == p.1.1 then (s.2.1 == p.1.2.1) && (s.2.2 == p.1.2.2) else true))
      ext src = true) :
    ∀ p ∈ ext,
      ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1b ≤ p.2)) ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  obtain ⟨h1, hall⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h2, hrs⟩ := Bool.and_eq_true _ _ |>.mp h1
  obtain ⟨hsrc, has⟩ := Bool.and_eq_true _ _ |>.mp h2
  have huniq : ∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2 := by
    intro e hm heq; have hs := List.all_eq_true.mp hall e hm; rw [heq] at hs
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs; exact hs
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat hsrc
    exact ⟨Or.inl hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩
  | succ _ =>
    obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Acc_fns_eq_flat hsrc
    exact ⟨Or.inr hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩

private theorem v3_hExt2PlainMem : ∀ p ∈ lkSfV2TcX64PlainExtBounds,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2)) ∧
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 :=
  v3_hExt2Aux (b1b := 1536) (ext := lkSfV2TcX64PlainExtBounds)
    (src := v3Ext2PlainSrc) (by t_kernel_rfl)

private theorem v3_hExt2Mem : ∀ p ∈ lkSfV2TcX64ExtBounds,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2)) ∧
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 :=
  v3_hExt2Aux (b1b := 4063232) (ext := lkSfV2TcX64ExtBounds)
    (src := v3Ext2Src) (by t_kernel_rfl)

private theorem v3_hExt2nbMem : ∀ p ∈ lkSfV2NbHelperX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        1536 ≤ p.2 ∧ lkSfV2AccX64Cert.bound f.name ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | _ => v3CheckFlat lkSfV2AccX64AllFlat 1536 p tag.2 &&
             Nat.ble ((lookupFnBound lkSfV2AccX64AllBnds p.1.1).getD 0) p.2)
      lkSfV2NbHelperX64Ext0 v3Ext2nbSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ _ =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨⟨f, hf, hnm, ha, hr, hb1⟩, hfit⟩ := v3CheckFlat_sound v3Acc_fns_eq_flat h1
    have hb2 : lkSfV2AccX64Cert.bound f.name ≤ p.2 := by
      rw [hnm]; change (lookupFnBound (lkSfV2AccX64AllBnds ++ []) p.1.1).getD 0 ≤ p.2
      rw [List.append_nil]; exact Nat.le_of_ble_eq_true h2
    exact ⟨Or.inr ⟨f, hf, hnm, ha, hr, hb1, hb2⟩, hfit⟩

private theorem v3_hExtSyncMem : ∀ p ∈ lkSfV2SyncX64PlainExt0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3932160 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | _ => v3CheckFlat lkSfV2TcX64FlatFns 3932160 p tag.2)
      lkSfV2SyncX64PlainExt0 v3ExtSyncSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ _ =>
    obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64PlainBudgetMod_fns_flat_eq h
    exact ⟨Or.inr hf, hfit⟩

private theorem v3_hExtCbCoreMem : ∀ p ∈ lkSfV2CbCoreX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3932160 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV2SyncMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3936256 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3CheckFlat lkSfV2AccX64AllFlat 1536 p tag.2
      | 2 => v3CheckFlat lkSfV2TcX64FlatFns 3932160 p tag.2
      | 3 => v3CheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | _ => v3CheckFlat lkSfV2SyncX64PlainAllFlat 3936256 p tag.2)
      lkSfV2CbCoreX64Ext0 v3ExtCbCoreSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Acc_fns_eq_flat h; exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64PlainBudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Nb_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ _ =>
          obtain ⟨hf, hfit⟩ := v3CheckFlat_sound
            (lkSfV2SyncX64PlainMatMod_fns_eq.symm.trans lkSfV2SyncX64PlainMatMod_fns_flat_eq) h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hf))), hfit⟩

private theorem v3_hExtAccelCbMem : ∀ p ∈ lkSfV2AccelCbX64Ext0,
    (∃ f ∈ lkSfV2CbCoreMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4000000 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p t => v3CheckFlat lkSfV2CbCoreX64AllFlat 4000000 p t.2)
      lkSfV2AccelCbX64Ext0 v3ExtAccelCbSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  exact v3CheckFlat_sound
    (lkSfV2CbCoreX64MatMod_fns_eq.symm.trans lkSfV2CbCoreX64MatMod_fns_flat_eq) h

private theorem v3_hExtDecMem : ∀ p ∈ lkSfV3DecX64Ext0,
    (∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p t => v3CheckFlat lkSfRtX64AllFlat 1280 p t.2)
      lkSfV3DecX64Ext0 v3ExtDecSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  exact v3CheckFlat_sound v3Rt_fns_eq_flat h

private theorem v3_hExtPre12Mem : ∀ p ∈ lkSfV2AdX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3CheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => v3CheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | _ => v3CheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2)
      lkSfV2AdX64Ext0 v3ExtPre12Src = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Acc_fns_eq_flat h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ _ =>
        obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Nb_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

private theorem v3_hExtIndTcWrapMem : ∀ p ∈ lkSfV3IndTcWrapX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Pre12BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3CheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | _ => v3CheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3Pre12BndsLit nm).getD 0) p tag.2)
      lkSfV3IndTcWrapX64Ext0 v3ExtIndTcWrapSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ _ =>
      obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Pre12_fns_eq_flat h
      exact ⟨Or.inr (Or.inr hf), hfit⟩

private theorem v3_hExtMid23Mem : ∀ p ∈ lkSfV2AdX64_ext17,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Pre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3IndTcWrapBndLit p.1.1 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3CheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => v3CheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 3 => v3CheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | 4 => v3CheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3Pre12BndsLit nm).getD 0) p tag.2
      | _ => v3CheckSigBy v3IndTcWrapSigsLit v3IndTcWrapBndLit p tag.2)
      lkSfV2AdX64_ext17 v3ExtMid23Src = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Acc_fns_eq_flat h; exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Nb_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Pre12_fns_eq_flat h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ _ =>
            obtain ⟨hf, hfit⟩ := v3CheckSigBy_sound v3IndTcWrap_sigs_eq h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf)))), hfit⟩

private theorem v3_hExtIndEntryMem : ∀ p ∈ lkSfV3IndEntryX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Pre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3IndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Mid23BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3CheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 2 => v3CheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3Pre12BndsLit nm).getD 0) p tag.2
      | 3 => v3CheckSigBy v3IndTcWrapSigsLit v3IndTcWrapBndLit p tag.2
      | _ => v3CheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3Mid23BndsLit nm).getD 0) p tag.2)
      lkSfV3IndEntryX64Ext0 v3ExtIndEntrySrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Pre12_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3CheckSigBy_sound v3IndTcWrap_sigs_eq h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ _ =>
          obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Mid23_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hf))), hfit⟩

private theorem v3_hExtGuardCbMem : ∀ p ∈ lkSfV3GuardCbX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Pre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Mid23BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3CheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 2 => v3CheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3Pre12BndsLit nm).getD 0) p tag.2
      | _ => v3CheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3Mid23BndsLit nm).getD 0) p tag.2)
      lkSfV3GuardCbX64Ext0 v3ExtGuardCbSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Pre12_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ _ =>
        obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Mid23_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

private theorem v3_hExtPost68Mem : ∀ p ∈ lkSfV2AdX64_ext40,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Pre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3IndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Mid23BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3CheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => v3CheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 3 => v3CheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | 4 => v3CheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3Pre12BndsLit nm).getD 0) p tag.2
      | 5 => v3CheckSigBy v3IndTcWrapSigsLit v3IndTcWrapBndLit p tag.2
      | _ => v3CheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3Mid23BndsLit nm).getD 0) p tag.2)
      lkSfV2AdX64_ext40 v3ExtPost68Src = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Acc_fns_eq_flat h; exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Nb_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Pre12_fns_eq_flat h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ t => cases t with
            | zero =>
              obtain ⟨hf, hfit⟩ := v3CheckSigBy_sound v3IndTcWrap_sigs_eq h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hfit⟩
            | succ _ =>
              obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Mid23_fns_eq_flat h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))), hfit⟩

private theorem v3Dec_extLegalUniq : ∀ p ∈ lkSfV3DecX64Ext0,
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV3DecMod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) :=
  v3_checkExtLegalUniq (ext := lkSfV3DecX64Ext0) (exts := lkSfV3DecMod.externs) (by t_kernel_rfl)

private theorem v3IndTcWrap_extLegalUniq : ∀ p ∈ lkSfV3IndTcWrapX64Ext0,
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV3IndTcWrapMod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) :=
  v3_checkExtLegalUniq (ext := lkSfV3IndTcWrapX64Ext0) (exts := lkSfV3IndTcWrapMod.externs)
    (by t_kernel_rfl)

private theorem v3IndEntry_extLegalUniq : ∀ p ∈ lkSfV3IndEntryX64Ext0,
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV3IndEntryMod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) :=
  v3_checkExtLegalUniq (ext := lkSfV3IndEntryX64Ext0) (exts := lkSfV3IndEntryMod.externs)
    (by t_kernel_rfl)

private theorem v3GuardCb_extLegalUniq : ∀ p ∈ lkSfV3GuardCbX64Ext0,
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV3GuardCbMod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) :=
  v3_checkExtLegalUniq (ext := lkSfV3GuardCbX64Ext0) (exts := lkSfV3GuardCbMod.externs)
    (by t_kernel_rfl)

private theorem v3_mid23_fns_decomp :
    lkSfV3AdMid23Mod.fns =
      (lkSfV2IndHelperSrc_fns.drop 13 ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns := by
  have h1 : lkSfV2AdLayer_fns =
      (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns.take 13) ++
      ((lkSfV2IndHelperSrc_fns.drop 13 ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns) ++
      lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2SimpleInd_fns, lkSfV2AdPost_fns]
    simp only [List.append_assoc]
    rw [← List.append_assoc (lkSfV2IndHelperSrc_fns.take 13), List.take_append_drop]
  have hlen17 : (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns.take 13).length = 17 := by
    simp only [List.length_append, List.length_take]
    have h4 : lkSfV2SyncSrc_fns.length = 4 := rfl
    have h17 : lkSfV2IndHelperSrc_fns.length = 17 := rfl
    omega
  have hlen23 :
      ((lkSfV2IndHelperSrc_fns.drop 13 ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns).length = 23 := by
    simp only [List.length_append, List.length_drop]
    have h17 : lkSfV2IndHelperSrc_fns.length = 17 := rfl
    have h6 : lkSfV2IndCheckSrc_fns.length = 6 := rfl
    have h2 : lkSfV2IndBuildSrc_fns.length = 2 := rfl
    have h3 : lkSfV2IndEntrySrc_fns.length = 3 := rfl
    have h4a : lkSfV2GuardSrc_fns.length = 4 := rfl
    have h4b : lkSfV2AdCbSrc_fns.length = 4 := rfl
    omega
  change (lkSfV2AdLayer_fns.drop 17).take 23 = _
  rw [h1, List.append_assoc, ← hlen17, List.drop_left, ← hlen23, List.take_left]

private theorem v3_hExtEntryMem : ∀ p ∈ lkSfV3EntryX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV3DecMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 2048 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Pre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3IndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Mid23BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndEntryMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        8257536 ≤ p.2) ∨
     (∃ f ∈ lkSfV3GuardCbMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3GuardCbBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPost68Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3Post68BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3CheckZip (fun p tag => match tag.1 with
      | 0 => v3CheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3CheckSigBy v3DecSigsLit (fun _ => 2048) p tag.2
      | 2 => v3CheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 3 => v3CheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 4 => v3CheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | 5 => v3CheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3Pre12BndsLit nm).getD 0) p tag.2
      | 6 => v3CheckSigBy v3IndTcWrapSigsLit v3IndTcWrapBndLit p tag.2
      | 7 => v3CheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3Mid23BndsLit nm).getD 0) p tag.2
      | 8 => v3CheckSigBy v3IndEntrySigsLit (fun _ => 8257536) p tag.2
      | 9 => v3CheckSigBy v3GuardCbSigsLit v3GuardCbBndLit p tag.2
      | _ => v3CheckFlatBy lkSfV3AdPost68X64AllFlat
               (fun nm => (lookupFnBound v3Post68BndsLit nm).getD 0) p tag.2)
      lkSfV3EntryX64Ext0 v3ExtEntrySrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3CheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Rt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3CheckSigBy_sound v3Dec_sigs_eq h; exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Acc_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v3CheckFlat_sound v3Nb_fns_eq_flat h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ t => cases t with
            | zero =>
              obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Pre12_fns_eq_flat h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hfit⟩
            | succ t => cases t with
              | zero =>
                obtain ⟨hf, hfit⟩ := v3CheckSigBy_sound v3IndTcWrap_sigs_eq h
                exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))), hfit⟩
              | succ t => cases t with
                | zero =>
                  obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Mid23_fns_eq_flat h
                  exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl hf))))))), hfit⟩
                | succ t => cases t with
                  | zero =>
                    obtain ⟨hf, hfit⟩ := v3CheckSigBy_sound v3IndEntry_sigs_eq h
                    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl hf)))))))), hfit⟩
                  | succ t => cases t with
                    | zero =>
                      obtain ⟨hf, hfit⟩ := v3CheckSigBy_sound v3GuardCb_sigs_eq h
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl hf))))))))), hfit⟩
                    | succ _ =>
                      obtain ⟨hf, hfit⟩ := v3CheckFlatBy_sound v3Post68_fns_eq_flat h
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr hf))))))))), hfit⟩

private theorem v3_codeSpecOk_singleton {h : x64Target.mach.Host} {ro : RoState} {nm : Sym}
    {as bs : List Ty} {S : Spec as bs} {b : Nat}
    (hca : x64Target.CodeAddrOk h ro) (hfn : x64Target.FnSpecRo h ro nm S b 0)
    {p : BitVec 64} (hp : ro.codeAddr nm = some p) :
    x64Target.FnSpecGen h (some ro) (x64Target.mach.ofBits p) S b 0 := by
  have haddr : x64Target.mach.ofBits p = x64Target.mach.labelAddr h nm := by
    rw [← hca nm p hp, x64Target.mach.ofBits_addrBits (x64Target.mach.addrValid_labelAddr h nm)]
  rw [haddr]; exact hfn

private theorem v3_codeSpecOk_ad {h : x64Target.mach.Host} {ro : RoState}
    {Γplain Γ : RoState → Env} {Ψjit : RoState → CodeSpecEnv} (hca : x64Target.CodeAddrOk h ro)
    (hV2AdCbs : ∀ g ∈ lkSfV2AdCbSrc_fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0)
    (hV2AddInd : x64Target.FnSpecRo h ro "lk_sf_v2_ad_add_inductive"
      (Γ ro "lk_sf_v2_ad_add_inductive" lk_sf_v2_ad_add_inductive.as
        lk_sf_v2_ad_add_inductive.rs) 8257536 0)
    (hV3AdCbs : ∀ g ∈ lkSfV3AdCbSrc_fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0)
    (hV3AddInd : x64Target.FnSpecRo h ro "lk_sf_v3_add_inductive_budget"
      (Γ ro "lk_sf_v3_add_inductive_budget" lk_sf_v3_add_inductive_budget.as
        lk_sf_v3_add_inductive_budget.rs) 8257536 0)
    (hAcc : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 8257536 0)
    (hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 8257536 0)
    (hCbCore : x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0) :
    x64Target.CodeSpecOk h ro (lkSfV3BudgetMultiBinAdCodeSpec Γplain Γ Ψjit ro) 8257536 0 := by
  intro p as bs xs m Q X hcs s ra R hargs hra hspSt hm
  rcases hcs with hV2 | ⟨g, hg, hp, has, hbs, hG⟩ | ⟨hp, has, hbs, hG⟩
  · rcases hV2 with ⟨g, hg, hp, has, hbs, hG⟩ | ⟨hp, has, hbs, hG⟩ | ⟨hp, has, hbs, hG⟩ |
        ⟨hp, has, hbs, hG⟩ | hCb
    · subst has; subst hbs
      exact v3_codeSpecOk_singleton hca (hV2AdCbs g hg) hp xs m Q X hG s ra R hargs hra hspSt hm
    · subst has; subst hbs
      exact v3_codeSpecOk_singleton hca hV2AddInd hp xs m Q X hG s ra R hargs hra hspSt hm
    · subst has; subst hbs
      exact v3_codeSpecOk_singleton hca hAcc hp xs m Q X hG s ra R hargs hra hspSt hm
    · subst has; subst hbs
      exact v3_codeSpecOk_singleton hca hCoreVm hp xs m Q X hG s ra R hargs hra hspSt hm
    · have hfn : x64Target.FnSpecGen h (some ro) (x64Target.mach.ofBits p)
          (fun xs' m' Q' X' => lkSfV2MultiBinCbCoreCodeSpec Ψjit ro p as bs xs' m' Q' X') 4096 0 :=
        fun xs' m' Q' X' h' s' ra' R' ha' hr' hs' hm' =>
          hCbCore p as bs xs' m' Q' X' h' s' ra' R' ha' hr' hs' hm'
      exact (hfn.mono_bound (by omega : 4096 ≤ 8257536) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
        xs m Q X hCb s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact v3_codeSpecOk_singleton hca (hV3AdCbs g hg) hp xs m Q X hG s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact v3_codeSpecOk_singleton hca hV3AddInd hp xs m Q X hG s ra R hargs hra hspSt hm

/-! ## 6. Master 2-Pass `8 MiB` Realization & `Amd64.Native.byteSemRoRel8M` Theorems -/

private theorem lkSfV3BudgetMultiBinX64_pass1_core
    {h : x64Target.mach.Host} {ro : RoState} {Γplain : RoState → Env} {Ψjit : RoState → CodeSpecEnv}
    (hnoexPlain : ∀ g as bs xs m Q X,
      Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
    (hL1Plain : ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1bPlain : ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL2PlainRef : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
    (hL2nbPlain : ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hSyncPlain : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hAccelCbPlain : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hpolyMulti : ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)
    (hJitOk : x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    (hlblUniq : x64Target.LabelsUnique h) (hroOk : x64Target.RoAddrOk h ro)
    (hcaOk : x64Target.CodeAddrOk h ro)
    {k1 k1b k2 k2nb kPre12 kPost68 kbv ktail : Nat}
    (hinf1 : lkSfRtX64Cert.code.IsInfixAt (x64Target.mach.prog h) k1)
    (hinf1b : lkSfV2AccX64Cert.code.IsInfixAt (x64Target.mach.prog h) k1b)
    (hinf2 : lkSfV2TcX64SccCert.code.IsInfixAt (x64Target.mach.prog h) k2)
    (hinf2nb : lkSfV2NbHelperX64Cert.code.IsInfixAt (x64Target.mach.prog h) k2nb)
    (hinfPre12 : lkSfV3AdPre12X64Cert.code.IsInfixAt (x64Target.mach.prog h) kPre12)
    (hinfPost68 : lkSfV3AdPost68X64Cert.code.IsInfixAt (x64Target.mach.prog h) kPost68)
    (hinfBv : NativeBvSolve.bvSolveNativeCert.code.IsInfixAt (x64Target.mach.prog h) kbv)
    (hinfTail : lkSfV2MultiSolverTailCode.IsInfixAt (x64Target.mach.prog h) ktail) :
    x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0 ∧
    x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0 := by
  have hL1 : ∀ f ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1280 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v3Rt_fns_nodup hL1Plain hinf1 hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) hf).2
      ).mono_bound (lkSfRtX64Cert.bound_le_max f.name) (by change 1280 + 8 ≤ 2 ^ 64; omega)
  have hCoreVmPlain : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v3Rt_fns_nodup hL1Plain hinf1 hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)
        lk_sf_corevm_exec_cb_mem_rtLive).2).mono_bound
      lkSfCoreVmX64_bound_le_indMv (by change 1024 + 8 ≤ 2 ^ 64; omega)
  have hMulti6 : x64Target.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) 4096 0 :=
    lkSfV2MultiSolver_codeSpecOk_multi6 hcaOk hlblUniq hinfBv hinfTail hpolyMulti
  have hJit : x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0 := hJitOk hcaOk hCoreVmPlain
  have hcsCbCore : x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0 := by
    intro p as bs xs m Q X hcs
    rcases hcs with hNb | hJ
    · exact hMulti6 p as bs xs m Q X hNb
    · exact hJit p as bs xs m Q X hJ
  have hExt0Eq : lkSfAccX64Ext0 = lkSfV2AccX64Ext0 := by t_kernel_rfl
  have hL1b : ∀ f ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1536 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfAccX64PlainCert lkSfAccHookMod_fns_nodup hL1bPlain
        (by rw [lkSfAccX64PlainCert_code_eq_v2Acc]; exact hinf1b) hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun p hp => by
          rw [hExt0Eq] at hp; obtain ⟨⟨g, hg, hnm, ha, hr, hb⟩, hfit⟩ := v3_hExt1bMem p hp
          rw [← hnm, ← ha, ← hr]
          exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1 g hg).mono_bound hb hfit))
        (by rw [hExt0Eq]; exact v3_extEq (List.nodup_append.mp v3Ext1b_nodup).1)
        (by rw [hExt0Eq]; exact v3_extDisj v3Ext1b_nodup) hf).2).mono_bound
      (lkSfAccX64PlainCert.bound_le_max f.name) (by change 1536 + 8 ≤ 2 ^ 64; omega)
  have hL2PlainWf := v3_tcWf (fun f hf => lkSfV2TcX64PlainBudgetMod_fns_flat_eq ▸ hf)
  have hL2PlainLeg := v3_tcLeg (fun f hf => lkSfV2TcX64PlainBudgetMod_fns_flat_eq ▸ hf)
  have hL2 : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 3932160 0 := fun f hf => by
    have h2raw := (lkSfV2TcX64PlainSccCert.fnSpec h (frameRoEnv ro (Γplain ro)) _
      (by rw [lkSfV2TcX64PlainSccCert_code_eq_tc]; exact hinf2) hlblUniq
      (List.nodup_append.mp v3L2AndExt_nodup).2.1
      (by
        rw [lkSfV2TcX64PlainBudgetMod_fns_flat_eq, List.map_map]
        exact fun x hx hy => (List.nodup_append.mp v3L2AndExt_nodup).2.2 x hx x hy rfl)
      hL2PlainWf
      (fun p hp => by
        obtain ⟨hsrc, has, hrs, huniq, hfit⟩ := v3_hExt2PlainMem p hp
        have hb : x64Target.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit
        exact targetNoPostPair_fnSpecGen_iff.mpr
          (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs
            (fnSpec_frameRoSpec_of_fnSpecRo hb)))
      (by
        have hnd : (lkSfV2TcX64PlainExtBounds.map (·.1.1)).Nodup := by
          rw [show lkSfV2TcX64PlainExtBounds.map (·.1.1) = lkSfV2TcX64ExtSigs.map Prod.fst by
            t_kernel_rfl]
          exact (List.nodup_append.mp v3L2AndExt_nodup).2.1
        exact v3_extEq hnd)
      (fun _ hx => nomatch hx) (Target.TablesOk_nil (targetNoPostPair x64Target) h) hf).2
    obtain ⟨has, hrs⟩ := hL2PlainLeg f hf
    have h2ro : x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs)
        (lkSfV2TcX64PlainSccCert.bound f.name) 0 :=
      fnSpecRo_of_fnSpec_framed
        (fnSpec_of_legalEnv_onlyFn has hrs (targetNoPostPair_fnSpecGen_iff.mp h2raw))
        fun xs m_mut Q X hdisj hG => by
          have hfr := semChunksTables_frame_ro ro.mem lkSfV2TcX64PlainSccCert.chunks
            lkSfV2TcX64ExtSigs (fun k hk => hL2PlainWf k (lkSfV2TcX64PlainSccCert.fns_eq ▸ hk))
            (v3_env_le_unframe_frameRo ro hnoexPlain) f.name f.as f.rs xs m_mut Q
            (fun _ _ _ _ => False) (hL2PlainRef f hf xs m_mut Q _ (hnoexPlain _ _ _ _ _ _ _ hG))
            hdisj
          rwa [xpost_false_sep_eq ro.mem] at hfr
    exact h2ro.mono_bound (lkSfV2TcX64PlainSccCert.bound_le_max f.name)
      (by change 3932160 + 8 ≤ 2 ^ 64; omega)
  have hL2nb : ∀ f ∈ lkSfV2NbHelperMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 8192 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2NbHelperX64Cert v3Nb_fns_nodup
        hL2nbPlain hinf2nb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsCbCore)
        (fun p hp => by
          obtain ⟨hsrc, hfit⟩ := v3_hExt2nbMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb, _⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit)
        (v3_extEq (List.nodup_append.mp v3Ext2nb_nodup).1)
        (v3_extDisj v3Ext2nb_nodup) hf).2).mono_bound
      (lkSfV2NbHelperX64Cert.bound_le_max f.name) (by change 8192 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨_, hinfSync⟩ := v3_isInfixAt_sub lkSfV3SyncX64PlainCert_sub hinfPre12
  have hSync : ∀ f ∈ lkSfV2SyncMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 3936256 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2SyncX64PlainCert v3Sync_fns_nodup hSyncPlain
        hinfSync hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun hci => by cases hci)
        (fun p hp => by
          obtain ⟨hsrc, hfit⟩ := v3_hExtSyncMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL2 g hg).mono_bound hb hfit)
        (v3_extEq (List.nodup_append.mp v3ExtSync_nodup).1)
        (v3_extDisj v3ExtSync_nodup) hf).2).mono_bound
      (lkSfV2SyncX64PlainCert.bound_le_max f.name) (by change 3936256 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨_, hinfCbCore⟩ := v3_isInfixAt_sub lkSfV3CbCoreX64Cert_sub hinfPost68
  have hCbCore : ∀ f ∈ lkSfV2CbCoreMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 4000000 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2CbCoreX64Cert v3CbCore_fns_nodup hCbCorePlain
        hinfCbCore hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsCbCore)
        (fun p hp => by
          obtain ⟨hsrc, hfit⟩ := v3_hExtCbCoreMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩ |
            ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL2 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL2nb g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hSync g hg).mono_bound hb hfit)
        (v3_extEq (List.nodup_append.mp v3ExtCbCore_nodup).1)
        (v3_extDisj v3ExtCbCore_nodup) hf).2).mono_bound
      (lkSfV2CbCoreX64Cert.bound_le_max f.name) (by change 4000000 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨_, hinfAccelCb⟩ := v3_isInfixAt_sub lkSfV3AccelCbX64Cert_sub hinfPost68
  have hAcc : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2AccelCbX64Cert v3AccelCb_fns_nodup hAccelCbPlain
        hinfAccelCb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun hci => by cases hci)
        (fun p hp => by
          obtain ⟨⟨g, hg, hnm, ha, hr, hb⟩, hfit⟩ := v3_hExtAccelCbMem p hp
          rw [← hnm, ← ha, ← hr]
          exact targetNoPostPair_fnSpecRo_iff.mpr ((hCbCore g hg).mono_bound hb hfit))
        (v3_extEq (List.nodup_append.mp v3ExtAccelCb_nodup).1)
        (v3_extDisj v3ExtAccelCb_nodup) (List.Mem.head _)).2).mono_bound
      lkSfV2AccelCbX64_bound_le_ind1b (by change 4060000 + 8 ≤ 2 ^ 64; omega)
  exact ⟨hAcc, hcsCbCore⟩

section V3BudgetMultiBin8M

variable
  (img : RoCodeImage) (hbuilt : lkSfV3BudgetMultiBinX64Built img)
  (Γplain Γ : RoState → Env)
  (hnoexPlain : ∀ ro g as bs xs m Q X,
    Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
  (hnoex : ∀ ro g as bs xs m Q X,
    Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False))
  (hL1Plain : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL1bPlain : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL2PlainRef : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
  (hL2nbPlain : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro)
          (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
  (hSyncPlain : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hAccelCbPlain : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL1 : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hDecV3 : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3DecMod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
  (hL1b : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (lkSfV2AccelCodeSpec Γplain ro) f.body xs m P E)
  (hL2Ref : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m P E)
  (hL2nb : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro)
          (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
  (hAdPre12 : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3AdPre12Mod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hIndTcWrap : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3IndTcWrapMod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
  (hAdMid23 : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3AdMid23Mod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hIndEntry : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3IndEntryMod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
  (hGuardCb : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
    LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3GuardCbMod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
  (hpolyMulti : ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
    Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)

include hbuilt hnoexPlain hnoex hL1Plain hL1bPlain hL2PlainRef hL2nbPlain hSyncPlain
  hAccelCbPlain hL1 hDecV3 hL1b hL2Ref hL2nb hAdPre12 hIndTcWrap hAdMid23 hIndEntry
  hGuardCb hpolyMulti

/-- **Complete 2-Pass V3-Budget Multi-Binary `FnSpecGen` Realization (`≤ 8_388_608 =
maxNativeStack8M`, `<= std3`):** realizes ANY `f ∈ lkSfV3EntryAllMod.fns` (including
`lk_sf_v3b_check_single_file_std3_budget`) over ALL `6` verified 3-`ByteArray` solvers
(`1,494` total fns) on `x64RoHostOfBuild`! -/
theorem lkSfV3BudgetMultiBinX64_fnSpecGen_8M
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
      LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro)
            (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
    (hAdPost68 : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
      LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3AdPost68Mod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3BudgetMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hV3Entry : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
      LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3EntryAllMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3BudgetMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {f : Fn} (hf : f ∈ lkSfV3EntryAllMod.fns) :
    let h := x64RoHostOfBuild {} lkSfV3BudgetMultiBinRoExports lkSfV3BudgetMultiBinAllX64Code
      lkSfV3BudgetMultiBinRoDefs img hbuilt.1 baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    x64Target.Defined h f.name ∧
    x64Target.FnSpecGen h (some ro) (x64Target.mach.labelAddr h f.name)
      (Γ ro f.name f.as f.rs) (lkSfV3EntryX64Cert.bound f.name) 0 := by
  intro h ro
  have hbuildOk := x64_roHostBuildOk {} lkSfV3BudgetMultiBinRoExports
    lkSfV3BudgetMultiBinAllX64Code lkSfV3BudgetMultiBinRoDefs img hbuilt.1
    lkSfV3BudgetMultiBinAllX64Code_noBareRel
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  have ⟨hAddrs, hconf, _⟩ :=
    ro_v3BudgetMultiBin_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  let c0 : List x64Target.Directive := lkSfRtX64Cert.code
  let c1 : List x64Target.Directive := lkSfV3DecX64Cert.code
  let c2 : List x64Target.Directive := lkSfV2AccX64Cert.code
  let c3 : List x64Target.Directive := lkSfV2TcX64SccCert.code
  let c4 : List x64Target.Directive := lkSfV2NbHelperX64Cert.code
  let c5 : List x64Target.Directive := lkSfV3AdPre12X64Cert.code
  let c6 : List x64Target.Directive := lkSfV3IndTcWrapX64Cert.code
  let c7 : List x64Target.Directive := lkSfV3AdMid23X64Cert.code
  let c8 : List x64Target.Directive := lkSfV3IndEntryX64Cert.code
  let c9 : List x64Target.Directive := lkSfV3GuardCbX64Cert.code
  let c10 : List x64Target.Directive := lkSfV3AdPost68X64Cert.code
  let c11 : List x64Target.Directive := lkSfV3EntryX64Cert.code
  let c12 : List x64Target.Directive := NativeBvSolve.bvSolveNativeCert.code
  let c13 : List x64Target.Directive := lkSfV2MultiSolverTailCode
  have hprog14 : x64Target.mach.prog h =
      c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++
      tail := by
    rw [hprog]; dsimp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]
    rw [lkSfV3BudgetMultiBinAllX64Code_eq_certs]; rfl
  obtain ⟨⟨_, hinf1⟩, ⟨_, hinfDec⟩, ⟨_, hinf1b⟩, ⟨_, hinf2⟩, ⟨_, hinf2nb⟩, ⟨_, hinfPre12⟩,
    ⟨_, hinfIndTc⟩, ⟨_, hinfMid23⟩, ⟨_, hinfIndEnt⟩, ⟨_, hinfGuardCb⟩, ⟨_, hinfPost68⟩,
    ⟨_, hinfEntry⟩, ⟨_, hinfBv⟩, ⟨_, hinfTail⟩⟩ := v3_isInfixAt_14 hprog14
  -- Pass 1: realize `lk_sf_v2_accel_cb` (`≤ 4_060_000`) & 6-solver + CoreVM `CodeSpecOk` (`≤ 4096`)
  have ⟨hAcc, hcsCbCore⟩ := lkSfV3BudgetMultiBinX64_pass1_core
    (Ψjit := lkSfCoreVmCodeSpec Γplain) (hnoexPlain ro)
    (hL1Plain ro hconf hAddrs) (hL1bPlain ro hconf hAddrs) (hL2PlainRef ro hconf hAddrs)
    (hL2nbPlain ro hconf hAddrs) (hSyncPlain ro hconf hAddrs) (hCbCorePlain ro hconf hAddrs)
    (hAccelCbPlain ro hconf hAddrs) hpolyMulti
    (fun hca hcv => lkSf_csMv_of_singleton hca
      (hcv.mono_bound (by omega : 1024 ≤ 4096) (by change 4096 + 8 ≤ 2 ^ 64; omega)))
    hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf2nb hinfPre12 hinfPost68 hinfBv hinfTail
  -- Pass 2: chain all 12 kernel segments in topological order up to `lkSfV3EntryAllMod`!
  have hL1Spec : ∀ g ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 1280 0 := fun g hg =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v3Rt_fns_nodup (hL1 ro hconf hAddrs)
        hinf1 hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) hg).2
      ).mono_bound (lkSfRtX64Cert.bound_le_max g.name) (by change 1280 + 8 ≤ 2 ^ 64; omega)
  have hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1280 0 :=
    hL1Spec _ lk_sf_corevm_exec_cb_mem_rtLive
  have hDecSpec : ∀ g ∈ lkSfV3DecMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 2048 0 := fun g hg =>
    (v3_linkedCert_fnSpecRo lkSfV3DecX64Cert (hnoex ro) hinfDec hlblUniq v3Dec_acyc
      lkSfV3DecMod_fns_wf v3Dec_leg (hDecV3 ro hconf hAddrs)
      (fun p hp => by
        obtain ⟨⟨k, hk, hnm, ha, hr, hb⟩, hfitB⟩ := v3_hExtDecMem p hp
        obtain ⟨has, hrs, huniq⟩ := v3Dec_extLegalUniq p hp
        rw [← hnm, ← ha, ← hr]
        exact ⟨(hL1Spec k hk).mono_bound hb hfitB, ha ▸ has, hr ▸ hrs,
          fun e he heq => by have := huniq e he (hnm ▸ heq); exact ⟨ha ▸ this.1, hr ▸ this.2⟩⟩)
      ⟨v3_extEq (List.nodup_append.mp v3ExtDec_nodup).1, v3_extDisj v3ExtDec_nodup⟩ g hg
      ).mono_bound (lkSfV3DecX64Cert.bound_le_max g.name) (by change 2048 + 8 ≤ 2 ^ 64; omega)
  have hcs1b : x64Target.CodeSpecOk h ro (lkSfV2AccelCodeSpec Γplain ro) 4060000 0 := by
    intro p as bs xs m Q X ⟨hp, has, hbs, hG⟩; subst has; subst hbs
    exact v3_codeSpecOk_singleton hcaOk hAcc hp xs m Q X hG
  have hL1bExact : ∀ g ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV2AccX64Cert.bound g.name) 0 := fun g hg =>
    targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2AccX64Cert lkSfAccHookMod_fns_nodup
        (hL1b ro hconf hAddrs) hinf1b hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
        hroOk hcaOk (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcs1b)
        (fun p hp => by
          obtain ⟨⟨k, hk, hnm, ha, hr, hb⟩, hfitB⟩ := v3_hExt1bMem p hp; rw [← hnm, ← ha, ← hr]
          exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1Spec k hk).mono_bound hb hfitB))
        (v3_extEq (List.nodup_append.mp v3Ext1b_nodup).1) (v3_extDisj v3Ext1b_nodup) hg).2
  have hL1bSpec : ∀ g ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 4063232 0 := fun g hg =>
    (hL1bExact g hg).mono_bound (lkSfV2AccX64Cert.bound_le_max g.name)
      (by change 4063232 + 8 ≤ 2 ^ 64; omega)
  have hL2Wf := v3_tcWf (fun g hg => lkSfV2TcX64BudgetMod_fns_flat_eq ▸ hg)
  have hL2Leg := v3_tcLeg (fun g hg => lkSfV2TcX64BudgetMod_fns_flat_eq ▸ hg)
  have hL2Spec : ∀ g ∈ lkSfV2TcX64BudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8126464 0 := fun g hg => by
    have h2raw := (lkSfV2TcX64SccCert.fnSpec h (frameRoEnv ro (Γ ro)) _ hinf2 hlblUniq
      (List.nodup_append.mp v3L2AndExt_nodup).2.1
      (by
        rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]
        exact fun x hx hy => (List.nodup_append.mp v3L2AndExt_nodup).2.2 x hx x hy rfl)
      hL2Wf
      (fun p hp => by
        obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := v3_hExt2Mem p hp
        have hb : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
        exact targetNoPostPair_fnSpecGen_iff.mpr
          (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs
            (fnSpec_frameRoSpec_of_fnSpecRo hb)))
      (by
        have hnd : (lkSfV2TcX64ExtBounds.map (·.1.1)).Nodup := by
          rw [show lkSfV2TcX64ExtBounds.map (·.1.1) = lkSfV2TcX64ExtSigs.map Prod.fst by
            t_kernel_rfl]
          exact (List.nodup_append.mp v3L2AndExt_nodup).2.1
        exact v3_extEq hnd)
      (fun _ hx => nomatch hx) (Target.TablesOk_nil (targetNoPostPair x64Target) h) hg).2
    obtain ⟨has, hrs⟩ := hL2Leg g hg
    have h2ro : x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV2TcX64SccCert.bound g.name) 0 :=
      fnSpecRo_of_fnSpec_framed
        (fnSpec_of_legalEnv_onlyFn has hrs (targetNoPostPair_fnSpecGen_iff.mp h2raw))
        fun xs m_mut Q X hdisj hG => by
          have hfr := semChunksTables_frame_ro ro.mem lkSfV2TcX64SccCert.chunks lkSfV2TcX64ExtSigs
            (fun k hk => hL2Wf k (lkSfV2TcX64SccCert.fns_eq ▸ hk))
            (v3_env_le_unframe_frameRo ro (hnoex ro)) g.name g.as g.rs xs m_mut Q
            (fun _ _ _ _ => False)
            (hL2Ref ro hconf hAddrs g hg xs m_mut Q _ (hnoex ro _ _ _ _ _ _ _ hG)) hdisj
          rwa [xpost_false_sep_eq ro.mem] at hfr
    exact h2ro.mono_bound (lkSfV2TcX64SccCert.bound_le_max g.name)
      (by change 8126464 + 8 ≤ 2 ^ 64; omega)
  have hL2nbSpec : ∀ g ∈ lkSfV2NbHelperMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8192 0 := fun g hg =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2NbHelperX64Cert v3Nb_fns_nodup
        (hL2nb ro hconf hAddrs) hinf2nb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
        hroOk hcaOk (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsCbCore)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3_hExt2nbMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, _, hbd⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bExact k hk).mono_bound hbd hfitB)
        (v3_extEq (List.nodup_append.mp v3Ext2nb_nodup).1)
        (v3_extDisj v3Ext2nb_nodup) hg).2).mono_bound
      (lkSfV2NbHelperX64Cert.bound_le_max g.name) (by change 8192 + 8 ≤ 2 ^ 64; omega)
  have hPre12Spec : ∀ g ∈ lkSfV3AdPre12Mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        ((lookupFnBound v3Pre12BndsLit g.name).getD 0) 0 := fun g hg => by
    rw [← v3Pre12Bnds_eq, ← lkSfV3AdPre12X64Cert_bound_eq]
    exact targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3AdPre12X64Cert v3Pre12_fns_nodup
        (hAdPre12 ro hconf hAddrs) hinfPre12 hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
        hroOk hcaOk (fun _ => targetNoPostPair_codeSpecOk_iff.mpr (fun _ _ _ _ _ _ _ hF => hF.elim))
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3_hExtPre12Mem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB)
        (v3_extEq (List.nodup_append.mp v3ExtPre12_nodup).1)
        (v3_extDisj v3ExtPre12_nodup) hg).2
  have hIndTcSpec : ∀ g ∈ lkSfV3IndTcWrapMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV3IndTcWrapX64Cert.bound g.name) 0 :=
    v3_linkedCert_fnSpecRo lkSfV3IndTcWrapX64Cert (hnoex ro) hinfIndTc hlblUniq v3IndTcWrap_acyc
      lkSfV3IndTcWrapMod_fns_wf v3IndTcWrap_leg (hIndTcWrap ro hconf hAddrs)
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := v3_hExtIndTcWrapMem p hp
        obtain ⟨has, hrs, huniq⟩ := v3IndTcWrap_extLegalUniq p hp
        have hsp : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
        exact ⟨hsp, has, hrs, huniq⟩)
      ⟨v3_extEq (List.nodup_append.mp v3ExtIndTcWrap_nodup).1, v3_extDisj v3ExtIndTcWrap_nodup⟩
  have hMid23Spec : ∀ g ∈ lkSfV3AdMid23Mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        ((lookupFnBound v3Mid23BndsLit g.name).getD 0) 0 := fun g hg => by
    rw [← v3Mid23Bnds_eq, ← lkSfV3AdMid23X64Cert_bound_eq]
    exact targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3AdMid23X64Cert v3Mid23_fns_nodup
        (hAdMid23 ro hconf hAddrs) hinfMid23 hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
        hroOk hcaOk (fun _ => targetNoPostPair_codeSpecOk_iff.mpr (fun _ _ _ _ _ _ _ hF => hF.elim))
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3_hExtMid23Mem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hIndTcSpec k hk).mono_bound
              (Nat.le_trans (v3IndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB)
        (v3_extEq (List.nodup_append.mp v3ExtMid23_nodup).1)
        (v3_extDisj v3ExtMid23_nodup) hg).2
  have hIndEntrySpec : ∀ g ∈ lkSfV3IndEntryMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV3IndEntryX64Cert.bound g.name) 0 :=
    v3_linkedCert_fnSpecRo lkSfV3IndEntryX64Cert (hnoex ro) hinfIndEnt hlblUniq v3IndEntry_acyc
      lkSfV3IndEntryMod_fns_wf v3IndEntry_leg (hIndEntry ro hconf hAddrs)
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := v3_hExtIndEntryMem p hp
        obtain ⟨has, hrs, huniq⟩ := v3IndEntry_extLegalUniq p hp
        have hsp : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hIndTcSpec k hk).mono_bound
              (Nat.le_trans (v3IndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB
        exact ⟨hsp, has, hrs, huniq⟩)
      ⟨v3_extEq (List.nodup_append.mp v3ExtIndEntry_nodup).1, v3_extDisj v3ExtIndEntry_nodup⟩
  have hGuardCbSpec : ∀ g ∈ lkSfV3GuardCbMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV3GuardCbX64Cert.bound g.name) 0 :=
    v3_linkedCert_fnSpecRo lkSfV3GuardCbX64Cert (hnoex ro) hinfGuardCb hlblUniq v3GuardCb_acyc
      lkSfV3GuardCbMod_fns_wf v3GuardCb_leg (hGuardCb ro hconf hAddrs)
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := v3_hExtGuardCbMem p hp
        obtain ⟨has, hrs, huniq⟩ := v3GuardCb_extLegalUniq p hp
        have hsp : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB
        exact ⟨hsp, has, hrs, huniq⟩)
      ⟨v3_extEq (List.nodup_append.mp v3ExtGuardCb_nodup).1, v3_extDisj v3ExtGuardCb_nodup⟩
  -- Build unified `CodeSpecOk` covering ALL 12 callbacks (`7` V2 + `5` V3-budget) + 6 solvers!
  have hV2AdCbMem : ∀ g ∈ lkSfV2AdCbSrc_fns, g ∈ lkSfV3AdMid23Mod.fns := fun g hg =>
    v3_mid23_fns_decomp ▸ List.mem_append_right _ hg
  have hV2AddIndMem : lk_sf_v2_ad_add_inductive ∈ lkSfV3AdMid23Mod.fns := by
    rw [v3_mid23_fns_decomp]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hcsV3Ad : x64Target.CodeSpecOk h ro
      (lkSfV3BudgetMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro) 8257536 0 :=
    v3_codeSpecOk_ad hcaOk
      (fun g hg => by
        have hspec := hMid23Spec g (hV2AdCbMem g hg)
        rw [← v3Mid23Bnds_eq, ← lkSfV3AdMid23X64Cert_bound_eq] at hspec
        exact hspec.mono_bound (lkSfV3AdMid23_adCb_bounds g hg)
          (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      (by
        have hspec := hMid23Spec lk_sf_v2_ad_add_inductive hV2AddIndMem
        rw [← v3Mid23Bnds_eq, ← lkSfV3AdMid23X64Cert_bound_eq] at hspec
        exact hspec.mono_bound lkSfV3AdMid23_addInd_bound_le
          (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      (fun g hg => (hGuardCbSpec g (List.mem_append_right _ hg)).mono_bound
        (lkSfV3AdCb_bound_le g hg) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      ((hIndEntrySpec lk_sf_v3_add_inductive_budget (List.Mem.head _)).mono_bound
        lkSfV3IndEntry_bound_le (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      (hAcc.mono_bound (by omega : 4060000 ≤ 8257536) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      (hCoreVm.mono_bound (by omega : 1280 ≤ 8257536) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      hcsCbCore
  have hPost68Spec : ∀ g ∈ lkSfV3AdPost68Mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        ((lookupFnBound v3Post68BndsLit g.name).getD 0) 0 := fun g hg => by
    rw [← v3Post68Bnds_eq, ← lkSfV3AdPost68X64Cert_bound_eq]
    exact targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3AdPost68X64Cert v3Post68_fns_nodup
        (hAdPost68 ro hconf hAddrs) hinfPost68 hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
        hroOk hcaOk (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsV3Ad)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3_hExtPost68Mem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hIndTcSpec k hk).mono_bound
              (Nat.le_trans (v3IndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB)
        (v3_extEq (List.nodup_append.mp v3ExtPost68_nodup).1)
        (v3_extDisj v3ExtPost68_nodup) hg).2
  have hRes := directCertGen_fnSpecGen_of_fnsOk lkSfV3EntryX64Cert v3Entry_fns_nodup
      (hV3Entry ro hconf hAddrs) hinfEntry hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
      hroOk hcaOk (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsV3Ad)
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := v3_hExtEntryMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
        rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
        · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hDecSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
        · rw [← hnm, ← ha, ← hr]
          exact (hIndTcSpec k hk).mono_bound
            (Nat.le_trans (v3IndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB
        · rw [← hnm, ← ha, ← hr]
          exact (hIndEntrySpec k hk).mono_bound
            (Nat.le_trans (lkSfV3IndEntryX64Cert.bound_le_max k.name) hb) hfitB
        · rw [← hnm, ← ha, ← hr]
          exact (hGuardCbSpec k hk).mono_bound
            (Nat.le_trans (v3GuardCb_bound_le_lit k hk) (hnm ▸ hb)) hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hPost68Spec k hk).mono_bound (hnm ▸ hb) hfitB)
      (v3_extEq (List.nodup_append.mp v3ExtEntry_nodup).1)
      (v3_extDisj v3ExtEntry_nodup) hf
  exact ⟨hRes.1, targetNoPostPair_fnSpecGen_iff.mp hRes.2⟩

/-- **Master End-to-End 2-Pass `Amd64.Native.byteSemRoRel8M` Realization (`1,494` fns,
`KernelV3Budget` + ALL `6` verified 3-`ByteArray` solvers, `0` `CodeSpecOk` hypotheses,
`<= std3`)!** -/
theorem lkSfV3BudgetMultiBinX64_spec_byteSemRoRel8M
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
      LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro)
            (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
    (hAdPost68 : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
      LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3AdPost68Mod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3BudgetMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hV3Entry : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
      LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3EntryAllMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3BudgetMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfV3BudgetMultiBinRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfV3EntryAllMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfV3BudgetMultiBinMod ro →
      LkSfV3BudgetMultiBinCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Γ ro fn (nativeSig abi.args.toList) [i64]
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel8M dom fn abi post := by
  let hsp := assembleX64RoCodeImage_spec {} lkSfV3BudgetMultiBinRoExports
    lkSfV3BudgetMultiBinAllX64Code lkSfV3BudgetMultiBinRoDefs img hbuilt.1
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, _⟩
  have hok := RoImageOk.of_nxValid hbuilt.2.2.1
  refine spec_byteSemRoRel8M_of_fnSpecGen (nX := 0) (roDirs := hsp.choose)
    (hostOf := x64RoHostOfBuild {} lkSfV3BudgetMultiBinRoExports lkSfV3BudgetMultiBinAllX64Code
      lkSfV3BudgetMultiBinRoDefs img hbuilt.1)
    harch hcr hrt hsz63 (lkSfV3EntryX64Cert.bound_le_max fn) hsw
    lkSfV3BudgetMultiBinAllX64Code_noBareRel hdo (fun ins hdom =>
      x64_conformingCallRoRel8M_of_dom hcr hrt hsz63 (hok.entry_ok fn hfn) (Nat.le_refl _)
        ins (hdomArena ins hdom))
    fun baseAddr halign hfit => ?_
  obtain ⟨hprog, _, hcodeEnd, hload, _⟩ :=
    x64RoHostOfBuild_loaded {} lkSfV3BudgetMultiBinRoExports lkSfV3BudgetMultiBinAllX64Code
      lkSfV3BudgetMultiBinRoDefs img hbuilt.1 baseAddr hfit
  have ⟨hAddrs, hconf, _⟩ :=
    ro_v3BudgetMultiBin_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  exact ⟨hprog, hcodeEnd, hload, _,
    (lkSfV3BudgetMultiBinX64_fnSpecGen_8M img hbuilt Γplain Γ hnoexPlain hnoex hL1Plain hL1bPlain
      hL2PlainRef hL2nbPlain hSyncPlain hAccelCbPlain hL1 hDecV3 hL1b hL2Ref hL2nb hAdPre12
      hIndTcWrap hAdMid23 hIndEntry hGuardCb hpolyMulti hCbCorePlain hAdPost68 hV3Entry
      baseAddr halign hfit hmemFn).2,
    fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj =>
      hbodySpec _ hconf hAddrs ins hdom inB scrB hin hscr hnwi hnws m hm hdisj⟩

end V3BudgetMultiBin8M

end

/-! ## 7. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 lkSfV3NewFnAddrSyms
#assert_std3 lkSfV3BudgetAllFnAddrSyms
#assert_std3 lkSfV3BudgetMultiBinRoExports
#assert_std3 lkSfV3BudgetMultiBinRoExports_nodup
#assert_std3 lkSfV3BudgetAllFnAddrSyms_sub_roExports
#assert_std3 lkSfV3BudgetExtraCodeSyms_sub_roExports
#assert_std3 LkSfV3BudgetMultiBinCodeAddrsNonNull
#assert_std3 lkSfV3BudgetMultiBinRoDefs
#assert_std3 lkSfV3BudgetMultiBinMod
#assert_std3 lkSfV3BudgetMultiBinAllFns
#assert_std3 lkSfV3BudgetMultiBinAllX64Code
#assert_std3 lkSfV3BudgetMultiBinAllX64Code_eq_certs
#assert_std3 lkSfV3BudgetMultiBinX64Built
#assert_std3 lkSfV3BudgetMultiBinAllX64_namesNodup
#assert_std3 lkSfV3BudgetMultiBinAllX64_total_fns
#assert_std3 lkSfV3BudgetMultiBinAllX64Code_abiClean
#assert_std3 lkSfV3BudgetMultiBinAllX64Code_noBareRel
#assert_std3 ro_v3BudgetMultiBin_codeAddrs_and_rodata_of_built
#assert_std3 lkSfV3BudgetMultiBinAdCodeSpec
#assert_std3 lkSfV3BudgetMultiBinX64_fnSpecGen_8M
#assert_std3 lkSfV3BudgetMultiBinX64_spec_byteSemRoRel8M

end LeanQbeTest.T.Lk4fSfV3BudgetX64Emit
