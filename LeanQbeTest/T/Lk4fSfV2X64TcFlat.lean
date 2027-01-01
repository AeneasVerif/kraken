/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64TcPlan
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 8 MiB Layer 2 (`Tc`) Reification & `noBareRel` Bridge (`Lk4fSfV2X64TcFlat`)

Isolated kernel check (`<= 14 GB` RSS, `<= std3`, `checkEnvNoArm`) proving:
1. `lkSfV2TcX64FlatFns = (sccOrder lkSfTcEngine_fns).flatten.map reifyFn`
2. `lkSfV2TcX64BudgetMod.toModule.fns = (sccOrder lkSfTcEngine_fns).flatten`
3. `lkSfV2TcX64PlainBudgetMod.toModule.fns = (sccOrder lkSfTcEngine_fns).flatten`
4. Per-function chunked `lkSfV2TcX64AllCode_noBareRel` (`noBareRelLabelProg lkSfV2TcX64AllCode`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64TcFlat

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64TcFlat"

public section

theorem lkSfV2TcX64FlatFns_eq :
    lkSfV2TcX64FlatFns = (sccOrder lkSfTcEngine_fns).flatten.map reifyFn := by
  t_kernel_rfl

/-- Exact Pass-2 Layer 2 source-to-`BudgetMod` equality (`<= std3`): connects
`lkSfV2TcX64BudgetMod` directly to the Tarjan-SCC-ordered real Lean 4.38.0 `lkSfTcEngine_fns`. -/
theorem lkSfV2TcX64BudgetMod_fns_scc_eq :
    lkSfV2TcX64BudgetMod.toModule.fns = (sccOrder lkSfTcEngine_fns).flatten :=
  lkSfV2TcX64BudgetMod_fns_flat_eq.trans
    (map_toFn_eq_of_reify_eq
      (fun _ hf => lkSfTcEngine_fns_wf _ (mem_of_mem_flatten_sccOrder_sf hf))
      lkSfV2TcX64FlatFns_eq)

/-- Exact Pass-1 Plain Layer 2 source-to-`BudgetMod` equality (`<= std3`). -/
theorem lkSfV2TcX64PlainBudgetMod_fns_scc_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns = (sccOrder lkSfTcEngine_fns).flatten :=
  lkSfV2TcX64PlainBudgetMod_fns_flat_eq.trans
    (map_toFn_eq_of_reify_eq
      (fun _ hf => lkSfTcEngine_fns_wf _ (mem_of_mem_flatten_sccOrder_sf hf))
      lkSfV2TcX64FlatFns_eq)

theorem lkSfV2TcX64_noBareRel_append (a b : Kraken.X64.Program)
    (ha : Amd64.Native.noBareRelLabelProg a = true)
    (hb : Amd64.Native.noBareRelLabelProg b = true) :
    Amd64.Native.noBareRelLabelProg (a ++ b) = true := by
  rw [Amd64.Native.noBareRelLabelProg_append, ha, hb]; rfl

theorem lkSfV2TcX64_noBareRel_nil :
    Amd64.Native.noBareRelLabelProg [] = true := rfl

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk4fSfV2X64TcPlan
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfV2TcX64Isa)
  let nilDir := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let noBareC := Lean.mkConst ``Amd64.Native.noBareRelLabelProg
  let appThmC := Lean.mkConst ``lkSfV2TcX64_noBareRel_append
  let nilThmC := Lean.mkConst ``lkSfV2TcX64_noBareRel_nil
  Lean.Elab.Command.liftCoreM do
    let mut flatIdx : Nat := 0
    let mut ci : Nat := 0
    let mut chunkCodes : Array Lean.Expr := #[]
    let mut chunkPfs : Array Lean.Expr := #[]
    for (isAcyc, nLeaves) in lkSfV2TcX64PlanMeta do
      if isAcyc then
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let fc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{fi}_code")
        let hNm := ns ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{fi}_noBareRel"
        addKernelEqThm hNm boolTy (Lean.mkApp noBareC fc) trueE .zero
        chunkCodes := chunkCodes.push fc
        chunkPfs := chunkPfs.push (Lean.mkConst hNm)
      else
        let mut subCodes : Array Lean.Expr := #[]
        let mut subPfs : Array Lean.Expr := #[]
        for _ in [:nLeaves] do
          let fi := flatIdx
          flatIdx := flatIdx + 1
          let fc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{fi}_code")
          let hNm := ns ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{fi}_noBareRel"
          addKernelEqThm hNm boolTy (Lean.mkApp noBareC fc) trueE .zero
          subCodes := subCodes.push fc
          subPfs := subPfs.push (Lean.mkConst hNm)
        let mut accCode := nilDir
        let mut accPf := nilThmC
        for revI in [:subCodes.size] do
          let idx := subCodes.size - 1 - revI
          let fc := subCodes[idx]!
          let fPf := subPfs[idx]!
          accPf := Lean.mkAppN appThmC #[fc, accCode, fPf, accPf]
          accCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy fc accCode
        let cc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2TcX64_c{ci}_code")
        let cNm := ns ++ Lean.Name.mkSimple s!"lkSfV2TcX64_c{ci}_noBareRel"
        let cTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp noBareC cc) trueE
        addCertThm cNm cTy accPf
        chunkCodes := chunkCodes.push cc
        chunkPfs := chunkPfs.push (Lean.mkConst cNm)
      ci := ci + 1
    let mut allAcc := nilDir
    let mut allPf := nilThmC
    for revI in [:chunkCodes.size] do
      let idx := chunkCodes.size - 1 - revI
      let cc := chunkCodes[idx]!
      let cPf := chunkPfs[idx]!
      allPf := Lean.mkAppN appThmC #[cc, allAcc, cPf, allPf]
      allAcc := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cc allAcc
    let allCodeE := Lean.mkConst (planNs ++ `lkSfV2TcX64AllCode)
    let allTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy
      (Lean.mkApp noBareC allCodeE) trueE
    addCertThm (ns ++ `lkSfV2TcX64AllCode_noBareRel) allTy allPf

end

#assert_std3 lkSfV2TcX64FlatFns_eq
#assert_std3 lkSfV2TcX64BudgetMod_fns_scc_eq
#assert_std3 lkSfV2TcX64PlainBudgetMod_fns_scc_eq
#assert_std3 lkSfV2TcX64_noBareRel_append
#assert_std3 lkSfV2TcX64_noBareRel_nil
#assert_std3 lkSfV2TcX64AllCode_noBareRel

end LeanQbeTest.T.Lk4fSfV2X64TcFlat
