/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
public import LeanQbe.T.Arm64.Native.ByteSemRo
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk4fSingleFileCommon
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 2 (`Tc`) Reification & `noLitAddrProgRo` Bridge

Isolated kernel check (`<= 16 GB` RSS, `<= std3`) proving
`lkSfTcArm64FlatFns = (sccOrder lkSfTcEngine_fns).flatten.map reifyFn`,
`lkSfTcArm64BudgetMod.toModule.fns = (sccOrder lkSfTcEngine_fns).flatten`, and chunked
`Arm64.Native.noLitAddrProgRo lkSfTcArm64AllCode = true`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64TcFlat

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64TcFlat"

public section

theorem lkSfTcArm64FlatFns_eq :
    lkSfTcArm64FlatFns = (sccOrder lkSfTcEngine_fns).flatten.map reifyFn := by
  t_kernel_rfl

/-- Exact Layer 2 source-to-`BudgetMod` equality (`<= std3`): connects `lkSfTcArm64BudgetMod`
directly to the Tarjan-SCC-ordered real Lean 4.38.0 `lkSfTcEngine_fns` source functions. -/
theorem lkSfTcArm64BudgetMod_fns_scc_eq :
    lkSfTcArm64BudgetMod.toModule.fns = (sccOrder lkSfTcEngine_fns).flatten :=
  lkSfTcArm64BudgetMod_fns_flat_eq.trans
    (map_toFn_eq_of_reify_eq
      (fun _ hf => lkSfTcEngine_fns_wf _ (mem_of_mem_flatten_sccOrder_sf hf))
      lkSfTcArm64FlatFns_eq)

/-- Exact Pass-1 Plain Layer 2 source-to-`BudgetMod` equality (`<= std3`). -/
theorem lkSfTcArm64PlainBudgetMod_fns_scc_eq :
    lkSfTcArm64PlainBudgetMod.toModule.fns = (sccOrder lkSfTcEngine_fns).flatten :=
  lkSfTcArm64PlainBudgetMod_fns_flat_eq.trans
    (map_toFn_eq_of_reify_eq
      (fun _ hf => lkSfTcEngine_fns_wf _ (mem_of_mem_flatten_sccOrder_sf hf))
      lkSfTcArm64FlatFns_eq)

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
  let planNs := `LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
  let pfx := "lkSfTcArm64"
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfTcArm64Isa)
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let noLitC := Lean.mkConst ``LeanQbe.T.Arm64.Native.noLitAddrProgRo
  let appThm := Lean.mkConst ``noLitAddrProgRo_append_true
  let nilThm := Lean.mkConst ``noLitAddrProgRo_nil
  let nilCode := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  Lean.Elab.Command.liftCoreM do
    let env ← Lean.getEnv
    let mut flatIdx : Nat := 0
    let mut ci : Nat := 0
    let mut chunkItems : Array (Lean.Expr × Lean.Expr) := #[]
    for (isAcyc, nLeaves) in lkSfTcArm64PlanMeta do
      let mut subItems : Array (Lean.Expr × Lean.Expr) := #[]
      for _ in [:nLeaves] do
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let fCodeNm := planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_code"
        let fThmNm ←
          if !env.contains (fCodeNm ++ `p0) then
            let nm := Lean.mkPrivateName env (ns ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_noLit")
            addKernelEqThm nm boolTy (Lean.mkApp noLitC (Lean.mkConst fCodeNm)) trueE .zero
            pure nm
          else
            let mut parts : Array (Lean.Expr × Lean.Expr) := #[]
            let mut pi : Nat := 0
            while env.contains (fCodeNm ++ Lean.Name.mkSimple s!"p{pi}") do
              let pNm := fCodeNm ++ Lean.Name.mkSimple s!"p{pi}"
              let pThm := Lean.mkPrivateName env
                (ns ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_p{pi}_noLit")
              addKernelEqThm pThm boolTy (Lean.mkApp noLitC (Lean.mkConst pNm)) trueE .zero
              parts := parts.push (Lean.mkConst pNm, Lean.mkConst pThm)
              pi := pi + 1
            let nP := parts.size
            let mut (pCurC, pCurP) := parts[nP - 1]!
            for revP in [1:nP] do
              let (pC, pP) := parts[nP - 1 - revP]!
              pCurP := Lean.mkApp4 appThm pC pCurC pP pCurP
              pCurC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy pC pCurC
            let nm := Lean.mkPrivateName env (ns ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_noLit")
            let ty := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy
              (Lean.mkApp noLitC (Lean.mkConst fCodeNm)) trueE
            addCertThm nm ty pCurP
            pure nm
        subItems := subItems.push (Lean.mkConst fCodeNm, Lean.mkConst fThmNm)
      if isAcyc then
        chunkItems := chunkItems ++ subItems
      else
        let mut cCode := nilCode
        let mut cPrf := nilThm
        for revI in [:subItems.size] do
          let (fcE, fpE) := subItems[subItems.size - 1 - revI]!
          cPrf := Lean.mkApp4 appThm fcE cCode fpE cPrf
          cCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy fcE cCode
        let cCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_code")
        let cThmNm := Lean.mkPrivateName env (ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_noLit")
        let cTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp noLitC cCodeE) trueE
        addCertThm cThmNm cTy cPrf
        chunkItems := chunkItems.push (cCodeE, Lean.mkConst cThmNm)
      ci := ci + 1
    let mut allCode := nilCode
    let mut allPrf := nilThm
    for revI in [:chunkItems.size] do
      let (ccE, cpE) := chunkItems[chunkItems.size - 1 - revI]!
      allPrf := Lean.mkApp4 appThm ccE allCode cpE allPrf
      allCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy ccE allCode
    let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllCode")
    let allTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp noLitC allCodeE) trueE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}AllCode_noLit") allTy allPrf

end

end LeanQbeTest.T.Lk4fSingleFileArm64TcFlat
