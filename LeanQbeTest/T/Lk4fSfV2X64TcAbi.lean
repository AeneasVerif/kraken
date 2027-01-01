/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCec.Check0
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Check0
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSfV2X64TcPlan
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Native.AbiClean
meta import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Isolated `abiClean` & `noBareRel` Proofs for V2 `Rt`, `Acc`, `Tc`, & `BvSolve`
(`Lk4fSfV2X64TcAbi`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`:
- Proves chunked `abiClean` on `lkSfRtX64AllCode` (`592` fns), `lkSfAccX64AllCode` (`13` fns),
  and `lkSfV2TcX64AllCode` (`136` fns).
- Chains the ALREADY-verified `NativeCec.{abiClean,noBareRel}_ds0..51` +
  `NativeBvSolve.{abiClean,noBareRel}_ds52..53` into `lkSfV2BvSolveFlatCode_{abiClean,noBareRel}`
  with ZERO re-evaluation of Kissat/Bitblast directives!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64TcAbi

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSfV2X64TcPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64TcAbi"

public section

/-- Flattened `483`-fn x86-64 directive stream for `bvSolveNativeCert.code` (`54` shards). -/
@[expose] noncomputable def lkSfV2BvSolveFlatCode : List x64Target.Directive :=
  [ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4, NativeCec.ds5
  , NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9, NativeCec.ds10, NativeCec.ds11
  , NativeCec.ds12, NativeCec.ds13, NativeCec.ds14, NativeCec.ds15, NativeCec.ds16
  , NativeCec.ds17, NativeCec.ds18, NativeCec.ds19, NativeCec.ds20, NativeCec.ds21
  , NativeCec.ds22, NativeCec.ds23, NativeCec.ds24, NativeCec.ds25, NativeCec.ds26
  , NativeCec.ds27, NativeCec.ds28, NativeCec.ds29, NativeCec.ds30, NativeCec.ds31
  , NativeCec.ds32, NativeCec.ds33, NativeCec.ds34, NativeCec.ds35, NativeCec.ds36
  , NativeCec.ds37, NativeCec.ds38, NativeCec.ds39, NativeCec.ds40, NativeCec.ds41
  , NativeCec.ds42, NativeCec.ds43, NativeCec.ds44, NativeCec.ds45, NativeCec.ds46
  , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, NativeCec.ds50, NativeCec.ds51
  , NativeBvSolve.ds52, NativeBvSolve.ds53 ].flatten

private theorem v2_abiClean_nil : abiClean ([] : Kraken.X64.Program) = true := rfl

private theorem v2_abiClean_append (a b : Kraken.X64.Program)
    (ha : abiClean a = true) (hb : abiClean b = true) :
    abiClean (a ++ b) = true := by
  rw [abiClean_append, ha, hb]; rfl

private theorem v2_noBareRel_nil : noBareRelLabelProg ([] : Kraken.X64.Program) = true := rfl

private theorem v2_noBareRel_append (a b : Kraken.X64.Program)
    (ha : noBareRelLabelProg a = true) (hb : noBareRelLabelProg b = true) :
    noBareRelLabelProg (a ++ b) = true := by
  rw [noBareRelLabelProg_append, ha, hb]; rfl

theorem lkSfV2AccX64AllCode_abiClean : abiClean lkSfAccX64AllCode = true := by
  t_kernel_rfl

run_cmd do
  let ns ← Lean.getCurrNamespace
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let abiC := Lean.mkConst ``abiClean
  let abiAppC := Lean.mkConst ``v2_abiClean_append
  let abiNilC := Lean.mkConst ``v2_abiClean_nil
  let nbC := Lean.mkConst ``noBareRelLabelProg
  let nbAppC := Lean.mkConst ``v2_noBareRel_append
  let nbNilC := Lean.mkConst ``v2_noBareRel_nil
  let emitRtAbi : Lean.CoreM Unit := do
    let planNs := `LeanQbeTest.T.Lk4fSingleFileX64RtPlan
    let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfRtX64Isa)
    let nG := lkSfRtX64PlanGroups.length
    let mut gCs : Array Lean.Expr := #[]
    let mut gPs : Array Lean.Name := #[]
    for gIdx in [:nG] do
      let gc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfRtX64_g{gIdx}_code")
      let hNm := ns ++ Lean.Name.mkSimple s!"v2Rt_g{gIdx}_abiClean"
      addKernelEqThm hNm boolTy (Lean.mkApp abiC gc) trueE .zero
      gCs := gCs.push gc
      gPs := gPs.push hNm
    let mut accC := gCs[nG - 1]!
    let mut accP := Lean.mkConst gPs[nG - 1]!
    for revI in [1:nG] do
      let gIdx := nG - 1 - revI
      let gc := gCs[gIdx]!
      accP := Lean.mkAppN abiAppC #[gc, accC, Lean.mkConst gPs[gIdx]!, accP]
      accC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy gc accC
    let allE := Lean.mkConst (planNs ++ `lkSfRtX64AllCode)
    addCertThm (ns ++ `lkSfV2RtX64AllCode_abiClean)
      (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp abiC allE) trueE) accP
  let emitTcAbi : Lean.CoreM Unit := do
    let planNs := `LeanQbeTest.T.Lk4fSfV2X64TcPlan
    let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfV2TcX64Isa)
    let nilDir := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
    let mut flatIdx : Nat := 0
    let mut ci : Nat := 0
    let mut chunkCodes : Array Lean.Expr := #[]
    let mut chunkPfs : Array Lean.Expr := #[]
    for (isAcyc, nLeaves) in lkSfV2TcX64PlanMeta do
      if isAcyc then
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let fc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{fi}_code")
        let hNm := ns ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{fi}_abiClean"
        addKernelEqThm hNm boolTy (Lean.mkApp abiC fc) trueE .zero
        chunkCodes := chunkCodes.push fc
        chunkPfs := chunkPfs.push (Lean.mkConst hNm)
      else
        let mut subCodes : Array Lean.Expr := #[]
        let mut subPfs : Array Lean.Expr := #[]
        for _ in [:nLeaves] do
          let fi := flatIdx
          flatIdx := flatIdx + 1
          let fc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{fi}_code")
          let hNm := ns ++ Lean.Name.mkSimple s!"lkSfV2TcX64_f{fi}_abiClean"
          addKernelEqThm hNm boolTy (Lean.mkApp abiC fc) trueE .zero
          subCodes := subCodes.push fc
          subPfs := subPfs.push (Lean.mkConst hNm)
        let mut accCode := nilDir
        let mut accPf := abiNilC
        for revI in [:subCodes.size] do
          let idx := subCodes.size - 1 - revI
          let fc := subCodes[idx]!
          accPf := Lean.mkAppN abiAppC #[fc, accCode, subPfs[idx]!, accPf]
          accCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy fc accCode
        let cc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfV2TcX64_c{ci}_code")
        let cNm := ns ++ Lean.Name.mkSimple s!"lkSfV2TcX64_c{ci}_abiClean"
        addCertThm cNm
          (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp abiC cc) trueE) accPf
        chunkCodes := chunkCodes.push cc
        chunkPfs := chunkPfs.push (Lean.mkConst cNm)
      ci := ci + 1
    let mut allAcc := nilDir
    let mut allPf := abiNilC
    for revI in [:chunkCodes.size] do
      let idx := chunkCodes.size - 1 - revI
      let cc := chunkCodes[idx]!
      allPf := Lean.mkAppN abiAppC #[cc, allAcc, chunkPfs[idx]!, allPf]
      allAcc := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cc allAcc
    let allCodeE := Lean.mkConst (planNs ++ `lkSfV2TcX64AllCode)
    addCertThm (ns ++ `lkSfV2TcX64AllCode_abiClean)
      (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp abiC allCodeE) trueE) allPf
  let chainBvProp (predC appC nilC : Lean.Expr) (pfx suf : String) : Lean.CoreM Unit := do
    let dirTy := Lean.mkConst ``Kraken.X64.Directive
    let nilDir := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
    let mut dsEs : Array Lean.Expr := #[]
    let mut dsPs : Array Lean.Expr := #[]
    for i in [:54] do
      let modNs :=
        if i < 52 then `LeanQbe.T.Amd64.Examples.NativeCec
        else `LeanQbe.T.Amd64.Examples.NativeBvSolve
      dsEs := dsEs.push (Lean.mkConst (modNs ++ Lean.Name.mkSimple s!"ds{i}"))
      dsPs := dsPs.push (Lean.mkConst (modNs ++ Lean.Name.mkSimple s!"{pfx}_ds{i}"))
    let mut accC := nilDir
    let mut accP := nilC
    for revI in [:dsEs.size] do
      let idx := dsEs.size - 1 - revI
      let dc := dsEs[idx]!
      accP := Lean.mkAppN appC #[dc, accC, dsPs[idx]!, accP]
      accC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy dc accC
    let allE := Lean.mkConst (ns ++ `lkSfV2BvSolveFlatCode)
    addCertThm (ns ++ Lean.Name.mkSimple s!"lkSfV2BvSolveFlatCode_{suf}")
      (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp predC allE) trueE) accP
  Lean.Elab.Command.liftCoreM do
    emitRtAbi
    emitTcAbi
    chainBvProp abiC abiAppC abiNilC "abiClean" "abiClean"
    chainBvProp nbC nbAppC nbNilC "noBareRel" "noBareRel"

end

#assert_std3 lkSfV2BvSolveFlatCode
#assert_std3 lkSfV2AccX64AllCode_abiClean
#assert_std3 lkSfV2RtX64AllCode_abiClean
#assert_std3 lkSfV2TcX64AllCode_abiClean
#assert_std3 lkSfV2BvSolveFlatCode_abiClean
#assert_std3 lkSfV2BvSolveFlatCode_noBareRel

end LeanQbeTest.T.Lk4fSfV2X64TcAbi
