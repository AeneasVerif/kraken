/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
public meta import Lean
public meta import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
public meta import LeanQbeTest.T.Lk3aTypeCheckerStaged
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 Pre-Pass `pc5a` Helper for `fi = 90` (`lean__tc_is_unit_like`)

Proves `pathCondOptFlat` on `m4` (`lkTcArm64_f90_hpc5a`) in an isolated module so
`Lk3aTypeCheckerArm64S10` completes well within bounded wall-clock time (`< 300s`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S10a

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
open LeanQbeTest.T.Lk3aTypeCheckerStaged

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3aTypeCheckerArm64S10a"

public section

run_cmd do
  let ns ← Lean.getCurrNamespace
  let sccs := sccOrder lkTcEngineSccMod.fns
  let mut flatIdx : Nat := 0
  let mut target? : Option TFlatFn := none
  for scc in sccs do
    for f in scc do
      if flatIdx == 90 then
        target? := some ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
      flatIdx := flatIdx + 1
  let some tf := target? | throwError "Lk3aTypeCheckerArm64S10a: missing fi=90"
  Lean.Elab.Command.withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false }) do
  Lean.Elab.Command.liftCoreM <| Lean.withOptions (fun o => Lean.Elab.async.set o false) do
    let ef := earlyOptFlat tf
    let lAs := armLegalTarget.legalSig ef.as
    let lRs := armLegalTarget.legalSig ef.rs
    let lAsE := InlineMeta.listTyToExpr lAs
    let lRsE := InlineMeta.listTyToExpr lRs
    let tfMidTy := Lean.mkApp (Lean.mkConst ``TFlat) lRsE
    let m0 := legalFlatTables armLegalTarget (as := ef.as) ef.body
    let m1 := OptFlatValue.copyFlat lAs (OptFlatMem.divConstFlat lAs
      (OptFlatValue.canonFlat lAs (OptFlatValue.foldFlat lAs m0)))
    let m2 := OptFlatValue.foldFlat lAs (OptFlatMem.assumeBitsFlat lAs
      (OptFlatValue.gvnFlat lAs (stagedMemLoadGather lAs m1)))
    let m3a := OptFlatValue.foldFlat lAs (OptFlatCfg.deadLoadElimFlat lAs (assumeElimFlat
      (simplifyGroupFastFlat lAs (OptFlatCfg.ifOptFlat true lAs m2))))
    let m3 := OptFlatValue.gvnFlat lAs
      (addrRangeOptFlatWith armLegalTarget.foldAddrDisp lAs (stagedCopyWiden armLegalTarget m3a))
    let m4 := stagedLoopRot lAs (dcePFlatCfg OptConfig.o2 lAs (stagedLicm lAs m3))
    let m4Nm := ns ++ `lkTcArm64_f90_m4
    addCertDef m4Nm tfMidTy (InlineMeta.tflatToExpr lRs m4) false
    let m4C := Lean.mkConst m4Nm
    let (m5aPrivC, hPcPriv, m5a) ←
      emitTcPathCondTree (ns ++ `f90pc5a) lAs lAsE lRsE tfMidTy m4C m4
    let m5aNm := ns ++ `lkTcArm64_f90_m5a
    addCertDef m5aNm tfMidTy (InlineMeta.tflatToExpr lRs m5a) false
    let m5aC := Lean.mkConst m5aNm
    let hEqOut ← addTcPrivEq (ns ++ `f90pc5a_out) tfMidTy m5aPrivC m5aC
    let hPcPf := Lean.mkApp6 (Lean.mkConst ``Eq.trans [.one]) tfMidTy
      (Lean.mkApp3 (Lean.mkConst ``pathCondOptFlat) lAsE lRsE m4C) m5aPrivC m5aC
      (Lean.mkConst hPcPriv) (Lean.mkConst hEqOut)
    addCertThm (ns ++ `lkTcArm64_f90_hpc5a)
      (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) tfMidTy
        (Lean.mkApp3 (Lean.mkConst ``pathCondOptFlat) lAsE lRsE m4C) m5aC) hPcPf

end

end LeanQbeTest.T.Lk3aTypeCheckerArm64S10a
