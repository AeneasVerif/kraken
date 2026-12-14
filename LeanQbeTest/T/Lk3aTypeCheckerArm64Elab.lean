/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
public import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
public import LeanQbe.T.Spill
public import LeanQbe.T.Arm64.Targ
meta import Lean
meta import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
meta import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 Staged Shard Emitter (`Lk3aTypeCheckerArm64Elab`)

Strictly AArch64 isolated (`0` X64/`Amd64` imports) shard emitter using
`Lk3aTypeCheckerStagedElab.{tcShardOf, emitTcEarlyOpt, emitTcPathCondTree}` and `lkTcArm64Isa`
(`postPair? := none`, zero-cost `hpost := Eq.refl`) across balanced shards `S0..S11`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64Elab

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
open LeanQbeTest.T.Lk3aTypeCheckerStagedElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3aTypeCheckerArm64Elab"

public section

meta section

private def emitTcArm64SmallFast (ns planNs pfx : Lean.Name)
    (fi ci : Nat) (isAcyc : Bool) : Lean.CoreM Unit := do
  let tys := mkCertTypes
  let isaE := Lean.mkConst ``lkTcArm64Isa
  let ltE := Lean.mkConst ``armLegalTarget
  let raE := Lean.mkNatLit lkTcArm64Target.frame.raBytes
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let nilTblE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``CallTable)
  let dirTy := Lean.mkApp (Lean.mkConst ``Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let excCodeTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) listDirTy
  let okPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let excAcycTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let f0C := Lean.mkConst (planNs ++ `lkTcArm64Mat ++ `flat ++ Lean.Name.mkSimple s!"f{fi}")
  let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_code")
  let hintsListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_hints")
  let extCE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_ext")
  let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_fns")
  let thmNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_cm"
  if isAcyc then
    let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_bnds")
    let flatListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_flat")
    let flatLhs := Lean.mkAppN (Lean.mkConst ``compileModuleFlatTablesAux)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, flatListE, hintsListE]
    let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) okPairTy
      (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy codeE bndsE)
    let hFlatNm ← addTcPrivEq (pfx ++ `hflat) excAcycTy flatLhs cmRhs
    let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
    let hFnsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) tys.listFnTy fnsE
    let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux_of_flat_eq)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, flatListE, hintsListE,
        codeE, bndsE, hFnsEq, Lean.mkConst hFlatNm]
    addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excAcycTy cmLhs cmRhs) fullPf
  else
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_recSigs")
    let mfNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_mf")
    let meNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_me")
    let fbfE := Lean.mkApp3 (Lean.mkConst ``FlatBudgetFn.mk) f0C mfNE meNE
    let fbfsE := InlineMeta.mkListLit .zero (Lean.mkConst ``FlatBudgetFn) [fbfE]
    let flatLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxFlat)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fbfsE, hintsListE]
    let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) listDirTy codeE
    let hFlatNm ← addTcPrivEq (pfx ++ `hflat) excCodeTy flatLhs cmRhs
    let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
    let bfnTy := Lean.mkConst ``BudgetFn
    let hBfsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one])
      (Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy) fnsE
    let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp_of_flat_eq)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, fbfsE, hintsListE,
        codeE, hBfsEq, Lean.mkConst hFlatNm]
    addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy cmLhs cmRhs) fullPf

def emitTcArm64ShardFast (shardIdx : Nat) : Lean.Elab.Command.CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``TFlatFn
  let boolTy := Lean.mkConst ``Bool
  let isaE := Lean.mkConst ``lkTcArm64Isa
  let ltE := Lean.mkConst ``armLegalTarget
  let raE := Lean.mkNatLit lkTcArm64Target.frame.raBytes
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let tblTy := Lean.mkConst ``CallTable
  let nilTblE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tblTy
  let listTblTy := Lean.mkApp (Lean.mkConst ``List [.zero]) tblTy
  let dirTy := Lean.mkApp (Lean.mkConst ``Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let hintTy := Lean.mkApp (Lean.mkConst ``Isa.Hints) isaE
  let extTy := Lean.mkConst ``Rega.Ext
  let excCodeTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) listDirTy
  let okPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let excAcycTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let sccs := sccOrder lkTcEngineSccMod.fns
  let mut flatIdx : Nat := 0
  let mut ci : Nat := 0
  let mut work : Array (Nat × Nat × Bool × TFlatFn) := #[]
  for scc in sccs do
    let isAcyc := (classifyScc scc).isAcyc
    for f in scc do
      let fi := flatIdx
      flatIdx := flatIdx + 1
      if tcShardOf fi == shardIdx then
        work := work.push (fi, ci, isAcyc, ⟨f.name, f.as, f.rs, reifyFunc f.body⟩)
    ci := ci + 1
  Lean.Elab.Command.withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false }) do
  Lean.Elab.Command.liftCoreM <| Lean.withOptions (fun o => Lean.Elab.async.set o false) do
    let appF (c : Lean.Name) (a r x : Lean.Expr) := Lean.mkApp3 (Lean.mkConst c) a r x
    for (fi, ci, isAcyc, tf) in work do
      Lean.Core.withCurrHeartbeats do
        let pfx := ns ++ Lean.Name.mkSimple s!"f{fi}"
        let f0C := Lean.mkConst (planNs ++ `lkTcArm64Mat ++ `flat ++ Lean.Name.mkSimple s!"f{fi}")
        let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_code")
        let hintsListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_hints")
        let extCE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_ext")
        let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_fns")
        let thmNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_cm"
        if tflatSize tf.body < 15 then
          emitTcArm64SmallFast ns planNs pfx fi ci isAcyc
        else
        let hWf ← addTcPrivEq (pfx ++ `hwf) boolTy
          (Lean.mkApp (Lean.mkConst ``TFlatFn.wfCheck) f0C) (Lean.mkConst ``Bool.true)
        let (efC, hEfNm, ef) ← emitTcEarlyOpt pfx f0C tf
        let hSupp ← addTcPrivEq (pfx ++ `hsupp) boolTy
          (Lean.mkApp2 (Lean.mkConst ``TFlatFn.supportsSourceTables) ltE efC)
          (Lean.mkConst ``Bool.true)
        let as0E := InlineMeta.listTyToExpr tf.as
        let rs0E := InlineMeta.listTyToExpr tf.rs
        let lAs := armLegalTarget.legalSig ef.as
        let lRs := armLegalTarget.legalSig ef.rs
        let lAsE := InlineMeta.listTyToExpr lAs
        let lRsE := InlineMeta.listTyToExpr lRs
        let tfMidTy := Lean.mkApp (Lean.mkConst ``TFlat) lRsE
        let m0 := legalFlatTables armLegalTarget (as := ef.as) ef.body
        let m1 := OptFlatValue.copyFlat lAs (OptFlatMem.divConstFlat lAs
          (OptFlatValue.canonFlat lAs (OptFlatValue.foldFlat lAs m0)))
        let m2a := stagedMemLoadGather lAs m1
        let m2b := OptFlatValue.gvnFlat lAs m2a
        let m2 := OptFlatValue.foldFlat lAs (OptFlatMem.assumeBitsFlat lAs m2b)
        let m3a0 := simplifyGroupFastFlat lAs (OptFlatCfg.ifOptFlat true lAs m2)
        let m3a := OptFlatValue.foldFlat lAs (OptFlatCfg.deadLoadElimFlat lAs (assumeElimFlat m3a0))
        let m3c := stagedCopyWiden armLegalTarget m3a
        let m3b := addrRangeOptFlatWith armLegalTarget.foldAddrDisp lAs m3c
        let m3 := OptFlatValue.gvnFlat lAs m3b
        let m4a0 := stagedLicm lAs m3
        let m4a := dcePFlatCfg OptConfig.o2 lAs m4a0
        let m4 := stagedLoopRot lAs m4a
        let defM (s : String) (v : TFlat lRs) := do
          Lean.mkConst <$> addTcPrivDef (pfx ++ Lean.Name.mkSimple s) tfMidTy
            (InlineMeta.tflatToExpr lRs v)
        let m0C ← defM "m0" m0; let m1C ← defM "m1" m1
        let m2aC ← defM "m2a" m2a; let m2bC ← defM "m2b" m2b; let m2C ← defM "m2" m2
        let m3a0C ← defM "m3a0" m3a0; let m3aC ← defM "m3a" m3a
        let m3cC ← defM "m3c" m3c; let m3bC ← defM "m3b" m3b; let m3C ← defM "m3" m3
        let m4a0C ← defM "m4a0" m4a0; let m4aC ← defM "m4a" m4a; let m4C ← defM "m4" m4
        let hM0 ← addTcPrivEq (pfx ++ `hm0) tfMidTy
          (Lean.mkApp4 (Lean.mkConst ``legalFlatTables) ltE as0E rs0E
            (Lean.mkApp (Lean.mkConst ``TFlatFn.body) efC)) m0C
        let hM1 ← addTcPrivEq (pfx ++ `hm1) tfMidTy
          (appF ``OptFlatValue.copyFlat lAsE lRsE (appF ``OptFlatMem.divConstFlat lAsE lRsE
            (appF ``OptFlatValue.canonFlat lAsE lRsE
              (appF ``OptFlatValue.foldFlat lAsE lRsE m0C)))) m1C
        let hM2a ← addTcPrivEq (pfx ++ `hm2a) tfMidTy
          (appF ``stagedMemLoadGather lAsE lRsE m1C) m2aC
        let hM2b ← addTcPrivEq (pfx ++ `hm2b) tfMidTy
          (appF ``OptFlatValue.gvnFlat lAsE lRsE m2aC) m2bC
        let hM2 ← addTcPrivEq (pfx ++ `hm2) tfMidTy
          (appF ``OptFlatValue.foldFlat lAsE lRsE
            (appF ``OptFlatMem.assumeBitsFlat lAsE lRsE m2bC)) m2C
        let hM3a0 ← addTcPrivEq (pfx ++ `hm3a0) tfMidTy
          (appF ``simplifyGroupFastFlat lAsE lRsE
            (Lean.mkApp4 (Lean.mkConst ``OptFlatCfg.ifOptFlat) (Lean.mkConst ``Bool.true)
              lAsE lRsE m2C)) m3a0C
        let hM3a1 ← addTcPrivEq (pfx ++ `hm3a1) tfMidTy
          (appF ``OptFlatValue.foldFlat lAsE lRsE (appF ``OptFlatCfg.deadLoadElimFlat lAsE lRsE
            (Lean.mkApp2 (Lean.mkConst ``assumeElimFlat) lRsE m3a0C))) m3aC
        let hM3aPf := Lean.mkAppN (Lean.mkConst ``midStage_m3a_eq)
          #[lAsE, lRsE, m2C, m3a0C, m3aC, Lean.mkConst hM3a0, Lean.mkConst hM3a1]
        let hM3c ← addTcPrivEq (pfx ++ `hm3c) tfMidTy
          (Lean.mkApp3 (Lean.mkConst ``stagedCopyWiden) ltE lRsE m3aC) m3cC
        let hM3bS ← addTcPrivEq (pfx ++ `hm3bs) tfMidTy
          (Lean.mkApp4 (Lean.mkConst ``addrRangeOptFlatWith)
            (Lean.mkApp (Lean.mkConst ``LegalTarget.foldAddrDisp) ltE) lAsE lRsE m3cC) m3bC
        let hM3bPf := Lean.mkAppN (Lean.mkConst ``stagedCopyWidenAddrRange_eq)
          #[ltE, lAsE, lRsE, m3aC, m3cC, m3bC, Lean.mkConst hM3c, Lean.mkConst hM3bS]
        let hM3 ← addTcPrivEq (pfx ++ `hm3) tfMidTy (appF ``OptFlatValue.gvnFlat lAsE lRsE m3bC) m3C
        let hM4a0 ← addTcPrivEq (pfx ++ `hm4a0) tfMidTy (appF ``stagedLicm lAsE lRsE m3C) m4a0C
        let hM4aS ← addTcPrivEq (pfx ++ `hm4as) tfMidTy
          (Lean.mkApp4 (Lean.mkConst ``dcePFlatCfg) (Lean.mkConst ``OptConfig.o2) lAsE lRsE m4a0C)
          m4aC
        let hM4aPf := Lean.mkAppN (Lean.mkConst ``stagedLicmDce_eq)
          #[lAsE, lRsE, m3C, m4a0C, m4aC, Lean.mkConst hM4a0, Lean.mkConst hM4aS]
        let hM4 ← addTcPrivEq (pfx ++ `hm4) tfMidTy (appF ``stagedLoopRot lAsE lRsE m4aC) m4C
        let (m5aC, hM5a, m5a) ← emitTcPathCondTree (pfx ++ `pc5a) lAs lAsE lRsE tfMidTy m4C m4
        let (ctMid, ctChg) := stagedCondThreadOnce1 lAs m5a
        let m5b := if ctChg then stagedCondThreadOnce2 lAs ctMid else ctMid
        let m5c0 := dcePFlatCfg OptConfig.o2 lAs (OptFlatValue.foldFlat lAs m5b)
        let m5c := stagedTailDupOnly lAs m5c0
        let isCleanPath := tflatLoops m5c > 0 && tflatSize m5c ≥ 400
        let m5f := lateTailCleanFlat lAs m5c
        let m5 := mergeRetsFlat m5f
        let ctMidC ← defM "ctm" ctMid
        let m5bC ← if ctChg then defM "m5b" m5b else pure ctMidC
        let m5c0C ← defM "m5c0" m5c0; let m5cC ← defM "m5c" m5c
        let m5fC ← defM "m5f" m5f; let m5C ← defM "m5" m5
        let ctPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tfMidTy boolTy
        let hCt1 ← addTcPrivEq (pfx ++ `hct1) ctPairTy (appF ``stagedCondThreadOnce1 lAsE lRsE m5aC)
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tfMidTy boolTy ctMidC
            (Lean.toExpr ctChg))
        let hM5bPf ← if ctChg then
          let hCt2 ← addTcPrivEq (pfx ++ `hct2) tfMidTy
            (appF ``stagedCondThreadOnce2 lAsE lRsE ctMidC) m5bC
          pure <| Lean.mkAppN (Lean.mkConst ``condThreadPassFlat_eq_true)
            #[lAsE, lRsE, m5aC, ctMidC, m5bC, Lean.mkConst hCt1, Lean.mkConst hCt2]
        else
          pure <| Lean.mkAppN (Lean.mkConst ``condThreadPassFlat_eq_false)
            #[lAsE, lRsE, m5aC, ctMidC, Lean.mkConst hCt1]
        let hM5c0 ← addTcPrivEq (pfx ++ `hm5c0) tfMidTy
          (Lean.mkApp4 (Lean.mkConst ``dcePFlatCfg) (Lean.mkConst ``OptConfig.o2) lAsE lRsE
            (appF ``OptFlatValue.foldFlat lAsE lRsE m5bC)) m5c0C
        let hM5c1 ← addTcPrivEq (pfx ++ `hm5c1) tfMidTy
          (appF ``stagedTailDupOnly lAsE lRsE m5c0C) m5cC
        let hM5cPf := Lean.mkAppN (Lean.mkConst ``stagedTailDup_eq)
          #[lAsE, lRsE, m5bC, m5c0C, m5cC, Lean.mkConst hM5c0, Lean.mkConst hM5c1]
        let hM5 ← addTcPrivEq (pfx ++ `hm5) tfMidTy
          (Lean.mkApp2 (Lean.mkConst ``mergeRetsFlat) lRsE m5fC) m5C
        let mf : TFlatFn := ⟨ef.name, lAs, lRs, m5⟩
        let mfC := Lean.mkConst (← addTcPrivDef (pfx ++ `mf) flatTy
          (Lean.mkApp4 (Lean.mkConst ``TFlatFn.mk) (Lean.toExpr tf.name) lAsE lRsE m5C))
        let hMfPf ← if isCleanPath then
          let natTy := Lean.mkConst ``Nat
          let loopsE := Lean.mkApp2 (Lean.mkConst ``tflatLoops) lRsE m5cC
          let szE := Lean.mkApp2 (Lean.mkConst ``tflatSize) lRsE m5cC
          let gt0B := Lean.mkApp2 (Lean.mkConst ``decide)
            (Lean.mkApp4 (Lean.mkConst ``GT.gt [.zero]) natTy (Lean.mkConst ``instLTNat)
              loopsE (Lean.mkNatLit 0))
            (Lean.mkApp2 (Lean.mkConst ``Nat.decLt) (Lean.mkNatLit 0) loopsE)
          let ge32B := Lean.mkApp2 (Lean.mkConst ``decide)
            (Lean.mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat)
              szE (Lean.mkNatLit 32))
            (Lean.mkApp2 (Lean.mkConst ``Nat.decLe) (Lean.mkNatLit 32) szE)
          let ge400B := Lean.mkApp2 (Lean.mkConst ``decide)
            (Lean.mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat)
              szE (Lean.mkNatLit 400))
            (Lean.mkApp2 (Lean.mkConst ``Nat.decLe) (Lean.mkNatLit 400) szE)
          let hGrp ← addTcPrivEq (pfx ++ `hgrp) boolTy
            (Lean.mkApp2 (Lean.mkConst ``hasAnyGroup) lRsE m5cC) (Lean.mkConst ``Bool.true)
          let hG ← addTcPrivEq (pfx ++ `hg) boolTy
            (Lean.mkApp2 (Lean.mkConst ``or) gt0B ge32B) (Lean.mkConst ``Bool.true)
          let hP ← addTcPrivEq (pfx ++ `hp) boolTy
            (Lean.mkApp2 (Lean.mkConst ``and) gt0B ge400B) (Lean.mkConst ``Bool.true)
          let m5d0 := OptFlatMem.memLoadFlat lAs (OptFlatValue.gvnFlat lAs m5c)
          let m5d := OptFlatValue.foldFlat lAs (OptFlatLoop.licmPureFlat lAs m5d0)
          let m5d0C ← defM "m5d0" m5d0; let m5dC ← defM "m5d" m5d
          let hM5d0 ← addTcPrivEq (pfx ++ `hm5d0) tfMidTy
            (appF ``OptFlatMem.memLoadFlat lAsE lRsE
              (appF ``OptFlatValue.gvnFlat lAsE lRsE m5cC)) m5d0C
          let hM5d1 ← addTcPrivEq (pfx ++ `hm5d1) tfMidTy
            (appF ``OptFlatValue.foldFlat lAsE lRsE
              (appF ``OptFlatLoop.licmPureFlat lAsE lRsE m5d0C)) m5dC
          let hM5dPf := Lean.mkAppN (Lean.mkConst ``midStage_m5d_eq)
            #[lAsE, lRsE, m5cC, m5d0C, m5dC, Lean.mkConst hM5d0, Lean.mkConst hM5d1]
          let (m5eC, hM5e, _) ← emitTcPathCondTree (pfx ++ `pc5e) lAs lAsE lRsE tfMidTy m5dC m5d
          let hM5f ← addTcPrivEq (pfx ++ `hm5f) tfMidTy
            (appF ``stagedDceO2 lAsE lRsE (appF ``OptFlatValue.foldFlat lAsE lRsE m5eC)) m5fC
          pure <| Lean.mkAppN (Lean.mkConst ``tcMidStageTablesEqClean)
            #[ltE, efC, m0C, m1C, m2aC, m2bC, m2C, m3aC, m3bC, m3C, m4aC, m4C, m5aC, m5bC, m5cC,
              m5dC, m5eC, m5fC, m5C,
              Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a, Lean.mkConst hM2b,
              Lean.mkConst hM2, hM3aPf, hM3bPf, Lean.mkConst hM3,
              hM4aPf, Lean.mkConst hM4, Lean.mkConst hM5a, hM5bPf,
              hM5cPf, Lean.mkConst hGrp, Lean.mkConst hG, Lean.mkConst hP,
              hM5dPf, Lean.mkConst hM5e, Lean.mkConst hM5f, Lean.mkConst hM5]
        else
          let isMedPath := tflatLoops m5c > 0 || tflatSize m5c ≥ 32
          let hM5fPf ← if isMedPath then
            let natTy := Lean.mkConst ``Nat
            let loopsE := Lean.mkApp2 (Lean.mkConst ``tflatLoops) lRsE m5cC
            let szE := Lean.mkApp2 (Lean.mkConst ``tflatSize) lRsE m5cC
            let gt0B := Lean.mkApp2 (Lean.mkConst ``decide)
              (Lean.mkApp4 (Lean.mkConst ``GT.gt [.zero]) natTy (Lean.mkConst ``instLTNat)
                loopsE (Lean.mkNatLit 0))
              (Lean.mkApp2 (Lean.mkConst ``Nat.decLt) (Lean.mkNatLit 0) loopsE)
            let ge32B := Lean.mkApp2 (Lean.mkConst ``decide)
              (Lean.mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat)
                szE (Lean.mkNatLit 32))
              (Lean.mkApp2 (Lean.mkConst ``Nat.decLe) (Lean.mkNatLit 32) szE)
            let ge400B := Lean.mkApp2 (Lean.mkConst ``decide)
              (Lean.mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat)
                szE (Lean.mkNatLit 400))
              (Lean.mkApp2 (Lean.mkConst ``Nat.decLe) (Lean.mkNatLit 400) szE)
            let hG ← addTcPrivEq (pfx ++ `hg) boolTy
              (Lean.mkApp2 (Lean.mkConst ``or) gt0B ge32B) (Lean.mkConst ``Bool.true)
            let hP ← addTcPrivEq (pfx ++ `hp) boolTy
              (Lean.mkApp2 (Lean.mkConst ``and) gt0B ge400B) (Lean.mkConst ``Bool.false)
            let m5d0 := OptFlatMem.memLoadFlat lAs (OptFlatValue.gvnFlat lAs m5c)
            let hasG := hasAnyGroup m5c
            let m5d := OptFlatValue.foldFlat lAs
              (if hasG then OptFlatLoop.licmPureFlat lAs m5d0 else m5d0)
            let m5d0C ← defM "m5d0" m5d0; let m5dC ← defM "m5d" m5d
            let hD0 ← addTcPrivEq (pfx ++ `hd0) tfMidTy
              (appF ``OptFlatMem.memLoadFlat lAsE lRsE
                (appF ``OptFlatValue.gvnFlat lAsE lRsE m5cC)) m5d0C
            let hgaE := Lean.mkApp2 (Lean.mkConst ``hasAnyGroup) lRsE m5cC
            let licmIte := Lean.mkApp5 (Lean.mkConst ``ite [.one]) tfMidTy
              (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy hgaE (Lean.mkConst ``Bool.true))
              (Lean.mkApp2 (Lean.mkConst ``instDecidableEqBool) hgaE (Lean.mkConst ``Bool.true))
              (appF ``OptFlatLoop.licmPureFlat lAsE lRsE m5d0C) m5d0C
            let hD ← addTcPrivEq (pfx ++ `hd) tfMidTy
              (appF ``OptFlatValue.foldFlat lAsE lRsE licmIte) m5dC
            let hF ← addTcPrivEq (pfx ++ `hf) tfMidTy
              (Lean.mkAppN (Lean.mkConst ``OptFlatCfg.dcePWithFlat)
                #[Lean.mkConst ``Bool.true, Lean.mkConst ``Bool.false, Lean.mkNatLit 0,
                  lAsE, lRsE, m5dC]) m5fC
            pure <| Lean.mkAppN (Lean.mkConst ``tcLateTailCleanMedEq)
              #[lAsE, lRsE, m5cC, m5d0C, m5dC, m5fC, Lean.mkConst hG, Lean.mkConst hP,
                Lean.mkConst hD0, Lean.mkConst hD, Lean.mkConst hF]
          else
            Lean.mkConst <$> addTcPrivEq (pfx ++ `hm5f) tfMidTy
              (appF ``lateTailCleanFlat lAsE lRsE m5cC) m5fC
          pure <| Lean.mkAppN (Lean.mkConst ``tcMidStageTablesEq)
            #[ltE, efC, m0C, m1C, m2aC, m2bC, m2C, m3aC, m3bC, m3C, m4aC, m4C, m5aC, m5bC, m5cC,
              m5fC, m5C,
              Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a, Lean.mkConst hM2b,
              Lean.mkConst hM2, hM3aPf, hM3bPf, Lean.mkConst hM3,
              hM4aPf, Lean.mkConst hM4, Lean.mkConst hM5a, hM5bPf,
              hM5cPf, hM5fPf, Lean.mkConst hM5]
        let hMfNm ← addTcPrivThm (pfx ++ `hmf)
          (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) flatTy
            (Lean.mkApp2 (Lean.mkConst ``midStageFlatTables) ltE efC) mfC) hMfPf
        let h := Spill.hints lkTcArm64Isa mf.toFn []
        let ext := TFlat.ext mf.body
        let h0C := Lean.mkConst (← addTcPrivDef (pfx ++ `h0) hintTy (Lean.toExpr h))
        let extLit := Lean.mkApp4 (Lean.mkConst ``Rega.Ext.mk)
          (InlineMeta.listSigToExpr ext.callees) (InlineMeta.listSymToExpr ext.exits)
          (Lean.toExpr ext.hasStackAlloc) (Lean.toExpr ext.hasCallInd)
        let extC := Lean.mkConst (← addTcPrivDef (pfx ++ `ext) extTy extLit)
        let hExt ← addTcPrivEq (pfx ++ `hext) extTy
          (Lean.mkApp2 (Lean.mkConst ``TFlat.ext) lRsE
            (Lean.mkApp (Lean.mkConst ``TFlatFn.body) mfC)) extC
        let hFtbls ← addTcPrivEq (pfx ++ `hftbls) listTblTy
          (Lean.mkApp2 (Lean.mkConst ``TFlat.tables) lRsE
            (Lean.mkApp (Lean.mkConst ``TFlatFn.body) mfC)) nilTblE
        let hLow ← addTcPrivEq (pfx ++ `hlow) excCodeTy
          (Lean.mkApp5 (Lean.mkConst ``Rega.lowerFlatFnTables) isaE h0C extC mfC nilTblE)
          (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
            (Lean.mkConst ``String) listDirTy codeE)
        let hPostE := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) listDirTy codeE
        if isAcyc then
          let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_bnds")
          let flatListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_flat")
          let bndNatE := Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
            (Lean.mkApp3 (Lean.mkConst ``List.headD [.zero]) tys.symNatTy bndsE
              (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy tys.natTy
                (Lean.toExpr tf.name) (Lean.mkNatLit 0)))
          let optNatTy := Lean.mkApp (Lean.mkConst ``Option [.zero]) tys.natTy
          let hBnd ← addTcPrivEq (pfx ++ `hbnd) optNatTy
            (Lean.mkAppN (Lean.mkConst ``checkAndBoundExtTables)
              #[isaE, raE, exitsE, nXE, extCE, h0C, extC, nilTblE])
            (Lean.mkApp2 (Lean.mkConst ``Option.some [.zero]) tys.natTy bndNatE)
          let hMfW := Lean.mkApp4 (Lean.mkConst ``tcMidStageWithTablesNil)
            ltE efC mfC (Lean.mkConst hMfNm)
          let flatPf := Lean.mkAppN (Lean.mkConst ``tcCompileAcycSingle)
            #[isaE, ltE, raE, extCE, exitsE, nXE, f0C, efC, mfC, h0C, extC, codeE, codeE, bndNatE,
              Lean.mkConst hWf, Lean.mkConst hEfNm, Lean.mkConst hSupp, hMfW,
              Lean.mkConst hExt, Lean.mkConst hFtbls, Lean.mkConst hLow,
              Lean.mkConst hBnd, hPostE]
          let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux)
            #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
          let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
            (Lean.mkConst ``String) okPairTy
            (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
              codeE bndsE)
          let hFnsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) tys.listFnTy fnsE
          let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux_of_flat_eq)
            #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, flatListE, hintsListE,
              codeE, bndsE, hFnsEq, flatPf]
          addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excAcycTy cmLhs cmRhs) fullPf
        else
          let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_recSigs")
          let mfNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_mf")
          let meNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkTcArm64_f{fi}_me")
          let fbfE := Lean.mkApp3 (Lean.mkConst ``FlatBudgetFn.mk) f0C mfNE meNE
          let fbfsE := InlineMeta.mkListLit .zero (Lean.mkConst ``FlatBudgetFn) [fbfE]
          let fakeFnE := Lean.mkApp (Lean.mkConst ``tcDummyHltFn)
            (Lean.mkApp (Lean.mkConst ``TFlatFn.name) f0C)
          let fakeBfnE := Lean.mkApp3 (Lean.mkConst ``BudgetFn.mk) fakeFnE mfNE meNE
          let hBnd ← addTcPrivEq (pfx ++ `hbnd) boolTy
            (Lean.mkAppN (Lean.mkConst ``checkAndBoundBudgetRecExtTables)
              #[isaE, raE, recSigsE, extCE, exitsE, nXE, h0C, extC, nilTblE, fakeBfnE])
            (Lean.mkConst ``Bool.true)
          let flatPf := Lean.mkAppN (Lean.mkConst ``tcCompileBudgetSingle)
            #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, fbfE, efC, mfC, h0C, extC, codeE, codeE,
              Lean.mkConst hWf, Lean.mkConst hEfNm, Lean.mkConst hSupp, Lean.mkConst hMfNm,
              Lean.mkConst hExt, Lean.mkConst hFtbls, Lean.mkConst hLow,
              Lean.mkConst hBnd, hPostE]
          let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp)
            #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
          let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
            (Lean.mkConst ``String) listDirTy codeE
          let bfnTy := Lean.mkConst ``BudgetFn
          let hBfsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one])
            (Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy) fnsE
          let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp_of_flat_eq)
            #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, fbfsE, hintsListE,
              codeE, hBfsEq, flatPf]
          addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy cmLhs cmRhs) fullPf

end

end

end LeanQbeTest.T.Lk3aTypeCheckerArm64Elab
