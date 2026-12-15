/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.MainGen
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainCertSccElab
public import LeanQbe.T.MainCertMeta
public import LeanQbe.T.MainCertInlineMeta
public import LeanQbe.T.Spill
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk3cFullKernelMeta
public import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
meta import Lean
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.MainCertGen
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainCertSccElab
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3aTypeCheckerStagedElab

/-!
# Arch-Free SingleFile Dual-Budget Tarjan-SCC & Sub-Plan Elaborator (`Lk4fSingleFileSccElab`)

100% arch-isolated (`0` Amd64 / `0` Arm64 / `0` `Kraken.{X64,AArch64}` imports) companion to
`Lk3cFullKernelSccElab` tailored to `SingleFile`'s 2-pass non-reentrant dual-budget compilation:
1. `emitDirectSubPlan` / `emitDirectSubShard` / `emitDirectSubAssemble`: code-sharing sub-plan
   helpers reusing `Mat`/`_h`/`_c` from a parent `DirectCertGen` layer (`lkSfAcc*Plain`,
   `lkSfSync*Plain`, `lkSfModeV*`) with ZERO duplicated machine code!
2. `emitSfSccPlanDual` / `emitSfSccShardStaged` / `emitSfSccAssembleDual`: dual-budget (`ModeV` +
   `Plain`) Tarjan-SCC compilation for `lkSfTcEngineSccMod` (`136` fns) lowering `Rega` ONCE and
   emitting both `{pfx}_f{fi}_cm` and `{pfx}Plain_f{fi}_cm` in the SAME shard pass sharing the
   EXACT SAME `AllCode`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSccElab

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "Lk4fSingleFileSccElab leaked ISA imports: {bad.toList}"

public meta section

/-- Balanced 12-shard assignment (`TcS0..TcS11`) for `lkSfTcEngine_fns` (`136` fns), isolating
the 4 heaviest cyclic Lean 4.38.0 `TypeChecker` functions (`fi ∈ {43, 61, 89, 91}`) into solo
shards `TcS8..TcS11` and balancing `fi = 80` (`lazy_delta_reduction_step`) and `fi = 67`
(`try_eta_struct_core`) across `TcS0..TcS7`. -/
def sfTcShardOf (fi : Nat) : Nat :=
  if fi == 43 then 8
  else if fi == 61 then 9
  else if fi == 89 then 10
  else if fi == 91 then 11
  else if fi == 80 then 4
  else if fi == 67 then 1
  else fi % 8

open Lean Elab Command
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3aTypeCheckerStagedElab

private def emitSfSccShardSmallOne (ns planNs pfxNs : Lean.Name) (codePfx bndPfx : String)
    (isPlain : Bool) (isaE ltE raE : Lean.Expr) (fi ci : Nat) (isAcyc : Bool) : CoreM Unit := do
  let tys := mkCertTypes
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
  let f0C := Lean.mkConst
    (planNs ++ Lean.Name.mkSimple s!"{codePfx}Mat" ++ `flat ++ Lean.Name.mkSimple s!"f{fi}")
  let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_code")
  let hintsListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_hints")
  let extCE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_ext")
  let fnsPfx := if isAcyc then codePfx else bndPfx
  let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{fnsPfx}_f{fi}_fns")
  let thmNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_cm"
  let hFlatKey := if isPlain then `hflat_plain else `hflat
  if isAcyc then
    let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_bnds")
    let flatListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_flat")
    let flatLhs := Lean.mkAppN (Lean.mkConst ``compileModuleFlatTablesAux)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, flatListE, hintsListE]
    let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) okPairTy
      (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy codeE bndsE)
    let hFlatNm ← addTcPrivEq (pfxNs ++ hFlatKey) excAcycTy flatLhs cmRhs
    let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
    let hFnsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) tys.listFnTy fnsE
    let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux_of_flat_eq)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, flatListE, hintsListE,
        codeE, bndsE, hFnsEq, Lean.mkConst hFlatNm]
    addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excAcycTy cmLhs cmRhs) fullPf
  else
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_c{ci}_recSigs")
    let mfNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_mf")
    let meNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_me")
    let fbfE := Lean.mkApp3 (Lean.mkConst ``FlatBudgetFn.mk) f0C mfNE meNE
    let fbfsE := InlineMeta.mkListLit .zero (Lean.mkConst ``FlatBudgetFn) [fbfE]
    let flatLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxFlat)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fbfsE, hintsListE]
    let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) listDirTy codeE
    let hFlatNm ← addTcPrivEq (pfxNs ++ hFlatKey) excCodeTy flatLhs cmRhs
    let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
    let bfnTy := Lean.mkConst ``BudgetFn
    let hBfsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one])
      (Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy) fnsE
    let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp_of_flat_eq)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, fbfsE, hintsListE,
        codeE, hBfsEq, Lean.mkConst hFlatNm]
    addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy cmLhs cmRhs) fullPf

private def emitSfSccShardSmall (ns planNs pfxNs : Lean.Name) (pfx : String)
    (isaE ltE raE : Lean.Expr) (fi ci : Nat) (isAcyc : Bool) : CoreM Unit := do
  emitSfSccShardSmallOne ns planNs pfxNs pfx pfx false isaE ltE raE fi ci isAcyc
  emitSfSccShardSmallOne ns planNs pfxNs pfx (pfx ++ "Plain") true isaE ltE raE fi ci isAcyc

private def emitSfSccShardMidTail {lRs : List Ty} (pfxNs : Lean.Name) (ltE : Lean.Expr)
    (lAs : List Ty) (lAsE lRsE tfMidTy efC m0C m1C m2aC m2bC m2C m3aC m3bC m3C m4aC m4C
      m5aC m5bC m5cC m5fC m5C : Lean.Expr)
    (hM0 hM1 hM2a hM2b hM2 hM3 hM4 hM5a hM5 : Lean.Name)
    (hM3aPf hM3bPf hM4aPf hM5bPf hM5cPf : Lean.Expr) (m5c : TFlat lRs) : CoreM Lean.Expr := do
  let boolTy := Lean.mkConst ``Bool
  let appF (c : Lean.Name) (a r x : Lean.Expr) := Lean.mkApp3 (Lean.mkConst c) a r x
  let defM (s : String) (v : TFlat lRs) := do
    Lean.mkConst <$> addTcPrivDef (pfxNs ++ Lean.Name.mkSimple s) tfMidTy
      (InlineMeta.tflatToExpr lRs v)
  let natTy := Lean.mkConst ``Nat
  let loopsE := Lean.mkApp2 (Lean.mkConst ``tflatLoops) lRsE m5cC
  let szE := Lean.mkApp2 (Lean.mkConst ``tflatSize) lRsE m5cC
  let mkGt0 := Lean.mkApp2 (Lean.mkConst ``decide)
    (Lean.mkApp4 (Lean.mkConst ``GT.gt [.zero]) natTy (Lean.mkConst ``instLTNat)
      loopsE (Lean.mkNatLit 0))
    (Lean.mkApp2 (Lean.mkConst ``Nat.decLt) (Lean.mkNatLit 0) loopsE)
  let mkGe (n : Nat) := Lean.mkApp2 (Lean.mkConst ``decide)
    (Lean.mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat)
      szE (Lean.mkNatLit n))
    (Lean.mkApp2 (Lean.mkConst ``Nat.decLe) (Lean.mkNatLit n) szE)
  if tflatLoops m5c > 0 && tflatSize m5c ≥ 400 then
    let hGrp ← addTcPrivEq (pfxNs ++ `hgrp) boolTy
      (Lean.mkApp2 (Lean.mkConst ``hasAnyGroup) lRsE m5cC) (Lean.mkConst ``Bool.true)
    let hG ← addTcPrivEq (pfxNs ++ `hg) boolTy
      (Lean.mkApp2 (Lean.mkConst ``or) mkGt0 (mkGe 32)) (Lean.mkConst ``Bool.true)
    let hP ← addTcPrivEq (pfxNs ++ `hp) boolTy
      (Lean.mkApp2 (Lean.mkConst ``and) mkGt0 (mkGe 400)) (Lean.mkConst ``Bool.true)
    let m5d0 := OptFlatMem.memLoadFlat lAs (OptFlatValue.gvnFlat lAs m5c)
    let m5d := OptFlatValue.foldFlat lAs (OptFlatLoop.licmPureFlat lAs m5d0)
    let m5d0C ← defM "m5d0" m5d0; let m5dC ← defM "m5d" m5d
    let hM5d0 ← addTcPrivEq (pfxNs ++ `hm5d0) tfMidTy
      (appF ``OptFlatMem.memLoadFlat lAsE lRsE
        (appF ``OptFlatValue.gvnFlat lAsE lRsE m5cC)) m5d0C
    let hM5d1 ← addTcPrivEq (pfxNs ++ `hm5d1) tfMidTy
      (appF ``OptFlatValue.foldFlat lAsE lRsE
        (appF ``OptFlatLoop.licmPureFlat lAsE lRsE m5d0C)) m5dC
    let hM5dPf := Lean.mkAppN (Lean.mkConst ``midStage_m5d_eq)
      #[lAsE, lRsE, m5cC, m5d0C, m5dC, Lean.mkConst hM5d0, Lean.mkConst hM5d1]
    let (m5eC, hM5e, _) ← emitTcPathCondTree (pfxNs ++ `pc5e) lAs lAsE lRsE tfMidTy m5dC m5d
    let hM5f ← addTcPrivEq (pfxNs ++ `hm5f) tfMidTy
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
    let hM5fPf ← if tflatLoops m5c > 0 || tflatSize m5c ≥ 32 then
      let hG ← addTcPrivEq (pfxNs ++ `hg) boolTy
        (Lean.mkApp2 (Lean.mkConst ``or) mkGt0 (mkGe 32)) (Lean.mkConst ``Bool.true)
      let hP ← addTcPrivEq (pfxNs ++ `hp) boolTy
        (Lean.mkApp2 (Lean.mkConst ``and) mkGt0 (mkGe 400)) (Lean.mkConst ``Bool.false)
      let m5d0 := OptFlatMem.memLoadFlat lAs (OptFlatValue.gvnFlat lAs m5c)
      let hasG := hasAnyGroup m5c
      let m5d := OptFlatValue.foldFlat lAs
        (if hasG then OptFlatLoop.licmPureFlat lAs m5d0 else m5d0)
      let m5d0C ← defM "m5d0" m5d0; let m5dC ← defM "m5d" m5d
      let hD0 ← addTcPrivEq (pfxNs ++ `hd0) tfMidTy
        (appF ``OptFlatMem.memLoadFlat lAsE lRsE
          (appF ``OptFlatValue.gvnFlat lAsE lRsE m5cC)) m5d0C
      let hgaE := Lean.mkApp2 (Lean.mkConst ``hasAnyGroup) lRsE m5cC
      let licmIte := Lean.mkApp5 (Lean.mkConst ``ite [.one]) tfMidTy
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy hgaE (Lean.mkConst ``Bool.true))
        (Lean.mkApp2 (Lean.mkConst ``instDecidableEqBool) hgaE (Lean.mkConst ``Bool.true))
        (appF ``OptFlatLoop.licmPureFlat lAsE lRsE m5d0C) m5d0C
      let hD ← addTcPrivEq (pfxNs ++ `hd) tfMidTy
        (appF ``OptFlatValue.foldFlat lAsE lRsE licmIte) m5dC
      let hF ← addTcPrivEq (pfxNs ++ `hf) tfMidTy
        (Lean.mkAppN (Lean.mkConst ``OptFlatCfg.dcePWithFlat)
          #[Lean.mkConst ``Bool.true, Lean.mkConst ``Bool.false, Lean.mkNatLit 0,
            lAsE, lRsE, m5dC]) m5fC
      pure <| Lean.mkAppN (Lean.mkConst ``tcLateTailCleanMedEq)
        #[lAsE, lRsE, m5cC, m5d0C, m5dC, m5fC, Lean.mkConst hG, Lean.mkConst hP,
          Lean.mkConst hD0, Lean.mkConst hD, Lean.mkConst hF]
    else
      Lean.mkConst <$> addTcPrivEq (pfxNs ++ `hm5f) tfMidTy
        (appF ``lateTailCleanFlat lAsE lRsE m5cC) m5fC
    pure <| Lean.mkAppN (Lean.mkConst ``tcMidStageTablesEq)
      #[ltE, efC, m0C, m1C, m2aC, m2bC, m2C, m3aC, m3bC, m3C, m4aC, m4C, m5aC, m5bC, m5cC,
        m5fC, m5C,
        Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a, Lean.mkConst hM2b,
        Lean.mkConst hM2, hM3aPf, hM3bPf, Lean.mkConst hM3,
        hM4aPf, Lean.mkConst hM4, Lean.mkConst hM5a, hM5bPf,
        hM5cPf, hM5fPf, Lean.mkConst hM5]

private def emitSfSccShardOneStaged (ns planNs : Lean.Name) (pfx : String)
    (isaE ltE raE : Lean.Expr) (I : Isa) [Lean.ToExpr I.Hints] (lt : LegalTarget)
    (fi ci : Nat) (isAcyc : Bool) (tf : TFlatFn)
    (prePc5a? : Option (Nat × Lean.Name)) : CoreM Unit := do
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``TFlatFn
  let boolTy := Lean.mkConst ``Bool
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
  let appF (c : Lean.Name) (a r x : Lean.Expr) := Lean.mkApp3 (Lean.mkConst c) a r x
  let pfxNs := ns ++ Lean.Name.mkSimple s!"f{fi}"
  if tflatSize tf.body < 15 then
    emitSfSccShardSmall ns planNs pfxNs pfx isaE ltE raE fi ci isAcyc
    return
  let f0C := Lean.mkConst
    (planNs ++ Lean.Name.mkSimple s!"{pfx}Mat" ++ `flat ++ Lean.Name.mkSimple s!"f{fi}")
  let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_code")
  let hintsListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_hints")
  let extCE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_ext")
  let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_fns")
  let thmNm := ns ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_cm"
  let hWf ← addTcPrivEq (pfxNs ++ `hwf) boolTy
    (Lean.mkApp (Lean.mkConst ``TFlatFn.wfCheck) f0C) (Lean.mkConst ``Bool.true)
  let (efC, hEfNm, ef) ← emitTcEarlyOpt pfxNs f0C tf
  let hSupp ← addTcPrivEq (pfxNs ++ `hsupp) boolTy
    (Lean.mkApp2 (Lean.mkConst ``TFlatFn.supportsSourceTables) ltE efC) (Lean.mkConst ``Bool.true)
  let as0E := InlineMeta.listTyToExpr tf.as
  let rs0E := InlineMeta.listTyToExpr tf.rs
  let lAs := lt.legalSig ef.as
  let lRs := lt.legalSig ef.rs
  let lAsE := InlineMeta.listTyToExpr lAs
  let lRsE := InlineMeta.listTyToExpr lRs
  let tfMidTy := Lean.mkApp (Lean.mkConst ``TFlat) lRsE
  let m0 := legalFlatTables lt (as := ef.as) ef.body
  let m1 := OptFlatValue.copyFlat lAs (OptFlatMem.divConstFlat lAs
    (OptFlatValue.canonFlat lAs (OptFlatValue.foldFlat lAs m0)))
  let m2a := stagedMemLoadGather lAs m1
  let m2b := OptFlatValue.gvnFlat lAs m2a
  let m2 := OptFlatValue.foldFlat lAs (OptFlatMem.assumeBitsFlat lAs m2b)
  let m3a0 := simplifyGroupFastFlat lAs (OptFlatCfg.ifOptFlat true lAs m2)
  let m3a := OptFlatValue.foldFlat lAs (OptFlatCfg.deadLoadElimFlat lAs (assumeElimFlat m3a0))
  let m3c := stagedCopyWiden lt m3a
  let m3b := addrRangeOptFlatWith lt.foldAddrDisp lAs m3c
  let m3 := OptFlatValue.gvnFlat lAs m3b
  let m4a0 := stagedLicm lAs m3
  let m4a := dcePFlatCfg OptConfig.o2 lAs m4a0
  let m4 := stagedLoopRot lAs m4a
  let defM (s : String) (v : TFlat lRs) := do
    Lean.mkConst <$> addTcPrivDef (pfxNs ++ Lean.Name.mkSimple s) tfMidTy
      (InlineMeta.tflatToExpr lRs v)
  let m0C ← defM "m0" m0; let m1C ← defM "m1" m1
  let m2aC ← defM "m2a" m2a; let m2bC ← defM "m2b" m2b; let m2C ← defM "m2" m2
  let m3a0C ← defM "m3a0" m3a0; let m3aC ← defM "m3a" m3a
  let m3cC ← defM "m3c" m3c; let m3bC ← defM "m3b" m3b; let m3C ← defM "m3" m3
  let m4a0C ← defM "m4a0" m4a0; let m4aC ← defM "m4a" m4a
  let usePre := match prePc5a? with | some (tfi, _) => tfi == fi | none => false
  let m4C ← match prePc5a? with
    | some (tfi, preNs) =>
      if tfi == fi then pure (Lean.mkConst (preNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_m4"))
      else defM "m4" m4
    | none => defM "m4" m4
  let hM0 ← addTcPrivEq (pfxNs ++ `hm0) tfMidTy
    (Lean.mkApp4 (Lean.mkConst ``legalFlatTables) ltE as0E rs0E
      (Lean.mkApp (Lean.mkConst ``TFlatFn.body) efC)) m0C
  let hM1 ← addTcPrivEq (pfxNs ++ `hm1) tfMidTy
    (appF ``OptFlatValue.copyFlat lAsE lRsE (appF ``OptFlatMem.divConstFlat lAsE lRsE
      (appF ``OptFlatValue.canonFlat lAsE lRsE
        (appF ``OptFlatValue.foldFlat lAsE lRsE m0C)))) m1C
  let hM2a ← addTcPrivEq (pfxNs ++ `hm2a) tfMidTy
    (appF ``stagedMemLoadGather lAsE lRsE m1C) m2aC
  let hM2b ← addTcPrivEq (pfxNs ++ `hm2b) tfMidTy
    (appF ``OptFlatValue.gvnFlat lAsE lRsE m2aC) m2bC
  let hM2 ← addTcPrivEq (pfxNs ++ `hm2) tfMidTy
    (appF ``OptFlatValue.foldFlat lAsE lRsE
      (appF ``OptFlatMem.assumeBitsFlat lAsE lRsE m2bC)) m2C
  let hM3a0 ← addTcPrivEq (pfxNs ++ `hm3a0) tfMidTy
    (appF ``simplifyGroupFastFlat lAsE lRsE
      (Lean.mkApp4 (Lean.mkConst ``OptFlatCfg.ifOptFlat) (Lean.mkConst ``Bool.true)
        lAsE lRsE m2C)) m3a0C
  let hM3a1 ← addTcPrivEq (pfxNs ++ `hm3a1) tfMidTy
    (appF ``OptFlatValue.foldFlat lAsE lRsE (appF ``OptFlatCfg.deadLoadElimFlat lAsE lRsE
      (Lean.mkApp2 (Lean.mkConst ``assumeElimFlat) lRsE m3a0C))) m3aC
  let hM3aPf := Lean.mkAppN (Lean.mkConst ``midStage_m3a_eq)
    #[lAsE, lRsE, m2C, m3a0C, m3aC, Lean.mkConst hM3a0, Lean.mkConst hM3a1]
  let hM3c ← addTcPrivEq (pfxNs ++ `hm3c) tfMidTy
    (Lean.mkApp3 (Lean.mkConst ``stagedCopyWiden) ltE lRsE m3aC) m3cC
  let hM3bS ← addTcPrivEq (pfxNs ++ `hm3bs) tfMidTy
    (Lean.mkApp4 (Lean.mkConst ``addrRangeOptFlatWith)
      (Lean.mkApp (Lean.mkConst ``LegalTarget.foldAddrDisp) ltE) lAsE lRsE m3cC) m3bC
  let hM3bPf := Lean.mkAppN (Lean.mkConst ``stagedCopyWidenAddrRange_eq)
    #[ltE, lAsE, lRsE, m3aC, m3cC, m3bC, Lean.mkConst hM3c, Lean.mkConst hM3bS]
  let hM3 ← addTcPrivEq (pfxNs ++ `hm3) tfMidTy (appF ``OptFlatValue.gvnFlat lAsE lRsE m3bC) m3C
  let hM4a0 ← addTcPrivEq (pfxNs ++ `hm4a0) tfMidTy (appF ``stagedLicm lAsE lRsE m3C) m4a0C
  let hM4aS ← addTcPrivEq (pfxNs ++ `hm4as) tfMidTy
    (Lean.mkApp4 (Lean.mkConst ``dcePFlatCfg) (Lean.mkConst ``OptConfig.o2) lAsE lRsE m4a0C) m4aC
  let hM4aPf := Lean.mkAppN (Lean.mkConst ``stagedLicmDce_eq)
    #[lAsE, lRsE, m3C, m4a0C, m4aC, Lean.mkConst hM4a0, Lean.mkConst hM4aS]
  let hM4 ← addTcPrivEq (pfxNs ++ `hm4) tfMidTy (appF ``stagedLoopRot lAsE lRsE m4aC) m4C
  let (m5aC, hM5a, m5a) ← match prePc5a? with
    | some (tfi, preNs) =>
      if tfi == fi && usePre then
        pure (Lean.mkConst (preNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_m5a"),
          preNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_hpc5a", pathCondOptFlat lAs m4)
      else emitTcPathCondTree (pfxNs ++ `pc5a) lAs lAsE lRsE tfMidTy m4C m4
    | none => emitTcPathCondTree (pfxNs ++ `pc5a) lAs lAsE lRsE tfMidTy m4C m4
  let (ctMid, ctChg) := stagedCondThreadOnce1 lAs m5a
  let m5b := if ctChg then stagedCondThreadOnce2 lAs ctMid else ctMid
  let m5c0 := dcePFlatCfg OptConfig.o2 lAs (OptFlatValue.foldFlat lAs m5b)
  let m5c := stagedTailDupOnly lAs m5c0
  let m5f := lateTailCleanFlat lAs m5c
  let m5 := mergeRetsFlat m5f
  let ctMidC ← defM "ctm" ctMid
  let m5bC ← if ctChg then defM "m5b" m5b else pure ctMidC
  let m5c0C ← defM "m5c0" m5c0; let m5cC ← defM "m5c" m5c
  let m5fC ← defM "m5f" m5f; let m5C ← defM "m5" m5
  let ctPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tfMidTy boolTy
  let hCt1 ← addTcPrivEq (pfxNs ++ `hct1) ctPairTy (appF ``stagedCondThreadOnce1 lAsE lRsE m5aC)
    (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tfMidTy boolTy ctMidC (Lean.toExpr ctChg))
  let hM5bPf ← if ctChg then
    let hCt2 ← addTcPrivEq (pfxNs ++ `hct2) tfMidTy
      (appF ``stagedCondThreadOnce2 lAsE lRsE ctMidC) m5bC
    pure <| Lean.mkAppN (Lean.mkConst ``condThreadPassFlat_eq_true)
      #[lAsE, lRsE, m5aC, ctMidC, m5bC, Lean.mkConst hCt1, Lean.mkConst hCt2]
  else
    pure <| Lean.mkAppN (Lean.mkConst ``condThreadPassFlat_eq_false)
      #[lAsE, lRsE, m5aC, ctMidC, Lean.mkConst hCt1]
  let hM5c0 ← addTcPrivEq (pfxNs ++ `hm5c0) tfMidTy
    (Lean.mkApp4 (Lean.mkConst ``dcePFlatCfg) (Lean.mkConst ``OptConfig.o2) lAsE lRsE
      (appF ``OptFlatValue.foldFlat lAsE lRsE m5bC)) m5c0C
  let hM5c1 ← addTcPrivEq (pfxNs ++ `hm5c1) tfMidTy
    (appF ``stagedTailDupOnly lAsE lRsE m5c0C) m5cC
  let hM5cPf := Lean.mkAppN (Lean.mkConst ``stagedTailDup_eq)
    #[lAsE, lRsE, m5bC, m5c0C, m5cC, Lean.mkConst hM5c0, Lean.mkConst hM5c1]
  let hM5 ← addTcPrivEq (pfxNs ++ `hm5) tfMidTy
    (Lean.mkApp2 (Lean.mkConst ``mergeRetsFlat) lRsE m5fC) m5C
  let mf : TFlatFn := ⟨ef.name, lAs, lRs, m5⟩
  let mfC := Lean.mkConst (← addTcPrivDef (pfxNs ++ `mf) flatTy
    (Lean.mkApp4 (Lean.mkConst ``TFlatFn.mk) (Lean.toExpr tf.name) lAsE lRsE m5C))
  let hMfPf ← emitSfSccShardMidTail pfxNs ltE lAs lAsE lRsE tfMidTy efC m0C m1C m2aC m2bC m2C
    m3aC m3bC m3C m4aC m4C m5aC m5bC m5cC m5fC m5C hM0 hM1 hM2a hM2b hM2 hM3 hM4 hM5a hM5
    hM3aPf hM3bPf hM4aPf hM5bPf hM5cPf m5c
  let hMfNm ← addTcPrivThm (pfxNs ++ `hmf)
    (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) flatTy
      (Lean.mkApp2 (Lean.mkConst ``midStageFlatTables) ltE efC) mfC) hMfPf
  let h := Spill.hints I mf.toFn []
  let ext := TFlat.ext mf.body
  let h0C := Lean.mkConst (← addTcPrivDef (pfxNs ++ `h0) hintTy (Lean.toExpr h))
  let extLit := Lean.mkApp4 (Lean.mkConst ``Rega.Ext.mk)
    (InlineMeta.listSigToExpr ext.callees) (InlineMeta.listSymToExpr ext.exits)
    (Lean.toExpr ext.hasStackAlloc) (Lean.toExpr ext.hasCallInd)
  let extC := Lean.mkConst (← addTcPrivDef (pfxNs ++ `ext) extTy extLit)
  let hExt ← addTcPrivEq (pfxNs ++ `hext) extTy
    (Lean.mkApp2 (Lean.mkConst ``TFlat.ext) lRsE
      (Lean.mkApp (Lean.mkConst ``TFlatFn.body) mfC)) extC
  let hFtbls ← addTcPrivEq (pfxNs ++ `hftbls) listTblTy
    (Lean.mkApp2 (Lean.mkConst ``TFlat.tables) lRsE
      (Lean.mkApp (Lean.mkConst ``TFlatFn.body) mfC)) nilTblE
  let hLow ← addTcPrivEq (pfxNs ++ `hlow) excCodeTy
    (Lean.mkApp5 (Lean.mkConst ``Rega.lowerFlatFnTables) isaE h0C extC mfC nilTblE)
    (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) listDirTy codeE)
  let hPostE := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) listDirTy codeE
  let emitFinish (bndPfx : String) (isPlain : Bool) : CoreM Unit := do
    let bndExtCE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_ext")
    let fnsPfx := if isAcyc then pfx else bndPfx
    let bndFnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{fnsPfx}_f{fi}_fns")
    let bndThmNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_cm"
    let hbndKey := if isPlain then `hbnd_plain else `hbnd
    if isAcyc then
      let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_bnds")
      let flatListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_flat")
      let bndNatE := Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
        (Lean.mkApp3 (Lean.mkConst ``List.headD [.zero]) tys.symNatTy bndsE
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy tys.natTy
            (Lean.toExpr tf.name) (Lean.mkNatLit 0)))
      let optNatTy := Lean.mkApp (Lean.mkConst ``Option [.zero]) tys.natTy
      let hBnd ← addTcPrivEq (pfxNs ++ hbndKey) optNatTy
        (Lean.mkAppN (Lean.mkConst ``checkAndBoundExtTables)
          #[isaE, raE, exitsE, nXE, bndExtCE, h0C, extC, nilTblE])
        (Lean.mkApp2 (Lean.mkConst ``Option.some [.zero]) tys.natTy bndNatE)
      let hMfW := Lean.mkApp4 (Lean.mkConst ``tcMidStageWithTablesNil)
        ltE efC mfC (Lean.mkConst hMfNm)
      let flatPf := Lean.mkAppN (Lean.mkConst ``tcCompileAcycSingle)
        #[isaE, ltE, raE, bndExtCE, exitsE, nXE, f0C, efC, mfC, h0C, extC, codeE, codeE, bndNatE,
          Lean.mkConst hWf, Lean.mkConst hEfNm, Lean.mkConst hSupp, hMfW,
          Lean.mkConst hExt, Lean.mkConst hFtbls, Lean.mkConst hLow, Lean.mkConst hBnd, hPostE]
      let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux)
        #[isaE, ltE, raE, bndExtCE, exitsE, nXE, nilTblE, bndFnsE, hintsListE]
      let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
        (Lean.mkConst ``String) okPairTy
        (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy codeE bndsE)
      let hFnsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) tys.listFnTy bndFnsE
      let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux_of_flat_eq)
        #[isaE, ltE, raE, bndExtCE, exitsE, nXE, nilTblE, bndFnsE, flatListE, hintsListE,
          codeE, bndsE, hFnsEq, flatPf]
      addCertThm bndThmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excAcycTy cmLhs cmRhs) fullPf
    else
      let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_recSigs")
      let mfNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_mf")
      let meNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_me")
      let fbfE := Lean.mkApp3 (Lean.mkConst ``FlatBudgetFn.mk) f0C mfNE meNE
      let fbfsE := InlineMeta.mkListLit .zero (Lean.mkConst ``FlatBudgetFn) [fbfE]
      let fakeFnE := Lean.mkApp (Lean.mkConst ``tcDummyHltFn)
        (Lean.mkApp (Lean.mkConst ``TFlatFn.name) f0C)
      let fakeBfnE := Lean.mkApp3 (Lean.mkConst ``BudgetFn.mk) fakeFnE mfNE meNE
      let hBnd ← addTcPrivEq (pfxNs ++ hbndKey) boolTy
        (Lean.mkAppN (Lean.mkConst ``checkAndBoundBudgetRecExtTables)
          #[isaE, raE, recSigsE, bndExtCE, exitsE, nXE, h0C, extC, nilTblE, fakeBfnE])
        (Lean.mkConst ``Bool.true)
      let flatPf := Lean.mkAppN (Lean.mkConst ``tcCompileBudgetSingle)
        #[isaE, ltE, raE, recSigsE, bndExtCE, exitsE, nXE, fbfE, efC, mfC, h0C, extC, codeE, codeE,
          Lean.mkConst hWf, Lean.mkConst hEfNm, Lean.mkConst hSupp, Lean.mkConst hMfNm,
          Lean.mkConst hExt, Lean.mkConst hFtbls, Lean.mkConst hLow, Lean.mkConst hBnd, hPostE]
      let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp)
        #[isaE, ltE, raE, recSigsE, bndExtCE, exitsE, nXE, nilTblE, bndFnsE, hintsListE]
      let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
        (Lean.mkConst ``String) listDirTy codeE
      let bfnTy := Lean.mkConst ``BudgetFn
      let hBfsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one])
        (Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy) bndFnsE
      let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp_of_flat_eq)
        #[isaE, ltE, raE, recSigsE, bndExtCE, exitsE, nXE, nilTblE, bndFnsE, fbfsE, hintsListE,
          codeE, hBfsEq, flatPf]
      addCertThm bndThmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy cmLhs cmRhs) fullPf
  let _ := (extCE, fnsE, thmNm)
  emitFinish pfx false
  emitFinish (pfx ++ "Plain") true

/-- Emit staged SCC shard theorems `{pfx}_f{fi}_cm` AND `{pfx}Plain_f{fi}_cm` for all `fi` with
`sfTcShardOf fi == shardIdx` reusing `hWf..hLow` ONCE per function! -/
def emitSfSccShardStaged (planNs : Lean.Name) (pfx : String) (isaName ltName : Lean.Name)
    (I : Isa) [Lean.ToExpr I.Hints] (lt : LegalTarget) (raBytes : Nat)
    (fns : List Fn) (shardIdx : Nat) (prePc5a? : Option (Nat × Lean.Name) := none) :
    CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let isaE := Lean.mkConst isaName
  let ltE := Lean.mkConst ltName
  let raE := Lean.mkNatLit raBytes
  let sccs := sccOrder fns
  let mut flatIdx : Nat := 0
  let mut ci : Nat := 0
  let mut work : Array (Nat × Nat × Bool × TFlatFn) := #[]
  for scc in sccs do
    let isAcyc := (classifyScc scc).isAcyc
    for f in scc do
      let fi := flatIdx
      flatIdx := flatIdx + 1
      if sfTcShardOf fi == shardIdx then
        work := work.push (fi, ci, isAcyc, reifyFn f)
    ci := ci + 1
  withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false }) do
  liftCoreM <| Lean.withOptions (fun o => Lean.Elab.async.set o false) do
    for (fi, ci, isAcyc, tf) in work do
      Lean.Core.withCurrHeartbeats do
        emitSfSccShardOneStaged ns planNs pfx isaE ltE raE I lt fi ci isAcyc tf prePc5a?

/-! ## 2. Dual-Budget Tarjan-SCC Plan & Assembler (`ModeV` + `Plain`, Single `AllCode`!) -/

private def runSfSccBoundPass (tag : String) (I : Isa) (raBytes maxB sccB : Nat)
    (extBounds : List (SigEntry × Nat))
    (flatSccs : List (Bool × List (TFlatFn × SigEntry × List SigEntry)))
    (lowerMap : Std.HashMap String (I.Hints × Rega.Ext × List CallTable × Nat × List I.Directive)) :
    CommandElabM (Array (Bool × List (SigEntry × Nat) × List SigEntry ×
        Array (TFlatFn × Nat × Nat × Nat)) × List (TFlatFn × Nat × Nat)) := do
  let mut acc : List (SigEntry × Nat) := extBounds
  let mut chunkPlans :
      Array (Bool × List (SigEntry × Nat) × List SigEntry ×
        Array (TFlatFn × Nat × Nat × Nat)) := #[]
  let mut allItemsRev : List (TFlatFn × Nat × Nat) := []
  for (isAcyc, entries) in flatSccs do
    let ext0 := acc
    let recSigs := if isAcyc then [] else entries.map (·.2.1)
    let mut cEntriesRev := []
    for (tf, legSig, cals) in entries do
      let some (h, ext, ftbls, effF, _) := lowerMap.get? tf.name
        | throwError "{tag}: missing lowered {tf.name}"
      let maxF := effF + raBytes
      let minE ← match tightExtMinEntry effF raBytes recSigs acc cals with
        | some v => pure v
        | none => throwError "{tag}/{tf.name}: tightExtMinEntry failed"
      let acycB ← if isAcyc then
        match checkAndBoundExtTables I raBytes [] 0 ext0 h ext ftbls with
        | some b =>
          if b > maxB then throwError "{tag}/{tf.name}: acyclic bound {b} > {maxB}"
          pure b
        | none => throwError "{tag}/{tf.name}: checkAndBoundExtTables failed"
      else
        let fakeBfn : BudgetFn := ⟨tcDummyHltFn tf.name, maxF, minE⟩
        if !checkAndBoundBudgetRecExtTables I raBytes recSigs ext0 [] 0 h ext ftbls fakeBfn then
          throwError "{tag}/{tf.name}: checkAndBoundBudgetRecExtTables failed"
        if minE > sccB then
          throwError "{tag}/{tf.name}: cyclic minEntry {minE} > {sccB}"
        pure minE
      cEntriesRev := (tf, maxF, minE, acycB) :: cEntriesRev
      allItemsRev := (tf, maxF, minE) :: allItemsRev
      if isAcyc then acc := (legSig, acycB) :: acc
    if !isAcyc then
      for s in recSigs do acc := (s, sccB) :: acc
    chunkPlans := chunkPlans.push (isAcyc, ext0, recSigs, cEntriesRev.reverse.toArray)
  pure (chunkPlans, allItemsRev.reverse)

/-- Condense `lkSfTcEngineSccMod` ONCE in parallel and emit BOTH Mode-V (`{pfx}*`) and Plain
(`{pfx}Plain*`) bound/ext/`BudgetMod` definitions sharing the EXACT SAME `Mat`, `FlatFns`,
`f{fi}_hints`, `f{fi}_code`, `c{ci}_code`, and `AllCode`! -/
def emitSfSccPlanDual (pfx : String) (isaName ltName modName : Lean.Name)
    (I : Isa) [Lean.ToExpr I.Hints] [Lean.ToExpr I.Directive]
    (lt : LegalTarget) (raBytes maxB sccB maxBPlain sccBPlain : Nat)
    (extBounds plainExtBounds : List (SigEntry × Nat)) (fns : List Fn) : CommandElabM Unit := do
  let sccs := sccOrder fns
  let flatSccs : List (Bool × List (TFlatFn × SigEntry × List SigEntry)) :=
    sccs.map fun scc =>
      let isAcyc := (classifyScc scc).isAcyc
      let entries := scc.map fun f =>
        let tf := reifyFn f
        let legSig : SigEntry := (f.name, lt.legalSig f.as, lt.legalSig f.rs)
        let cals : List SigEntry := f.callees.map fun s =>
          (s.1, lt.legalSig s.2.1, lt.legalSig s.2.2)
        (tf, legSig, cals)
      (isAcyc, entries)
  let allTfs := flatSccs.flatMap fun p => p.2.map (·.1)
  let lowerTasks := allTfs.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    if !ef.supportsSourceTables lt then Except.error s!"{pfx}/{tf.name}: unsupported op"
    else
      let mf := midStageFlatTables lt ef
      let h := Spill.hints I mf.toFn []
      let ext := TFlat.ext mf.body
      let ftbls := TFlat.tables mf.body
      match Rega.lowerFlatFnTables I h ext mf ftbls with
      | .ok code => .ok (tf.name, h, ext, ftbls, Rega.effFrame I h ext ftbls, code)
      | .error e => .error s!"{pfx}/{tf.name}: {e}"
  let mut lowerMap :
      Std.HashMap String (I.Hints × Rega.Ext × List CallTable × Nat × List I.Directive) := {}
  for t in lowerTasks do
    match t.get with
    | .error e => throwError "{e}"
    | .ok (nm, h, ext, ftbls, fr, code) =>
      lowerMap := lowerMap.insert nm (h, ext, ftbls, fr, code)
  let (chunkPlansMv, itemsMv) ←
    runSfSccBoundPass pfx I raBytes maxB sccB extBounds flatSccs lowerMap
  let plainPfx := pfx ++ "Plain"
  let (chunkPlansPl, itemsPl) ←
    runSfSccBoundPass plainPfx I raBytes maxBPlain sccBPlain plainExtBounds flatSccs lowerMap
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := tys.fnTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := tys.listFnTy
  let listBfnTy := Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy
  let bmodTy := Lean.mkConst ``LeanQbe.T.BudgetModule
  let isaE := Lean.mkConst isaName
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let hintsElemTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let listHintsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) hintsElemTy
  let dirElemTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirElemTy
  let _ := ltName
  liftCoreM do
    let (fl, fn) ← InlineMeta.emitMatFnDefs (ns ++ Lean.Name.mkSimple s!"{pfx}Mat")
      (itemsMv.map (·.1)) false
    let flatConsts := fl.toArray
    let fnConsts := fn.toArray
    let flatFnsNm := ns ++ Lean.Name.mkSimple s!"{pfx}FlatFns"
    addCertDef flatFnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy fl) false
    let emitBMod (bp : String) (items : List (TFlatFn × Nat × Nat)) : CoreM Unit := do
      let bfnExprs := (fn.zip items).map fun (fnE, (_, mf, me)) =>
        Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.BudgetFn.mk) fnE (Lean.mkNatLit mf) (Lean.mkNatLit me)
      let bmodNm := ns ++ Lean.Name.mkSimple s!"{bp}BudgetMod"
      let bmodVal := Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.BudgetModule.mk)
        (InlineMeta.mkListLit .one bfnTy bfnExprs)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) (Lean.mkConst modName))
        exitsE (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
      addCertDef bmodNm bmodTy bmodVal false
      let modFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.BudgetModule.toModule) (Lean.mkConst bmodNm))
      let mapFlatE := Lean.mkApp4 (Lean.mkConst ``List.map [.zero, .one])
        flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst flatFnsNm)
      addKernelEqThm (ns ++ Lean.Name.mkSimple s!"{bp}BudgetMod_fns_flat_eq")
        listFnTy modFnsE mapFlatE .one
    emitBMod pfx itemsMv
    emitBMod plainPfx itemsPl
    let mut flatIdx : Nat := 0
    let mut metaList : List (Bool × Nat) := []
    let mut fnMetaList : List (Bool × Nat) := []
    let mut chunkCodeExprs : List Lean.Expr := []
    for ci in [:chunkPlansMv.size] do
      let (isAcyc, ext0Mv, recSigs, cEntriesMv) := chunkPlansMv[ci]!
      let (_, ext0Pl, _, cEntriesPl) := chunkPlansPl[ci]!
      metaList := metaList ++ [(isAcyc, cEntriesMv.size)]
      addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_ext") tys.listExtTy
        (Lean.toExpr ext0Mv) false
      addCertDef (ns ++ Lean.Name.mkSimple s!"{plainPfx}_c{ci}_ext") tys.listExtTy
        (Lean.toExpr ext0Pl) false
      if !isAcyc then
        addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_recSigs") tys.listSigTy
          (Lean.toExpr recSigs) false
      let mut subCodeConsts : List Lean.Expr := []
      for ei in [:cEntriesMv.size] do
        let (tf, mf, meMv, acycBMv) := cEntriesMv[ei]!
        let (_, _, mePl, acycBPl) := cEntriesPl[ei]!
        let some (h, _, _, _, code) := lowerMap.get? tf.name | unreachable!
        let fi := flatIdx
        flatIdx := flatIdx + 1
        fnMetaList := fnMetaList ++ [(isAcyc, ci)]
        let flatC := flatConsts[fi]!
        let fnC := fnConsts[fi]!
        let pfxS := s!"{pfx}_f{fi}"
        let plS := s!"{plainPfx}_f{fi}"
        let codeNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_code")
        addCertDef (ns ++ Lean.Name.mkSimple (pfxS ++ "_hints")) listHintsTy (Lean.toExpr [h]) false
        addChunkedCodeDef codeNm dirElemTy (code.map Lean.toExpr) 256
        subCodeConsts := subCodeConsts ++ [Lean.mkConst codeNm]
        if isAcyc then
          addCertDef (ns ++ Lean.Name.mkSimple (pfxS ++ "_fns")) listFnTy
            (InlineMeta.mkListLit .one fnTy [fnC]) false
          addCertDef (ns ++ Lean.Name.mkSimple (pfxS ++ "_flat")) listFlatTy
            (InlineMeta.mkListLit .zero flatTy [flatC]) false
          addCertDef (ns ++ Lean.Name.mkSimple (pfxS ++ "_bnds")) tys.listBoundsTy
            (Lean.toExpr [(tf.name, acycBMv)]) true
          addCertDef (ns ++ Lean.Name.mkSimple (plS ++ "_bnds")) tys.listBoundsTy
            (Lean.toExpr [(tf.name, acycBPl)]) true
        else
          let mfNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_mf")
          let meMvNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_me")
          let mePlNm := ns ++ Lean.Name.mkSimple (plS ++ "_me")
          addCertDef mfNm tys.natTy (Lean.mkNatLit mf) false
          addCertDef meMvNm tys.natTy (Lean.mkNatLit meMv) false
          addCertDef mePlNm tys.natTy (Lean.mkNatLit mePl) false
          let bfnMv := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.BudgetFn.mk)
            fnC (Lean.mkConst mfNm) (Lean.mkConst meMvNm)
          let bfnPl := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.BudgetFn.mk)
            fnC (Lean.mkConst mfNm) (Lean.mkConst mePlNm)
          addCertDef (ns ++ Lean.Name.mkSimple (pfxS ++ "_fns")) listBfnTy
            (InlineMeta.mkListLit .one bfnTy [bfnMv]) false
          addCertDef (ns ++ Lean.Name.mkSimple (plS ++ "_fns")) listBfnTy
            (InlineMeta.mkListLit .one bfnTy [bfnPl]) false
      if isAcyc then
        chunkCodeExprs := chunkCodeExprs ++ subCodeConsts
      else
        let cCodeNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_code"
        addCertDef cCodeNm listDirTy (foldAppendNilExprs .zero dirElemTy subCodeConsts) true
        chunkCodeExprs := chunkCodeExprs ++ [Lean.mkConst cCodeNm]
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}AllCode") listDirTy
      (foldAppendNilExprs .zero dirElemTy chunkCodeExprs) true
    let metaElemTy :=
      Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) (Lean.mkConst ``Bool) (Lean.mkConst ``Nat)
    let metaListTy := Lean.mkApp (Lean.mkConst ``List [.zero]) metaElemTy
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}PlanMeta") metaListTy (Lean.toExpr metaList) true
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}PlanFnMeta") metaListTy
      (Lean.toExpr fnMetaList) true

/-- Assemble a `LinkedCertSccTables` certificate `{bndPfx}SccCert` sharing `{codePfx}_f{fi}_code`
and `{codePfx}AllCode`, proving `{bndPfx}SccCert_code_eq : {bndPfx}SccCert.code = {codePfx}AllCode`!
-/
def emitSfSccAssembleDual (planNs : Lean.Name) (codePfx bndPfx : String) (shardOf : Nat → Lean.Name)
    (targName isaName layoutName ltName clName ext0TopName extSigsTopName expBoundsTopName :
      Lean.Name)
    (raBytes maxB : Nat) (planMeta : List (Bool × Nat)) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let fnTy := tys.fnTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listFnTy := tys.listFnTy
  let targE := Lean.mkConst targName
  let isaE := Lean.mkConst isaName
  let layoutE := Lean.mkConst layoutName
  let ltE := Lean.mkConst ltName
  let clE := Lean.mkConst clName
  let raE := Lean.mkNatLit raBytes
  let maxBE := Lean.mkNatLit maxB
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let tblTy := Lean.mkConst ``LeanQbe.T.CallTable
  let tablesE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tblTy
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let ext0TopE := Lean.mkConst ext0TopName
  let extSigsTopE := Lean.mkConst extSigsTopName
  let expBoundsTopE := Lean.mkConst expBoundsTopName
  let chunkTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables)
    #[targE, ltE, tablesE, exitsE, nXE]
  let mut flatIdx : Nat := 0
  let mut ci : Nat := 0
  let mut chunkEntries : Array Lean.Expr := #[]
  let mut chunkSuppInfos :
      Array (Bool × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr ×
        Lean.Expr × Lean.Expr × Lean.Expr)) := #[]
  for (isAcyc, nLeaves) in planMeta do
    let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_ext")
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_c{ci}_recSigs")
    if isAcyc then
      let fi := flatIdx
      flatIdx := flatIdx + 1
      let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_fns")
      let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_hints")
      let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_code")
      let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_bnds")
      let cmE := Lean.mkConst (shardOf fi ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_cm")
      let metaNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_meta"
      let compNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_comp"
      let compE ← liftCoreM do
        let fnNamesE := Lean.mkApp4 (Lean.mkConst ``List.map [.one, .zero])
          fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) fnsE
        let metaLhs := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.checkChunkTablesBounds)
          bndsE fnNamesE maxBE
        addKernelEqThm metaNm boolTy metaLhs trueE .zero
        let compTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables)
          #[targE, ltE, tablesE, exitsE, nXE]
        let compVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileChunkTablesLit)
          #[targE, ltE, tablesE, extE, exitsE, nXE,
            fnsE, hintsE, maxBE, codeE, bndsE, cmE, Lean.mkConst metaNm]
        addCertDef compNm compTy compVal false
        pure (Lean.mkConst compNm)
      let chE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.acyc)
        #[targE, ltE, tablesE, exitsE, nXE, compE]
      chunkEntries := chunkEntries.push chE
      chunkSuppInfos := chunkSuppInfos.push
        (true, compE, #[(fnsE, compE, compE, compE, compE, compE, compE)])
    else
      let subTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.RecBudgetSubChunkTables)
        #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE]
      let mut subConsts : List Lean.Expr := []
      let mut leafInfos := #[]
      for li in [:nLeaves] do
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_fns")
        let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_hints")
        let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}_f{fi}_code")
        let cmE := Lean.mkConst (shardOf fi ++ Lean.Name.mkSimple s!"{bndPfx}_f{fi}_cm")
        let subNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_l{li}_sub"
        liftCoreM do
          let auxEq :=
            Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleBudgetRecTablesAux_of_supp)
            #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE,
              fnsE, hintsE, codeE, cmE]
          let subVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.RecBudgetSubChunkTables.mk)
            #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE, fnsE, hintsE, codeE, auxEq]
          addCertDef subNm subTy subVal false
        subConsts := subConsts ++ [Lean.mkConst subNm]
        leafInfos := leafInfos.push
          (recSigsE, extE, fnsE, hintsE, codeE, cmE, Lean.mkConst subNm)
      let scsNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_scs"
      let chkNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_chk"
      let chunkNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}_c{ci}_chunk"
      liftCoreM do
        addCertDef scsNm (Lean.mkApp (Lean.mkConst ``List [.one]) subTy)
          (InlineMeta.mkListLit .one subTy subConsts) false
        let chkLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkRecBudgetSubchunksTables)
          #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE,
            maxBE, expBoundsTopE, Lean.mkConst scsNm]
        addKernelEqThm chkNm boolTy chkLhs trueE .zero
        let chVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.ofBudgetRecSubchunks)
          #[targE, ltE, tablesE, exitsE, nXE, recSigsE, extE,
            maxBE, expBoundsTopE, Lean.mkConst scsNm, Lean.mkConst chkNm]
        addCertDef chunkNm chunkTy chVal false
      chunkEntries := chunkEntries.push (Lean.mkConst chunkNm)
      chunkSuppInfos := chunkSuppInfos.push (false, Lean.mkConst chunkNm, leafInfos)
    ci := ci + 1
  let chunksNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}Scc_chunks"
  let linkCheckNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}Scc_linkCheck"
  let callsCheckNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}Scc_callsCheck"
  let bmodE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{bndPfx}BudgetMod")
  let modE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.BudgetModule.toModule) bmodE
  let modFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) modE
  let sccFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksFnsTables)
    #[targE, ltE, tablesE, exitsE, nXE, Lean.mkConst chunksNm]
  let fnsEqNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}Scc_fnsEq"
  liftCoreM do
    addCertDef chunksNm (Lean.mkApp (Lean.mkConst ``List [.one]) chunkTy)
      (InlineMeta.mkListLit .one chunkTy chunkEntries.toList) false
    let linkLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkLinkSccListTables)
      #[targE, layoutE, ltE, tablesE, exitsE, nXE, ext0TopE, Lean.mkConst chunksNm]
    addKernelEqThm linkCheckNm boolTy linkLhs trueE .zero
    let callsLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkChunksCallsTables)
      #[targE, ltE, tablesE, nXE, exitsE, extSigsTopE, Lean.mkConst chunksNm]
    addKernelEqThm callsCheckNm boolTy callsLhs trueE .zero
    addKernelEqThm fnsEqNm listFnTy modFnsE sccFnsE .one
  let mut suppProof := Lean.mkApp (Lean.mkConst ``LeanQbe.T.supportsTablesAll_nil) ltE
  let mut maxBProof := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksMaxBoundTables_nil)
    #[targE, ltE, tablesE, exitsE, nXE, maxBE]
  let mut restFnsE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) fnTy
  let mut restChunksE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) chunkTy
  let nCh := chunkSuppInfos.size
  for revIdx in [:nCh] do
    let i := nCh - 1 - revIdx
    let (isAcyc, objE, leafInfos) := chunkSuppInfos[i]!
    let chunkVal := chunkEntries[i]!
    if isAcyc then
      let fnsE := leafInfos[0]!.1
      let acycSupp :=
        Lean.mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables.supportsSourceTables)
        #[targE, ltE, tablesE, exitsE, nXE, objE]
      suppProof := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_append_pred)
        ltE fnsE restFnsE acycSupp suppProof
      restFnsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) fnTy fnsE restFnsE
    else
      let mut curItemsE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) bfnTy
      let mut curSupp := Lean.mkApp (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_nil) ltE
      let nL := leafInfos.size
      for sRev in [:nL] do
        let (recSigsE, extE, leafBfsE, leafHintsE, leafCodeE, leafCmE, _) :=
          leafInfos[nL - 1 - sRev]!
        let leafSupp := Lean.mkAppN
          (Lean.mkConst ``LeanQbe.T.supportsTablesAll_of_compileModuleBudgetRecTablesAuxSupp)
          #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE,
            leafBfsE, leafHintsE, leafCodeE, leafCmE]
        curSupp := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_append)
          ltE leafBfsE curItemsE leafSupp curSupp
        curItemsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) bfnTy leafBfsE curItemsE
      let scsSupp := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_leaf)
        ltE curItemsE curSupp
      let chunkFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.fns)
        #[targE, ltE, tablesE, exitsE, nXE, objE]
      suppProof := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_append_pred)
        ltE chunkFnsE restFnsE scsSupp suppProof
      restFnsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) fnTy chunkFnsE restFnsE
    maxBProof := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksMaxBoundTables_cons)
      #[targE, ltE, tablesE, exitsE, nXE, maxBE, chunkVal, restChunksE,
        Lean.mkApp (Lean.mkConst ``Nat.le_refl) maxBE, maxBProof]
    restChunksE := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) chunkTy chunkVal restChunksE
  let (suppAllTy, suppAllVal, maxBLeProp) ← liftTermElabM do
    let sVal ← Lean.Meta.mkAppM ``LeanQbe.T.supportsTablesAll_of_eq
      #[Lean.mkConst fnsEqNm, suppProof]
    let lhs ← Lean.Meta.mkAppM ``LeanQbe.T.sccChunksMaxBoundTables #[Lean.mkConst chunksNm]
    pure (← Lean.instantiateMVars (← Lean.Meta.inferType sVal),
      ← Lean.instantiateMVars sVal,
      ← Lean.instantiateMVars (← Lean.Meta.mkAppM ``LE.le #[lhs, maxBE]))
  liftCoreM do
    let suppAllNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}Scc_suppAll"
    let maxBLeNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}Scc_maxBLe"
    addCertThm suppAllNm suppAllTy suppAllVal
    addCertThm maxBLeNm maxBLeProp maxBProof
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables)
      #[targE, layoutE, ltE, clE, modE, tablesE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE]
    let certVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables.ofNil)
      #[targE, layoutE, ltE, clE, modE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE,
        Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst callsCheckNm,
        Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
    let certNm := ns ++ Lean.Name.mkSimple s!"{bndPfx}SccCert"
    addCertDef certNm certTy certVal false
    let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
    let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
    let certCodeE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables.code)
      #[targE, layoutE, ltE, clE, modE, tablesE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE,
        Lean.mkConst certNm]
    let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{codePfx}AllCode")
    let certCodeTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy certCodeE allCodeE
    let certCodePrf := Lean.mkApp2 (Lean.mkConst ``List.append_nil [.zero]) dirTy allCodeE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{bndPfx}SccCert_code_eq") certCodeTy certCodePrf

/-! ## 3. Code-Sharing `DirectCertGen` Sub-Plan, Sub-Shard, & Sub-Assembler -/

/-- Emit a single-group `DirectCertGen` sub-plan `{dstPfx}` reusing `{srcPfx}Mat`, `{srcPfx}_h*`,
and `{srcPfx}_c*` at exact indices `srcIdxs` (ZERO duplicated machine code or ASTs!). -/
def emitDirectSubPlan (srcPfx dstPfx : String) (isaName ext0Name : Lean.Name)
    (extsExpr : Lean.Expr) (I : Isa) (ctx : CompileCtx) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (fns : List Fn) (srcIdxs : List Nat) (maxBound : Nat) :
    CommandElabM Unit := do
  if fns.length != srcIdxs.length then
    throwError "{dstPfx}: fns.length {fns.length} != srcIdxs.length {srcIdxs.length}"
  let hintsList := fns.map fun f => Spill.hints I f []
  let mut extAcc := ext0
  let mut bndsRev : List (SigEntry × Nat) := []
  for (f, h) in fns.zip hintsList do
    match compileModuleGenDirectAux ctx I raBytes extAcc [] 0 [f] [h] with
    | .ok (_, [(_, b)]) =>
      if b > maxBound then
        throwError "{dstPfx}/{f.name}: bound {b} > {maxBound}"
      bndsRev := (f.sig, b) :: bndsRev
      extAcc := (f.sig, b) :: extAcc
    | .ok _ => throwError "{dstPfx}/{f.name}: unexpected bounds shape"
    | .error e => throwError "{dstPfx}/{f.name}: {e}"
  let bndsList := bndsRev.reverse
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
  let isaE := Lean.mkConst isaName
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let listHintsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) hintsTy
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let srcMatNs := ns ++ Lean.Name.mkSimple s!"{srcPfx}Mat"
  let srcIdxArr := srcIdxs.toArray
  liftCoreM do
    addCertDef (ns ++ Lean.Name.mkSimple s!"{dstPfx}_ext0") tys.listExtTy
      (Lean.mkConst ext0Name) false
    let mut bConsts : Array Lean.Expr := #[]
    for ((fsig, b), k) in bndsList.zipIdx do
      let bNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_b{k}"
      let extNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_ext{k}"
      let extNextNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_ext{k + 1}"
      addCertDef bNm tys.natTy (Lean.mkNatLit b) true
      let pairE := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
        tys.sigTy tys.natTy (Lean.toExpr fsig) (Lean.mkConst bNm)
      let nextExt := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero])
        extPairTy pairE (Lean.mkConst extNm)
      addCertDef extNextNm tys.listExtTy nextExt false
      bConsts := bConsts.push (Lean.mkConst bNm)
    let mut sfl := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) flatTy
    let mut sf := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
    let mut sh := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
    let mut sc := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
    let mut sb := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
    let n := srcIdxArr.size
    for revI in [:n] do
      let k := n - 1 - revI
      let sIdx := srcIdxArr[k]!
      let fNameLit := Lean.toExpr (fns[k]?.map Fn.name |>.getD "")
      let flC := Lean.mkConst (srcMatNs ++ `flat ++ Lean.Name.mkSimple s!"f{sIdx}")
      let fnC := Lean.mkConst (srcMatNs ++ `fn ++ Lean.Name.mkSimple s!"f{sIdx}")
      let hC := Lean.mkConst (ns ++ Lean.Name.mkSimple s!"{srcPfx}_h{sIdx}")
      let cC := Lean.mkConst (ns ++ Lean.Name.mkSimple s!"{srcPfx}_c{sIdx}")
      sfl := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) flatTy flC sfl
      sf := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fnC sf
      sh := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hC sh
      sc := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cC sc
      let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
        tys.symTy tys.natTy fNameLit bConsts[k]!
      sb := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair sb
    let gflNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g0_flat"
    let gfNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g0_fns"
    let ghNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g0_hints"
    let gcNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g0_code"
    let gbNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g0_bnds"
    addCertDef gflNm listFlatTy sfl false
    addCertDef gfNm tys.listFnTy sf false
    addCertDef ghNm listHintsTy sh false
    addCertDef gcNm listDirTy sc true
    addCertDef gbNm tys.listBoundsTy sb true
    let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
    let roNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef)
    let modVal := Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (Lean.mkConst gfNm) extsExpr exitsNil roNil
    addCertDef (ns ++ Lean.Name.mkSimple s!"{dstPfx}MatMod") (Lean.mkConst ``LeanQbe.T.Module)
      modVal false
    addCertDef (ns ++ Lean.Name.mkSimple s!"{dstPfx}AllFlat") listFlatTy (Lean.mkConst gflNm) false
    addCertDef (ns ++ Lean.Name.mkSimple s!"{dstPfx}AllHints") listHintsTy (Lean.mkConst ghNm) false
    addCertDef (ns ++ Lean.Name.mkSimple s!"{dstPfx}AllCode") listDirTy (Lean.mkConst gcNm) true
    addCertDef (ns ++ Lean.Name.mkSimple s!"{dstPfx}AllBnds") tys.listBoundsTy
      (Lean.mkConst gbNm) true
    addCertDef (ns ++ Lean.Name.mkSimple s!"{dstPfx}SrcIdxs")
      (Lean.mkApp (Lean.mkConst ``List [.zero]) tys.natTy) (Lean.toExpr srcIdxs) true

/-- Emit kernel-verified per-function theorems `{dstPfx}_cm{k}` reusing `{srcPfx}Mat`/`_h`/`_c`. -/
def emitDirectSubShard (planNs : Lean.Name) (srcPfx dstPfx : String)
    (ctxName isaName : Lean.Name) (raBytes : Nat) (srcIdxs : List Nat) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let ctxE := Lean.mkConst ctxName
  let isaE := Lean.mkConst isaName
  let raE := Lean.mkNatLit raBytes
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let oneProdTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.natTy
  let oneResTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) oneProdTy
  let srcMatNs := planNs ++ Lean.Name.mkSimple s!"{srcPfx}Mat"
  liftCoreM do
    for (sIdx, k) in srcIdxs.zipIdx do
      let fC := Lean.mkConst (srcMatNs ++ `fn ++ Lean.Name.mkSimple s!"f{sIdx}")
      let flC := Lean.mkConst (srcMatNs ++ `flat ++ Lean.Name.mkSimple s!"f{sIdx}")
      let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_h{sIdx}")
      let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_c{sIdx}")
      let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}_b{k}")
      let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}_ext{k}")
      let fList := InlineMeta.mkListLit .one tys.fnTy [fC]
      let hList := InlineMeta.mkListLit .zero hintsTy [hE]
      let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
      let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
        tys.symTy tys.natTy fNameE bE
      let bList := InlineMeta.mkListLit .zero bndPairTy [bPair]
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[ctxE, isaE, raE, extE, exitsNil, nXE, fList, hList]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          cE bList)
      let thmTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy lhs rhs
      let hfRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [2]) tys.fnTy fC
      let okVal := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        oneProdTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.natTy cE bE)
      let hokRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) oneResTy okVal
      let prf := Lean.mkAppN (Lean.mkConst ``compileModuleGenDirectAux_one_of_flat_eq)
        #[ctxE, isaE, raE, extE, exitsNil, nXE, fC, flC, hfRefl, hE, cE, bE, hokRefl]
      addCertThm (ns ++ Lean.Name.mkSimple s!"{dstPfx}_cm{k}") thmTy prf

/-- Assemble a single-group code-sharing `DirectCertGen` certificate `{dstPfx}Cert` and prove
`{dstPfx}Cert_code_eq : {dstPfx}Cert.code = {dstPfx}AllCode`. -/
def emitDirectSubAssemble (planNs : Lean.Name) (srcPfx dstPfx : String) (shardNs : Lean.Name)
    (targName ctxName isaName ext0Name sourceModName wfThmName : Lean.Name)
    (raBytes maxBound : Nat) (srcIdxs : List Nat) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let targE := Lean.mkConst targName
  let ctxE := Lean.mkConst ctxName
  let isaE := Lean.mkConst isaName
  let ext0E := Lean.mkConst ext0Name
  let raE := Lean.mkNatLit raBytes
  let maxBE := Lean.mkNatLit maxBound
  let nXE := Lean.mkNatLit 0
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let srcMatNs := planNs ++ Lean.Name.mkSimple s!"{srcPfx}Mat"
  let matModE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}MatMod")
  let allFlatE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}AllFlat")
  let allHintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}AllHints")
  let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}AllCode")
  let allBndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}AllBnds")
  let srcModE := Lean.mkConst sourceModName
  let srcIdxArr := srcIdxs.toArray
  liftCoreM do
    let mut curFs := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
    let mut curHs := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
    let mut curC := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
    let mut curB := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
    let mut curPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resTy
      (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
        (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          listDirTy tys.listBoundsTy curC curB))
    let n := srcIdxArr.size
    for revI in [:n] do
      let k := n - 1 - revI
      let sIdx := srcIdxArr[k]!
      let fC := Lean.mkConst (srcMatNs ++ `fn ++ Lean.Name.mkSimple s!"f{sIdx}")
      let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_h{sIdx}")
      let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_c{sIdx}")
      let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}_b{k}")
      let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{dstPfx}_ext{k}")
      let cmE := Lean.mkConst (shardNs ++ Lean.Name.mkSimple s!"{dstPfx}_cm{k}")
      curPrf := Lean.mkAppN (Lean.mkConst ``compileModuleGenDirectAux_cons)
        #[ctxE, isaE, raE, exitsNil, nXE, extE, fC, curFs, hE, curHs, cE, curC, bE, curB,
          cmE, curPrf]
      curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
      curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
      curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
      let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
      let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
        tys.symTy tys.natTy fNameE bE
      curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
    let dirLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
      #[ctxE, isaE, raE, ext0E, exitsNil, nXE,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, allHintsE]
    let dirRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
      prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
        allCodeE allBndsE)
    let dirEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}All_direct_eq"
    addCertThm dirEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy dirLhs dirRhs) curPrf
    let bleLam := Lean.Expr.lam `q bndPairTy
      (Lean.mkApp2 (Lean.mkConst ``Nat.ble)
        (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
          (Lean.Expr.bvar 0))
        maxBE)
      .default
    let allCheckE := Lean.mkApp3 (Lean.mkConst ``List.all [.zero]) bndPairTy allBndsE bleLam
    let allCheckNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}All_bnds_all_true"
    addKernelEqThm allCheckNm (Lean.mkConst ``Bool) allCheckE (Lean.mkConst ``Bool.true) .zero
    let matCertTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE]
    let matCertVal := Lean.mkAppN (Lean.mkConst ``directCertGenOfAllBle)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE,
        allHintsE, allCodeE, allBndsE, Lean.mkConst dirEqNm, Lean.mkConst allCheckNm]
    let matCertNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatCert"
    addCertDef matCertNm matCertTy matCertVal false
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
    let srcFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    let mapReifyE := Lean.mkApp4 (Lean.mkConst ``List.map [.one, .zero])
      tys.fnTy flatTy (Lean.mkConst ``reifyFn) srcFnsE
    let flatEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}AllFlat_eq"
    addKernelEqThm flatEqNm listFlatTy allFlatE mapReifyE .zero
    let mapToFnE := Lean.mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) allFlatE
    let matFnsFlatNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatMod_fns_flat_eq"
    addKernelEqThm matFnsFlatNm tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFnE .one
    let fnsEqPrf := Lean.mkApp6 (Lean.mkConst ``Eq.trans [2])
      tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFnE srcFnsE
      (Lean.mkConst matFnsFlatNm)
      (Lean.mkApp4 (Lean.mkConst ``map_toFn_eq_of_reify_eq)
        srcFnsE allFlatE (Lean.mkConst wfThmName) (Lean.mkConst flatEqNm))
    let modTy := Lean.mkConst ``LeanQbe.T.Module
    let fnsEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatMod_fns_eq"
    addCertThm fnsEqNm
      (Lean.mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) srcFnsE)
      fnsEqPrf
    let mkLam := Lean.Expr.lam `fs tys.listFnTy
      (Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) (Lean.Expr.bvar 0)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.exits) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.rodata) srcModE))
      .default
    let modEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatMod_eq"
    let modEqPrf := Lean.mkAppN (Lean.mkConst ``congrArg [2, 2])
      #[tys.listFnTy, modTy,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, srcFnsE,
        mkLam, Lean.mkConst fnsEqNm]
    addCertThm modEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [2]) modTy matModE srcModE) modEqPrf
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE]
    let certVal := Lean.mkAppN (Lean.mkConst ``castDirectCertGenModule)
      #[targE, ctxE, matModE, srcModE, ext0E, exitsNil, nXE, maxBE,
        Lean.mkConst matCertNm, Lean.mkConst modEqNm]
    let certNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}Cert"
    addCertDef certNm certTy certVal false
    let certCodeE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen.code)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE, Lean.mkConst certNm]
    let certCodeTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy certCodeE allCodeE
    let certCodePrf := Lean.mkApp2 (Lean.mkConst ``List.append_nil [.zero]) dirTy allCodeE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{dstPfx}Cert_code_eq") certCodeTy certCodePrf

end

end LeanQbeTest.T.Lk4fSingleFileSccElab
