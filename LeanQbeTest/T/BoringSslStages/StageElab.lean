/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Spill
public import LeanQbe.T.BlockLayout
public import LeanQbe.T.Examples.BoringSsl.DirectCtx
public import LeanQbeTest.T.BoringSslStages.CryptoCommon
public import LeanQbe.T.MainCertMeta
public import LeanQbe.T.MainCertLayoutStaged
public import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Examples.BoringSsl.DirectCtx

/-!
# Shared Arch-Free Elaborator for BoringSSL TLS 1.3 Compilation Shards (`StageElab`)

Emits `fns`, `extIn`, `hints`, `code`, `bounds`, `direct_eq`, `bounds_le`, `chunk`,
`abiClean_ok`, `relClean_ok` / `noLit_ok`, `bounds_len`, and `bounds_targets_ok` directly into
the Lean kernel via `CoreM.addDecl` (`0` `maxRecDepth` overrides, `0` `unsafe`, `<= std3`),
keeping `hints`, `bounds`, and `chunk` `compile := false` to avoid `.olean.private` LCNF bloat.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BoringSslStages.StageElab

open Lean Lean.Elab.Command Lean.Meta
open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbeTest.T.BoringSslStages.CryptoCommon

meta section
open LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslStages.StageElab"
  checkEnvNoX64OrVll "BoringSslStages.StageElab"
end

/-- Architecture-specific constants supplied by `X64StageKit` / `Arm64StageKit` while keeping
`StageElab` 100% architecture-free (`0` Amd64 and `0` Arm64 imports). -/
meta structure BsslStageArch where
  archTag : String
  targConst : Name
  isaConst : Name
  abiCleanConst : Name
  extraCleanThm : Name
  extraCleanConst : Name
  legacyAesFn? : Option String := none

private meta def mkRaBytesE (isaE : Expr) : Expr :=
  mkApp3 (mkConst ``FrameIsa.raBytes)
    (mkApp (mkConst ``Isa.Reg) isaE) (mkApp (mkConst ``Isa.Directive) isaE)
    (mkApp (mkConst ``Isa.frame) isaE)

private meta def mkBsslBaseExprs (arch : BsslStageArch) :
    CoreM (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr) := do
  let targE := mkConst arch.targConst
  let isaE := mkConst arch.isaConst
  let dirTy := mkConst `Directive
  let listDirTy := mkApp (mkConst ``List [.zero]) dirTy
  let hintsTy := mkApp (mkConst ``Isa.Hints) isaE
  let listHintsTy := mkApp (mkConst ``List [.zero]) hintsTy
  let fnTy := mkConst ``Fn
  let listFnTy := mkApp (mkConst ``List [.one]) fnTy
  let symTy := mkConst ``Sym
  let natTy := mkConst ``Nat
  let sigTy := mkConst ``SigEntry
  let listExtTy := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Prod [.zero, .zero]) sigTy natTy)
  let listBndTy := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Prod [.zero, .zero]) symTy natTy)
  let exitsNilE := mkApp (mkConst ``List.nil [.zero]) symTy
  return (targE, isaE, dirTy, listDirTy, hintsTy, listHintsTy, listFnTy,
    listExtTy, listBndTy, exitsNilE, natTy)

private meta def emitBsslCommonTail (ns : Name) (arch : BsslStageArch)
    (targE listDirTy listBndTy exitsNilE : Expr)
    (fnsC extInC hintsC codeC boundsC directEqC : Expr) : CoreM Unit := do
  let symTy := mkConst ``Sym
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let bndElemTy := mkApp2 (mkConst ``Prod [.zero, .zero]) symTy natTy
  let ctxE := mkConst ``bsslDirectCtx
  let maxBE := mkNatLit 32768
  let nXE := mkNatLit 0
  let blePred := mkLambda `q .default bndElemTy <|
    mkApp2 (mkConst ``Nat.ble)
      (mkApp3 (mkConst ``Prod.snd [.zero, .zero]) symTy natTy (mkBVar 0)) maxBE
  let bleAllLhs := mkApp3 (mkConst ``List.all [.zero]) bndElemTy boundsC blePred
  let hBleNm := Lean.mkPrivateName (← getEnv) (ns ++ `h_bounds_ble)
  withoutExporting <| addKernelEqThm hBleNm boolTy bleAllLhs (mkConst ``Bool.true) .zero
  let bndLeTy := mkForall `p .default bndElemTy <|
    mkForall `_ .default
      (mkApp5 (mkConst ``Membership.mem [.zero, .zero]) bndElemTy listBndTy
        (mkApp (mkConst ``List.instMembership [.zero]) bndElemTy) boundsC (mkBVar 0))
      (mkApp4 (mkConst ``LE.le [.zero]) natTy (mkConst ``instLENat)
        (mkApp3 (mkConst ``Prod.snd [.zero, .zero]) symTy natTy (mkBVar 1)) maxBE)
  let bndLeVal := mkApp3 (mkConst ``bounds_le_of_all) boundsC maxBE (mkConst hBleNm)
  let bndLeNm := ns ++ `bounds_le
  addCertThm bndLeNm bndLeTy bndLeVal
  let compiledE := mkAppN (mkConst ``CompiledGen.mk)
    #[targE, ctxE, extInC, exitsNilE, nXE, fnsC, hintsC, maxBE,
      codeC, boundsC, directEqC, mkConst bndLeNm]
  let chunkTy := mkAppN (mkConst ``CompiledChunkGen) #[targE, ctxE, exitsNilE, nXE]
  let chunkVal := mkAppN (mkConst ``CompiledChunkGen.mk)
    #[targE, ctxE, exitsNilE, nXE, extInC, fnsC, hintsC, maxBE, compiledE]
  addCertDef (ns ++ `chunk) chunkTy chunkVal (compile := false)
  let abiLhs := mkApp (mkConst arch.abiCleanConst) codeC
  addKernelEqThm (ns ++ `abiClean_ok) boolTy abiLhs (mkConst ``Bool.true) .zero
  let extCleanLhs := mkApp (mkConst arch.extraCleanConst) codeC
  addKernelEqThm (ns ++ arch.extraCleanThm) boolTy extCleanLhs (mkConst ``Bool.true) .zero
  let bndLenLhs := mkApp2 (mkConst ``List.length [.zero]) bndElemTy boundsC
  let fnsLenRhs := mkApp2 (mkConst ``List.length [.one]) (mkConst ``Fn) fnsC
  addKernelEqThm (ns ++ `bounds_len) natTy bndLenLhs fnsLenRhs .zero
  let targetsE := mkExprList .zero symTy
    [mkStrLit "bssl_tls13_expect_flight", mkStrLit "bssl_x509_verify_peer_cert"]
  let bndTgtsLhs := mkApp3 (mkConst ``bsslTargetsBounded)
    targetsE (mkConst ``bsslIndBudget) boundsC
  addKernelEqThm (ns ++ `bounds_targets_ok) boolTy bndTgtsLhs (mkConst ``Bool.true) .zero
  let _ := listDirTy
  LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3
    [ns ++ `direct_eq, bndLeNm, ns ++ `chunk, ns ++ `abiClean_ok,
      ns ++ arch.extraCleanThm, ns ++ `bounds_len, ns ++ `bounds_targets_ok]

/-- Emit a complete BoringSSL compilation shard in the current namespace with `0` `maxRecDepth`
overrides, `0` `unsafe`, arch-isolation check, and full `#assert_std3` auditing. -/
meta def emitBsslStage {I : Isa} [Lean.ToExpr (List I.Hints)]
    [Lean.ToExpr (List I.Directive)]
    (arch : BsslStageArch) (fnsConst : Name) (fnsVal : List Fn)
    (extConst : Name) (extVal : List (SigEntry × Nat)) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let tag := ns.getString!
  liftCoreM do
    if arch.archTag == "X64" then
      LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArmOrVll s!"BoringSslStages.{tag}"
    else
      LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64OrVll s!"BoringSslStages.{tag}"
  let hs : List I.Hints := fnsVal.map fun f =>
    if arch.legacyAesFn? == some f.name then Spill.hints I f [] .legacy
    else Spill.hints I f []
  let (codeVal, boundsVal) ← match compileModuleGenDirectAux bsslDirectCtx I I.frame.raBytes
      extVal [] 0 fnsVal hs with
    | .ok p => pure p
    | .error e => throwError "{tag} compile failed: {e}"
  let hintsLit := Lean.toExpr hs
  let codeLit := Lean.toExpr codeVal
  let boundsLit := Lean.toExpr boundsVal
  liftCoreM <| withExporting (isExporting := true) do
    let (targE, _, _, listDirTy, _, listHintsTy, listFnTy,
      listExtTy, listBndTy, exitsNilE, _) ← mkBsslBaseExprs arch
    addCertDef (ns ++ `fns) listFnTy (mkConst fnsConst) (compile := false)
    addCertDef (ns ++ `extIn) listExtTy (mkConst extConst) (compile := false)
    addCertDef (ns ++ `hints) listHintsTy hintsLit (compile := false)
    addCertDef (ns ++ `code) listDirTy codeLit (compile := true)
    addCertDef (ns ++ `bounds) listBndTy boundsLit (compile := false)
    let fnsC := mkConst (ns ++ `fns)
    let extInC := mkConst (ns ++ `extIn)
    let hintsC := mkConst (ns ++ `hints)
    let codeC := mkConst (ns ++ `code)
    let boundsC := mkConst (ns ++ `bounds)
    let okPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) listDirTy listBndTy
    let excTy := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) okPairTy
    let targIsaE := mkApp (mkConst ``Target.toIsa) targE
    let targRaE := mkRaBytesE targIsaE
    let dirLhs := mkAppN (mkConst ``compileModuleGenDirectAux)
      #[mkConst ``bsslDirectCtx, targIsaE, targRaE, extInC, exitsNilE, mkNatLit 0, fnsC, hintsC]
    let dirRhs := mkApp3 (mkConst ``Except.ok [.zero, .zero]) (mkConst ``String) okPairTy
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) listDirTy listBndTy codeC boundsC)
    let dirEqNm := ns ++ `direct_eq
    addKernelEqThm dirEqNm excTy dirLhs dirRhs .zero
    emitBsslCommonTail ns arch targE listDirTy listBndTy exitsNilE
      fnsC extInC hintsC codeC boundsC (mkConst dirEqNm)

/-- Emit a staged `BlockLayout` singleton BoringSSL compilation shard (`X64S12c` / `Arm64S12c`)
using `MainCertLayoutStaged.emitStagedPostPair` with `0` `maxRecDepth` overrides. -/
meta def emitBsslStagedSingleton {I : Isa} {C : Type} [Lean.ToExpr I.Hints]
    [Lean.ToExpr (List I.Directive)] [Lean.ToExpr C]
    (arch : BsslStageArch) (ops : BlockLayout.LayoutOps I.Directive C)
    (fnsConst : Name) (extConst : Name) (extVal : List (SigEntry × Nat))
    (fConst : Name) (fVal : Fn) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let tag := ns.getString!
  liftCoreM do
    if arch.archTag == "X64" then
      LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArmOrVll s!"BoringSslStages.{tag}"
    else
      LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64OrVll s!"BoringSslStages.{tag}"
  let h0Val := Spill.hints I fVal []
  let rawCodeVal ← match Rega.lowerFn I h0Val fVal.ext fVal fVal.tables with
    | .ok c => pure c
    | .error e => throwError "{tag} lowerFn failed: {e}"
  let bVal ← match checkAndBoundExtGen I I.frame.raBytes [] 0 bsslDirectCtx.indBudget
      extVal h0Val fVal.ext fVal.tables with
    | some b => pure b
    | none => throwError "{tag} checkAndBoundExtGen failed"
  let codeVal := I.postPair rawCodeVal
  let h0Lit := Lean.toExpr h0Val
  let rawLit := Lean.toExpr rawCodeVal
  let codeLit := Lean.toExpr codeVal
  let st? := evalLayoutStage ops rawCodeVal
  let dirTy := mkConst `Directive
  let listDirTy := mkApp (mkConst ``List [.zero]) dirTy
  let toExprDirInst ← liftTermElabM <|
    Meta.synthInstance (mkApp (mkConst ``Lean.ToExpr [.zero]) listDirTy)
  liftCoreM <| withExporting (isExporting := true) do
    let (targE, isaE, _, _, hintsTy, listHintsTy, listFnTy,
      listExtTy, listBndTy, exitsNilE, natTy) ← mkBsslBaseExprs arch
    let symTy := mkConst ``Sym
    let fC := mkConst fConst
    let fNameE := mkApp (mkConst ``Fn.name) fC
    let bLitE := mkNatLit bVal
    let boundsValE := mkExprList .zero (mkApp2 (mkConst ``Prod [.zero, .zero]) symTy natTy)
      [mkApp4 (mkConst ``Prod.mk [.zero, .zero]) symTy natTy fNameE bLitE]
    addCertDef (ns ++ `fns) listFnTy (mkConst fnsConst) (compile := false)
    addCertDef (ns ++ `extIn) listExtTy (mkConst extConst) (compile := false)
    addCertDef (ns ++ `h0) hintsTy h0Lit (compile := false)
    let h0C := mkConst (ns ++ `h0)
    addCertDef (ns ++ `hints) listHintsTy (mkExprList .zero hintsTy [h0C]) (compile := false)
    let rawNm := Lean.mkPrivateName (← getEnv) (ns ++ `rawCode)
    withoutExporting <| addPrivCertDef rawNm listDirTy rawLit
    addCertDef (ns ++ `code) listDirTy codeLit (compile := true)
    addCertDef (ns ++ `bounds) listBndTy boundsValE (compile := false)
    let fnsC := mkConst (ns ++ `fns)
    let extInC := mkConst (ns ++ `extIn)
    let hintsC := mkConst (ns ++ `hints)
    let rawC := mkConst rawNm
    let codeC := mkConst (ns ++ `code)
    let boundsC := mkConst (ns ++ `bounds)
    let fExtE := mkApp (mkConst ``Fn.ext) fC
    let fTblsE := mkApp (mkConst ``Fn.tables) fC
    let tblTy := mkConst ``CallTable
    let listTblTy := mkApp (mkConst ``List [.zero]) tblTy
    let nilTblE := mkApp (mkConst ``List.nil [.zero]) tblTy
    let hTblsNm := Lean.mkPrivateName (← getEnv) (ns ++ `h_tbls)
    let hLowerNm := Lean.mkPrivateName (← getEnv) (ns ++ `h_lower)
    let hChkNm := Lean.mkPrivateName (← getEnv) (ns ++ `h_chk)
    let postThmNm ← withoutExporting do
      addKernelEqThm hTblsNm listTblTy fTblsE nilTblE .zero
      let excDirTy := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) listDirTy
      let lowerLhs := mkApp5 (mkConst ``Rega.lowerFn) isaE h0C fExtE fC fTblsE
      let lowerRhs := mkApp3 (mkConst ``Except.ok [.zero, .zero]) (mkConst ``String) listDirTy rawC
      addKernelEqThm hLowerNm excDirTy lowerLhs lowerRhs .zero
      let optNatTy := mkApp (mkConst ``Option [.zero]) natTy
      let raE := mkRaBytesE isaE
      let indBudE := mkApp (mkConst ``CompileCtx.indBudget) (mkConst ``bsslDirectCtx)
      let chkLhs := mkAppN (mkConst ``checkAndBoundExtGen)
        #[isaE, raE, exitsNilE, mkNatLit 0, indBudE, extInC, h0C, fExtE, fTblsE]
      let chkRhs := mkApp2 (mkConst ``Option.some [.zero]) natTy bLitE
      addKernelEqThm hChkNm optNatTy chkLhs chkRhs .zero
      let dummy := mkConst ``Unit
      let bEnv : CertBaseEnv :=
        { targE := dummy, layoutE := dummy, ltE := dummy, clE := dummy
          isaE, raE := dummy, labelE := dummy, progSmallE := dummy
          dirTy, listDirTy, listHintsTy := dummy, toExprHintsInst := dummy, toExprDirInst
          ext0E := dummy, exitsE := dummy, nXE := dummy, maxBE := dummy, maxDirsE := dummy
          compileCert := false, compileExt := false }
      let stageNs := Name.mkSimple tag ++ Name.mkSimple fVal.name
      emitStagedPostPair stageNs bEnv rawC codeC rawLit st?
    let okPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) listDirTy listBndTy
    let excTy := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) okPairTy
    let targIsaE := mkApp (mkConst ``Target.toIsa) targE
    let targRaE := mkRaBytesE targIsaE
    let dirLhs := mkAppN (mkConst ``compileModuleGenDirectAux)
      #[mkConst ``bsslDirectCtx, targIsaE, targRaE, extInC, exitsNilE, mkNatLit 0, fnsC, hintsC]
    let dirRhs := mkApp3 (mkConst ``Except.ok [.zero, .zero]) (mkConst ``String) okPairTy
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) listDirTy listBndTy codeC boundsC)
    let dirEqTy := mkApp3 (mkConst ``Eq [.one]) excTy dirLhs dirRhs
    let dirEqVal := mkAppN (mkConst ``compile_singleton_eq)
      #[isaE, extInC, fC, h0C, rawC, codeC, bLitE,
        mkConst hTblsNm, mkConst hLowerNm, mkConst hChkNm, mkConst postThmNm]
    let dirEqNm := ns ++ `direct_eq
    addCertThm dirEqNm dirEqTy dirEqVal
    emitBsslCommonTail ns arch targE listDirTy listBndTy exitsNilE
      fnsC extInC hintsC codeC boundsC (mkConst dirEqNm)

end LeanQbeTest.T.BoringSslStages.StageElab
