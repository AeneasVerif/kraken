module

public import LeanQbe.T.MainCertCore
public meta import Lean
public meta import LeanQbe.T.MainCertMeta

/-!
# Meta Chunk & Prefix-Bound Certificate Elaborators (`MainCertElab`)

`scoped` command elaborators (`compile_linked_chunks!`, `eval_prefix_ext!`) emitting kernel-checked
`LinkedCert` certificates and `(SigEntry × Nat)` prefix bounds over `LeanQbe.T.MainCertCore`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

meta section

open Lean Elab Command Meta

/-- `compile_linked_chunks! certName target layout legalTarget labelClean mod chunkSize
[(maxBound := ...)] [(ext := ...)] [(exits := ...)] [(nX := ...)] [(maxDirs := ...)]
[(compile := ...)] [(compileExt := ...)] [(pruneExt := ...)] [(flat := ...)]` splits `mod.fns`
into callee-first chunks, checks each chunk independently in the kernel, links all chunks via
`checkLinkList`, and defines `certName : LinkedCert ...`. -/
scoped syntax "compile_linked_chunks! " ident
    term:arg term:arg term:arg term:arg term:arg num ("(" ident " := " term ")")* : command

scoped elab_rules : command
  | `(compile_linked_chunks! $certId $targT $layoutT $ltT $clT $modT $chunkSizeLit
      $[($optKeys := $optVals)]*) => do
    let ns ← getCurrNamespace; let certNm := ns ++ certId.getId; let auxNs := certNm ++ `aux
    let opts ← parseCertOptions optKeys optVals
    let inp ← liftTermElabM <| elabAndEvalChunks targT layoutT ltT clT modT chunkSizeLit.getNat opts
    let b := inp.base; let tys := mkCertTypes
    let fnsBaseE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) inp.modE
    let flatCtx? : Option (Lean.Expr × Lean.Expr × Name) ← match inp.flat? with
      | some (flatListE, pf) =>
        let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
        let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
        let flatFnsNm := auxNs ++ `flatFns
        let fnsFlatEqNm := auxNs ++ `fns_flat_eq
        let flatFnsConstE := Lean.mkConst flatFnsNm
        let rhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
          flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatFnsConstE
        let eqTy := mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy fnsBaseE rhsE
        liftCoreM do
          addCertDef flatFnsNm listFlatTy flatListE false
          addCertThm fnsFlatEqNm eqTy pf
        pure (some (fnsBaseE, flatFnsConstE, fnsFlatEqNm))
      | none => pure none
    let flatBaseE? := flatCtx?.map (·.2.1)
    let mut chunkNames : Array AcycChunkNames := #[]
    let mut ci : Nat := 0
    for ch in inp.chunks do
      chunkNames := chunkNames.push
        (← emitAcycChunkDefs auxNs s!"c{ci}" b.compileCert fnsBaseE b.listHintsTy b.listDirTy ch
          flatBaseE?)
      ci := ci + 1
    for ac in chunkNames do liftCoreM <| emitAcycChunkThms b ac flatCtx?
    let mut chunkEntries : List Lean.Expr := []
    for ac in chunkNames do
      chunkEntries := chunkEntries ++ [← liftCoreM <| emitAcycCompiledChunk b ac]
    let chunkTy := mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunk)
      #[b.targE, b.ltE, b.exitsE, b.nXE]
    let chunksNm := auxNs ++ `chunks
    liftCoreM <| addCertDef chunksNm (mkApp (Lean.mkConst ``List [1]) chunkTy)
      (mkExprList 1 chunkTy chunkEntries) b.compileCert
    let linkCheckNm := auxNs ++ `link_check
    let linkLhs := mkAppN (Lean.mkConst ``LeanQbe.T.checkLinkList)
      #[b.targE, b.layoutE, b.ltE, b.exitsE, b.nXE, b.ext0E, Lean.mkConst chunksNm]
    liftCoreM <| addKernelEqThm linkCheckNm (Lean.mkConst ``Bool) linkLhs
      (Lean.mkConst ``Bool.true) .zero
    let fnsEqNm := auxNs ++ `fns_eq; let suppAllNm := auxNs ++ `supportsAll
    let maxBLeNm := auxNs ++ `maxBound_le
    let chunksFnsE := mkAppN (Lean.mkConst ``LeanQbe.T.chunksFns)
      #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
    let mut fnsEqProof : Lean.Expr := default
    let mut restFnsE := mkApp (Lean.mkConst ``List.nil [1]) tys.fnTy
    let mut maxBProof := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBound_nil)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]
    let mut restChunksE := mkApp (Lean.mkConst ``List.nil [1]) chunkTy
    let nChunks := chunkNames.size
    for revIdx in [:nChunks] do
      let i := nChunks - 1 - revIdx
      let ac := chunkNames[i]!; let chunkVal := chunkEntries[i]!
      fnsEqProof := if revIdx == 0 then
        mkApp3 (Lean.mkConst ``LeanQbe.T.slice_last_eq [1]) tys.fnTy fnsBaseE (mkNatLit ac.startIdx)
      else mkApp6 (Lean.mkConst ``LeanQbe.T.slice_cons_eq [1])
        tys.fnTy fnsBaseE restFnsE (mkNatLit ac.startIdx) (mkNatLit ac.fnCount) fnsEqProof
      maxBProof := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBound_cons)
        #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE, chunkVal, restChunksE,
          mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE, maxBProof]
      restFnsE := mkApp3 (Lean.mkConst ``List.append [1]) tys.fnTy (Lean.mkConst ac.fnsNm) restFnsE
      restChunksE := mkApp3 (Lean.mkConst ``List.cons [1]) chunkTy chunkVal restChunksE
    liftCoreM <| addCertThm fnsEqNm
      (mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy fnsBaseE chunksFnsE) fnsEqProof
    let (suppAllTy, suppAllVal, maxBLeProp) ← liftTermElabM do
      let sVal ← mkAppM ``LeanQbe.T.supportsAll_of_eq #[Lean.mkConst fnsEqNm,
        mkAppN (Lean.mkConst ``LeanQbe.T.supportsAll_of_chunks)
          #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]]
      let lhs := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBound)
        #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
      return (← instantiateMVars (← inferType sVal), ← instantiateMVars sVal,
        ← instantiateMVars (← mkAppM ``LE.le #[lhs, b.maxBE]))
    liftCoreM do
      addCertThm suppAllNm suppAllTy suppAllVal
      addCertThm maxBLeNm maxBLeProp maxBProof
      addCertDef certNm
        (mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCert)
          #[b.targE, b.layoutE, b.ltE, b.clE, inp.modE, b.ext0E, b.exitsE, b.nXE, b.maxBE])
        (mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCert.mk)
          #[b.targE, b.layoutE, b.ltE, b.clE, inp.modE, b.ext0E, b.exitsE, b.nXE, b.maxBE,
            Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst fnsEqNm,
            Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]) b.compileCert
      addCertDef (certNm ++ `exportedExt) tys.listExtTy inp.finalExtLit b.compileExt

/-- `eval_prefix_ext! extName target legalTarget fnsExpr [(ext := ...)] [(exits := ...)]
[(nX := ...)] [(maxBound := ...)] [(prefixDef := ...)] [(pruneFor := ...)] [(flat := ...)]` runs
bound/signature passes in compiled meta code and emits `def extName : List (SigEntry × Nat) :=
<literal>`. -/
scoped syntax "eval_prefix_ext! " ident
    term:arg term:arg term:arg ("(" ident " := " term ")")* : command

scoped elab_rules : command
  | `(eval_prefix_ext! $extId $targT $ltT $fnsT $[($optKeys := $optVals)]*) => do
    let ns ← getCurrNamespace; let extNm := ns ++ extId.getId
    let opts ← parsePrefixExtOptions optKeys optVals
    let (listExtTy, total, extLit) ← liftTermElabM <|
      elabAndEvalPrefixExt targT ltT fnsT opts
    liftCoreM do
      addCertDef extNm listExtTy extLit
      if let some pfxId := opts.prefixId? then
        let tys := mkCertTypes
        let dropVal := mkApp3 (Lean.mkConst ``List.drop [.zero]) tys.sigEntryNatTy
          (mkApp2 (Lean.mkConst ``Nat.sub) (mkNatLit total) (mkBVar 0)) (Lean.mkConst extNm)
        addCertDef (ns ++ pfxId.getId) (Lean.mkForall `k .default tys.natTy listExtTy)
          (Lean.mkLambda `k .default tys.natTy dropVal)

end

end LeanQbe.T
