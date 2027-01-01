/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.AsmV2.ImageCheckElabCore
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Sharded `RoCodeImage` Elaborator (`Lk4fSingleFileRoImgExistElab`)

Arch-isolated (`0` Arm64 imports, `<= std3`, `0` `unsafe`, `0` `sorry`, `0` `native_decide`)
elaborator composing sharded `x64_sketch_shard` / `x64_img_meta` / `x64_encode_shard` /
`x64_ro_img_lit` / `x64_check_shard` certificates with `Lk4fSingleFileRoImgExistBase` into
zero-hypothesis kernel-verified `RoCodeImage` build witnesses (`assembleX64RoCodeImage = .ok img`,
`CodeImage.checkValid`, `nxValid`, `checkRoImgConformsAt`, and positive code-offset checks).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileRoImgExistElab

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileRoImgExistElab"

public meta section

open Lean Meta Elab Command
open LeanQbe.T.AsmV2.ImageCheckElabCore

private def readSketchByteLen (skE : Lean.Expr) : MetaM Nat := do
  let c := skE.consumeMData
  if c.isConst then
    if let some payload ← readSynMeta? c.constName! then
      let lines := splitLinesExact payload
      if lines.isEmpty then
        throwError "x64_ro_pack: empty sketch metadata for {c.constName!}"
      let hdr := (lines[0]!.splitOn "\t").toArray
      if hdr.size < 1 then
        throwError "x64_ro_pack: malformed sketch header for {c.constName!}"
      return ← natFromHex "x64_ro_pack" "byteLen" hdr[0]!
  let w ← kwhnf "x64_ro_pack" skE
  unless w.isAppOfArity ``X64ChunkSketch.mk 3 do
    throwError "x64_ro_pack: expected X64ChunkSketch, got{indentExpr w}"
  natOf "x64_ro_pack" "byteLen" (w.getArg! 0)

/-- Fold chunk proofs `[i0 .. i1)` into `DirChainOk rc labels nLabels textNat chunks ...`. -/
private def emitDirChainSeg (chainNm metaNm litNm : Name) (rcE chunksE : Lean.Expr)
    (chkEs : Array Lean.Expr) (starts : Array (Nat × Nat × Nat)) (i0 : Nat) : MetaM Unit := do
  let dsEs ← exprListOf "x64_ro_chain_image_p" "chunk programs" chunksE
  unless dsEs.size == chkEs.size && i0 + dsEs.size < starts.size do
    throwError
      "x64_ro_chain_image_p: mismatch ({dsEs.size}, {chkEs.size}, {i0}, {starts.size})"
  let (labelsC, nLabelsC, textC) :=
    (mkConst (metaNm ++ `labels), mkConst (metaNm ++ `nLabels), mkConst (litNm ++ `textNat))
  let (pc0, br0, li0) := starts[i0]!
  let (pc1, br1, li1) := starts[i0 + dsEs.size]!
  let natTy := mkConst ``Nat
  let progTy := mkConst ``Kraken.X64.Program
  let listNatTy := mkListTy natTy
  let basePf ← mkNatEqAndBase [lit pc1, lit br1, lit li1]
  let chainPf ← foldBackwardChain "x64_ro_chain_image_p" dsEs chkEs
    (mkListNil progTy) (mkListCons progTy) basePf
    fun j dsE _ chkTy tailDs => do
      unless chkTy.isAppOfArity ``DirChunkOk 13 do
        throwError "x64_ro_chain_image_p: proof {j} is not a DirChunkOk"
      let (pA, bA, lA) := starts[i0 + j]!
      let (pB, bB, lB) := starts[i0 + j + 1]!
      let vars := #[(`hs, listNatTy, chkTy.getArg! 5), (`syms, listNatTy, chkTy.getArg! 12),
        (`pcMid, natTy, lit pB), (`brMid, natTy, lit bB), (`liMid, natTy, lit lB)]
      let mkConj (xs : Array Lean.Expr) : MetaM Lean.Expr := mkAppM ``And #[
        mkAppN (mkConst ``DirChunkOk) #[rcE, labelsC, nLabelsC, textC, dsE, xs[0]!,
          lit pA, xs[2]!, lit bA, xs[3]!, lit lA, xs[4]!, xs[1]!],
        mkAppN (mkConst ``DirChainOk) #[rcE, labelsC, nLabelsC, textC, tailDs,
          xs[2]!, lit pc1, xs[3]!, lit br1, xs[4]!, lit li1]]
      return (vars, mkConj)
  let chainTy := mkAppN (mkConst ``DirChainOk)
    #[rcE, labelsC, nLabelsC, textC, chunksE, lit pc0, lit pc1, lit br0, lit br1, lit li0, lit li1]
  addThm chainNm chainPf (some chainTy)

/-- Emit `packNm.{codeSize, roStart, roDirs, roEntries, roRelocs, packOk, allExports}` by summing
code chunk byte lengths from `codeSksE` and running `packRodataDirsX64 codeSize ds`. -/
private def emitX64RoPack (packNm : Name) (codeSksE globalsE dsE : Lean.Expr) : MetaM Unit := do
  let skEs ← exprListOf "x64_ro_pack" "code sketches" codeSksE
  let mut codeSize : Nat := 0
  for skE in skEs do
    codeSize := codeSize + (← readSketchByteLen skE)
  let natTy := mkConst ``Nat
  let strTy := mkConst ``String
  let progTy := mkConst ``Kraken.X64.Program
  let roEntTy := mkPairTy strTy (mkPairTy natTy (mkPairTy natTy natTy))
  let roEntListTy := mkListTy roEntTy
  let roRelListTy := mkListTy (mkConst ``RoReloc)
  let packValTy := mkPairTy natTy (mkPairTy progTy (mkPairTy roEntListTy roRelListTy))
  let packCall := mkApp2 (mkConst ``packRodataDirsX64) (lit codeSize) dsE
  let w ← kwhnf "x64_ro_pack" packCall
  unless w.isAppOfArity ``Except.ok 3 do
    throwError "x64_ro_pack: packRodataDirsX64 failed:{indentExpr w}"
  let tup := w.getArg! 2
  let (roStartE, r1) ← readProd2 "x64_ro_pack" "roStart" tup
  let (roDirsE, r2) ← readProd2 "x64_ro_pack" "roDirs" r1
  let (roEntriesE, roRelocsE) ← readProd2 "x64_ro_pack" "roEntries" r2
  let roStart ← natOf "x64_ro_pack" "roStart" roStartE
  addDef (packNm ++ `codeSize) natTy (lit codeSize) false (expose := true)
  addDef (packNm ++ `roStart) natTy (lit roStart) false (expose := true)
  addDef (packNm ++ `roDirs) progTy roDirsE false (expose := true)
  addDef (packNm ++ `roEntries) roEntListTy roEntriesE false (expose := true)
  addDef (packNm ++ `roRelocs) roRelListTy roRelocsE false (expose := true)
  let tupDef := mkPair natTy (mkPairTy progTy (mkPairTy roEntListTy roRelListTy))
    (mkConst (packNm ++ `roStart))
    (mkPair progTy (mkPairTy roEntListTy roRelListTy)
      (mkConst (packNm ++ `roDirs))
      (mkPair roEntListTy roRelListTy
        (mkConst (packNm ++ `roEntries)) (mkConst (packNm ++ `roRelocs))))
  let okTy := mkApp2 (mkConst ``Except [.zero, .zero]) strTy packValTy
  let okRhs := mkApp3 (mkConst ``Except.ok [.zero, .zero]) strTy packValTy tupDef
  addEqThm (packNm ++ `packOk) okTy
    (mkApp2 (mkConst ``packRodataDirsX64) (mkConst (packNm ++ `codeSize)) dsE) okRhs
  let gs ← strListOf "x64_ro_pack" globalsE
  let roEs ← exprListOf "x64_ro_pack" "roEntries" roEntriesE
  let mut roNames : List String := []
  for e in roEs do
    let (nmE, _) ← readProd2 "x64_ro_pack" "roEntry" e
    roNames := roNames ++ [← strOfExpr "x64_ro_pack" "roEntry name" nmE]
  let allExpE := mkListExpr strTy ((gs ++ roNames).map mkStrLit)
  addDef (packNm ++ `allExports) (mkListTy strTy) allExpE false (expose := true)

private def emitMinKeyThm (thmNm metaNm : Name) : MetaM Unit := do
  let nL ← natOf "x64_ro_chain_image_p" "nLabels" (mkConst (metaNm ++ `nLabels))
  let labelsC := mkConst (metaNm ++ `labels)
  let nLabelsC := mkConst (metaNm ++ `nLabels)
  let pLeft := mkEqProp (mkConst ``Nat) nLabelsC (lit 0)
  let keyE := mkApp2 (mkConst ``sortedLastKey) labelsC (lit 1)
  let pRight := mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) (lit 1) keyE
  if nL == 0 then
    let pf := mkApp3 (mkConst ``Or.inl) pLeft pRight (mkEqRefl (mkConst ``Nat) nLabelsC)
    addThm thmNm pf (some (mkApp2 (mkConst ``Or) pLeft pRight))
  else
    let hble := mkEqRefl (mkConst ``Bool) (mkApp2 (mkConst ``Nat.ble) (lit 2) keyE)
    let hlt := mkApp2 (mkConst ``nat_one_lt_of_ble) keyE hble
    let pf := mkApp3 (mkConst ``Or.inr) pLeft pRight hlt
    addThm thmNm pf (some (mkApp2 (mkConst ``Or) pLeft pRight))

/-- Clean sharded `RoCodeImage` chainer emitting `imgNm.{fnEntries, roImg}` plus `imgNm.built6`
(when `symsAB? = some`) or `imgNm.built` (otherwise). -/
private def emitX64RoChainImageClean (imgNm packNm metaNm litNm : Name)
    (rcE globalsE codeE codeChunksE dsE : Lean.Expr)
    (codeChks : Array Lean.Expr) (roChk : Lean.Expr) (hcodeE : Lean.Expr)
    (sortedPf? : Option Lean.Expr := none)
    (symsAB? : Option (Lean.Expr × Lean.Expr) := none) : MetaM Unit := do
  let starts ← readStarts3 "x64_ro_chain_image_p" metaNm
  let k := codeChks.size
  unless k + 2 == starts.size do
    throwError "x64_ro_chain_image_p: expected {k + 2} starts (code={k} + 1 ro), got {starts.size}"
  let progTy := mkConst ``Kraken.X64.Program
  let strTy := mkConst ``String
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy strTy natTy
  let excPairTy := mkApp2 (mkConst ``Except [.zero, .zero]) strTy pairTy
  let roDirsC := mkConst (packNm ++ `roDirs)
  let roChunksE := mkListExpr progTy [roDirsC]
  emitDirChainSeg (imgNm ++ `codeChain) metaNm litNm rcE codeChunksE codeChks starts 0
  emitDirChainSeg (imgNm ++ `roChain) metaNm litNm rcE roChunksE #[roChk] starts k
  emitMinKeyThm (imgNm ++ `minKeyOk) metaNm
  let (codeSizeC, roStartC, roEntriesC, roRelocsC) :=
    (mkConst (packNm ++ `codeSize), mkConst (packNm ++ `roStart),
     mkConst (packNm ++ `roEntries), mkConst (packNm ++ `roRelocs))
  let (labelsC, nLabelsC, entryHintsC) :=
    (mkConst (metaNm ++ `labels), mkConst (metaNm ++ `nLabels), mkConst (metaNm ++ `entryHints))
  let (textC, lenC, allEntriesC) :=
    (mkConst (litNm ++ `textNat), mkConst (litNm ++ `len), mkConst (litNm ++ `entries))
  let (_, brCode, liCode) := starts[k]!
  let (_, brEnd, _) := starts[k + 1]!
  let allEntriesArr ← readStrNatList "x64_ro_chain_image_p" "entries" allEntriesC
  let globalsList ← strListOf "x64_ro_chain_image_p" globalsE
  let mut fnEntArr : Array (String × Nat) := #[]
  for g in globalsList do
    let some (_, off) := allEntriesArr.find? (·.1 == g)
      | throwError "x64_ro_chain_image_p: global '{g}' missing from entries"
    fnEntArr := fnEntArr.push (g, off)
  let fnEntriesNm := imgNm ++ `fnEntries
  addDef fnEntriesNm (mkListTy pairTy) (mkStrNatList fnEntArr) false (expose := true)
  let fnEntriesC := mkConst fnEntriesNm
  let roImgVal := mkAppN (mkConst ``RoCodeImage.ofNat)
    #[mkConst ``NativeArch.x86_64, textC, codeSizeC, roStartC, fnEntriesC, roEntriesC, roRelocsC]
  addDef (imgNm ++ `roImg) (mkConst ``RoCodeImage) roImgVal false (expose := true)
  let hrc := mkEqRefl (mkConst ``Bool)
    (mkApp (mkConst ``LeanQbe.T.Asm.RelaxChoices.alignLoopHeaders) rcE)
  let hroDirs :=
    mkApp2 (mkConst ``roChain_flatten_singleton) (mkConst ``Kraken.X64.Directive) roDirsC
  let hdo := mkEqRefl (mkConst ``Bool) (mkApp (mkConst ``isDataOnlyProg) roDirsC)
  let hnamesFull := mkEqRefl (mkListTy strTy)
    (mkAppN (mkConst ``List.map [.zero, .zero])
      #[pairTy, strTy, mkApp2 (mkConst ``Prod.fst [.zero, .zero]) strTy natTy, allEntriesC])
  let hszEq := mkEqRefl natTy lenC
  let roEntTy := mkPairTy strTy (mkPairTy natTy (mkPairTy natTy natTy))
  let roOffPred ← Meta.withLocalDeclD `e roEntTy fun e => do
    let eName ← Meta.mkAppM ``Prod.fst #[e]
    let eOff ← Meta.mkAppM ``Prod.fst #[← Meta.mkAppM ``Prod.snd #[e]]
    let findPred ← Meta.withLocalDeclD `x pairTy fun x => do
      let xName ← Meta.mkAppM ``Prod.fst #[x]
      Meta.mkLambdaFVars #[x] (← Meta.mkAppM ``BEq.beq #[xName, eName])
    let look ← Meta.mkAppM ``Option.map #[mkApp2 (mkConst ``Prod.snd [.zero, .zero]) strTy natTy,
      ← Meta.mkAppM ``List.find? #[findPred, allEntriesC]]
    let someOff ← Meta.mkAppM ``Option.some #[eOff]
    Meta.mkLambdaFVars #[e] (← Meta.mkAppM ``BEq.beq #[look, someOff])
  let hroOffs := mkEqRefl (mkConst ``Bool)
    (mkApp3 (mkConst ``List.all [.zero]) roEntTy roEntriesC roOffPred)
  let hfnEntriesTy ← do
    let fnLam ← Meta.withLocalDeclD `g strTy fun g => do
      let findPred ← Meta.withLocalDeclD `x pairTy fun x => do
        let xName ← Meta.mkAppM ``Prod.fst #[x]
        Meta.mkLambdaFVars #[x] (← Meta.mkAppM ``BEq.beq #[xName, g])
      let look ← Meta.mkAppM ``Option.map #[mkApp2 (mkConst ``Prod.snd [.zero, .zero]) strTy natTy,
        ← Meta.mkAppM ``List.find? #[findPred, allEntriesC]]
      let errStr ← Meta.mkAppM ``HAppend.hAppend
        #[← Meta.mkAppM ``HAppend.hAppend #[mkStrLit "assembleX64RoCodeImage: missing entry '", g],
          mkStrLit "'"]
      let noneArm := mkApp3 (mkConst ``Except.error [.zero, .zero]) strTy pairTy errStr
      let okPair := mkPair strTy natTy g (Lean.mkBVar 0)
      let someArm := Lean.Expr.lam `off natTy
        (mkApp3 (mkConst ``Except.ok [.zero, .zero]) strTy pairTy okPair) .default
      let motive := Lean.Expr.lam `_ (mkOptionTy natTy) excPairTy .default
      let body := mkAppN (mkConst ``Option.casesOn [.succ .zero, .zero])
        #[natTy, motive, look, noneArm, someArm]
      Meta.mkLambdaFVars #[g] body
    Meta.mkAppOptM ``List.mapM #[some (mkApp (mkConst ``Except [.zero, .zero]) strTy), none,
      some strTy, some pairTy, some fnLam, some globalsE]
  let hfnEntries := mkEqRefl (mkApp2 (mkConst ``Except [.zero, .zero]) strTy (mkListTy pairTy))
    hfnEntriesTy
  let hnx := mkEqRefl (mkConst ``Bool)
    (mkAppN (mkConst ``nxValidNat)
      #[lenC, codeSizeC, roStartC, fnEntriesC, roEntriesC, roRelocsC, globalsE])
  let sortedPf := sortedPf?.getD (mkConst (metaNm ++ `sorted))
  let hvalFull := mkConst (litNm ++ `valid)
  let baseArgs := #[rcE, globalsE, codeE, codeChunksE, roChunksE, dsE,
    roStartC, roDirsC, roEntriesC, roRelocsC,
    labelsC, nLabelsC, textC, codeSizeC, lenC, lit brCode, lit liCode, lit brEnd,
    allEntriesC, fnEntriesC, entryHintsC]
  if let some (symsAE, symsBE) := symsAB? then
    let hvalFn := mkEqRefl (mkConst ``Bool)
      (mkApp4 (mkConst ``CodeImage.checkValidNat) textC lenC fnEntriesC globalsE)
    let hconf := mkEqRefl (mkConst ``Bool)
      (mkAppN (mkConst ``checkRoImgConformsAtNat)
        #[textC, lenC, roStartC, fnEntriesC, roEntriesC, roRelocsC, dsE])
    let hposA := mkEqRefl (mkConst ``Bool)
      (mkApp4 (mkConst ``checkCodeOffsetsPosNat) lenC codeSizeC fnEntriesC symsAE)
    let hposB := mkEqRefl (mkConst ``Bool)
      (mkApp4 (mkConst ``checkCodeOffsetsPosNat) lenC codeSizeC fnEntriesC symsBE)
    let built6Pf := mkAppN (mkConst ``exists_roCodeImage_built6_of_sharded) (baseArgs ++
      #[symsAE, symsBE, hrc, hcodeE, hroDirs, mkConst (packNm ++ `packOk), hdo,
        mkConst (litNm ++ `shift_ok), sortedPf, mkConst (imgNm ++ `minKeyOk),
        mkConst (metaNm ++ `entriesOk), mkConst (metaNm ++ `entryNamesOk),
        mkConst (imgNm ++ `codeChain), mkConst (imgNm ++ `roChain),
        hvalFull, hnamesFull, hszEq, hroOffs, hfnEntries, hnx, hvalFn, hconf, hposA, hposB])
    addThm (imgNm ++ `built6) built6Pf
  else
    let builtPf := mkAppN (mkConst ``assembleX64RoCodeImage_of_sharded) (baseArgs ++
      #[hrc, hcodeE, hroDirs, mkConst (packNm ++ `packOk), hdo, mkConst (litNm ++ `shift_ok),
        sortedPf, mkConst (imgNm ++ `minKeyOk), mkConst (metaNm ++ `entriesOk),
        mkConst (metaNm ++ `entryNamesOk), mkConst (imgNm ++ `codeChain),
        mkConst (imgNm ++ `roChain), hvalFull, hnamesFull, hszEq, hroOffs, hfnEntries, hnx])
    addThm (imgNm ++ `built) builtPf

/-- Assemble a kernel-only (`compileIt := false`) `Nat`-literal image (`imgNm.{textNat, len,
entries, valid, shift_ok}`) avoiding `O(N^2)` base-10 C codegen on multi-hundred-KiB literals. -/
private def emitX64RoImgLit (imgNm metaNm : Name) (encsE exportsE : Lean.Expr) : MetaM Unit := do
  let starts ← readStarts3 "x64_ro_img_lit" metaNm
  let totalLen ← natOf "x64_ro_img_lit" "meta len" (mkConst (metaNm ++ `len))
  let acc ← assembleShardedNat "x64_ro_img_lit" (starts.map (·.1)) encsE
    (1 <<< (8 * totalLen)) false
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let entriesTy := mkListTy pairTy
  let textNm := imgNm ++ `textNat
  let lenNm := imgNm ++ `len
  let entriesNm := imgNm ++ `entries
  let validNm := imgNm ++ `valid
  addDef textNm natTy (lit acc) false (expose := true)
  addDef lenNm natTy (lit totalLen) false (expose := true)
  addDef entriesNm entriesTy (mkConst (metaNm ++ `entries)) false (expose := true)
  addEqTrue validNm
    (mkApp4 (mkConst ``CodeImage.checkValidNat) (mkConst textNm) (mkConst lenNm)
      (mkConst entriesNm) exportsE)
  let shiftLhs ← mkAppM ``HShiftRight.hShiftRight
    #[mkConst textNm, ← mkAppM ``HMul.hMul #[lit 8, mkConst lenNm]]
  addEqThm (imgNm ++ `shift_ok) natTy shiftLhs (lit 1)

/-- `x64_ro_img_lit img := meta with [enc0.rawNat, ...] exports gs` emits a noncomputable
kernel-checked `Nat` image literal without slow decimal C codegen. -/
scoped syntax "x64_ro_img_lit " ident " := " ident " with " term " exports " term : command

scoped elab_rules : command
  | `(x64_ro_img_lit $nm:ident := $metaId:ident with $encs exports $gs) => do
    let imgNm := (← getCurrNamespace) ++ nm.getId
    let metaNm ← resolveNsPrefix metaId `labels
    liftTermElabM do
      let encsE ← elabChecked encs (mkListTy (mkConst ``Nat))
      let gsE ← elabChecked gs (mkListTy (mkConst ``String))
      emitX64RoImgLit imgNm metaNm encsE gsE

/-- `x64_ro_pack pack := [sk0, ...] exports gs rodata ds` computes `codeSize` and `.rodata` packing
metadata (`pack.{codeSize, roStart, roDirs, roEntries, roRelocs, packOk, allExports}`). -/
scoped syntax "x64_ro_pack " ident " := " term " exports " term " rodata " term : command

scoped elab_rules : command
  | `(x64_ro_pack $nm:ident := $sks exports $gs rodata $ds) => do
    let packNm := (← getCurrNamespace) ++ nm.getId
    liftTermElabM do
      let sksE ← elabChecked sks (mkListTy (mkConst ``X64ChunkSketch))
      let gsE ← elabChecked gs (mkListTy (mkConst ``String))
      let dsE ← elabChecked ds (mkListTy (mkConst ``RodataDef))
      emitX64RoPack packNm sksE gsE dsE

/-- `x64_ro_chain_image_p img := code from codeChunks with [chk0, ...] ro roChk pack packNm
imgLit litNm using metaNm (sorted := sPf) exports gs rodata ds proof hcode`. -/
scoped syntax "x64_ro_chain_image_p " ident " := " term
  " from " term " with " "[" term,* "]" " ro " term
  " pack " ident " imgLit " ident " using " ident
  ("(" &"sorted" " := " term ")")?
  " exports " term " rodata " term " proof " term:max
  ("(" &"symsA" " := " term ")")? ("(" &"symsB" " := " term ")")? : command

scoped elab_rules : command
  | `(x64_ro_chain_image_p $nm:ident := $code from $chunks with [$[$chkTs],*] ro $roChk
        pack $packId:ident imgLit $litId:ident using $metaId:ident $[(sorted := $sPf?)]?
        exports $gs rodata $ds proof $hcode $[(symsA := $sA?)]? $[(symsB := $sB?)]?) => do
    let imgNm := (← getCurrNamespace) ++ nm.getId
    let packNm ← resolveNsPrefix packId `codeSize
    let litNm ← resolveNsPrefix litId `textNat
    let metaNm ← resolveNsPrefix metaId `labels
    liftTermElabM do
      let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
      let codeE ← elabChecked code (mkConst ``Kraken.X64.Program)
      let chunksE ← elabChecked chunks (mkListTy (mkConst ``Kraken.X64.Program))
      let chkEs ← chkTs.mapM elabUncheckedTerm
      let roChkE ← elabUncheckedTerm roChk
      let gsE ← elabChecked gs (mkListTy (mkConst ``String))
      let dsE ← elabChecked ds (mkListTy (mkConst ``RodataDef))
      let hcodeE ← elabUncheckedTerm hcode
      let sortedPf? ← sPf?.mapM elabUncheckedTerm
      let symsAB? ← match sA?, sB? with
        | some sA, some sB =>
          pure <| some (← elabChecked sA (mkListTy (mkConst ``Sym)),
                        ← elabChecked sB (mkListTy (mkConst ``Sym)))
        | _, _ => pure none
      emitX64RoChainImageClean imgNm packNm metaNm litNm rcE gsE codeE chunksE dsE
        chkEs roChkE hcodeE sortedPf? symsAB?

end

end LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
