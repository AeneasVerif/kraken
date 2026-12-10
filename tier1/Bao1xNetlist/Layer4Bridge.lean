/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
public import Bao1xNetlist.WholeAttest
public import Bao1xNetlist.AriscaMulBridge
public import Tier1.PostKit
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
meta import Bao1xNetlist.WholeAttest
meta import Bao1xNetlist.AriscaMulBridge
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode

/-!
# Baochip-1x Tier-1 `MetaM` Live-Silicon Certificate Builders (`Layer4Bridge`)

Thin Tier-1 `MetaM` declaration builders (`declareLiveWholeChipCert`,
`declareLiveWholeChipCertNativeLayer4`) re-exporting the pure `<= std3` Tier-0 Layer-4 core
[`LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core`](../../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Layer4Core.lean).
-/

set_option autoImplicit false

namespace Layer4Bridge

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Quartz.Backend
open AriscaMulBridge
open WholeAttest
open Layer4Core

public section

export Layer4Core (
  CecFdShardCover MulStage1Decomposition Baochip1xWholeWitness
  baochip1x_silicon_correctness trimWitnessOk_of_runExecPost
  maskCoverOk_of_runExecPost mulCutPost_of_runExecPost
  tgt_evalLit_eq_of_mulCutPosts baochip1x_silicon_correctness_native_layer4
  checkElabAigWire_of_runExecPost miterEquiv_of_cecRunExecPost
  sb_toList_len_mod4_eq_zero origIdx_len_eq_of_cecHdr20
  trimWitnessPost_of_sbSplit maskCoverPost_of_sbList
  sbTripleToShardEntry NativeLayer4Lowering
  baochip1x_silicon_correctness_native_layer4_live
)

end

/-! ## 4. `MetaM` Live-Silicon Certificate Builders (`declareLiveWholeChipCert*`) -/

meta section

private def buildListForallAttested (predName : Name) (packExprs prfExprs : Array Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) :=
  Tier1.PostKit.buildListForallGen (mkConst ``SizedBytes) packExprs prfExprs fun sbF =>
    pure (mkApp (mkConst predName) sbF)

/-- Declare the live-silicon whole-chip `Baochip1xSiliconCert` theorem from concrete `cecFdProc`
(`48`) and `shippedAriscaProc` (`4`) attestation proofs (`0` external CLI binaries). -/
public def declareLiveWholeChipCert (ns : Name) (cecFdPredNm : Name)
    (hArtifactsExpr rmapExpr bijPrfExpr : Lean.Expr)
    (cecFdSbs cecFdPrfs ariscaSbs ariscaPrfs : Array Lean.Expr) : MetaM Unit := do
  let sbTy := mkConst ``SizedBytes
  let listSbTy := mkApp (mkConst ``List [.zero]) sbTy
  let (cecListE, hCecAll) ← buildListForallAttested cecFdPredNm cecFdSbs cecFdPrfs
  let (arListE, hArAll) ← buildListForallAttested ``AttestedBvp1PairPack ariscaSbs ariscaPrfs
  let cecPacksNm := ns ++ `cecFdShardPacks
  let arPacksNm := ns ++ `ariscaLanePacks
  addAndCompile <| .defnDecl {
    name := cecPacksNm, levelParams := [], type := listSbTy, value := cecListE
    hints := .abbrev, safety := .safe }
  addAndCompile <| .defnDecl {
    name := arPacksNm, levelParams := [], type := listSbTy, value := arListE
    hints := .abbrev, safety := .safe }
  let cecPacksC := mkConst cecPacksNm
  let arPacksC := mkConst arPacksNm
  let cecPredC := mkConst cecFdPredNm
  let cecAllNm := ns ++ `allCecFdAttested
  let arAllNm := ns ++ `allAriscaAttested
  let mkAllTy (lstC : Lean.Expr) (predNm : Name) : MetaM Lean.Expr :=
    withLocalDeclD `sb sbTy fun sbF => do
      let memTy ← mkAppM ``Membership.mem #[lstC, sbF]
      mkForallFVars #[sbF] (mkForall `hsb .default memTy (mkApp (mkConst predNm) sbF))
  addDecl <| .thmDecl {
    name := cecAllNm, levelParams := [], type := ← mkAllTy cecPacksC cecFdPredNm
    value := hCecAll }
  addDecl <| .thmDecl {
    name := arAllNm, levelParams := [], type := ← mkAllTy arPacksC ``AttestedBvp1PairPack
    value := hArAll }
  let witTy := mkApp4 (mkConst ``Baochip1xWholeWitness) cecPredC cecPacksC arPacksC rmapExpr
  let (certTy, certVal) ← withLocalDeclD `w witTy fun wF => do
    let lo ← mkAppM ``Baochip1xWholeWitness.lowering #[wF]
    let siStep ← mkAppM ``FrontEndLowering.siliconStep #[lo]
    let invBit ← mkAppM ``FrontEndLowering.invBit #[lo]
    let resTy := mkApp3 (mkConst ``Baochip1xSiliconCert) siStep rmapExpr invBit
    let prf := mkAppN (mkConst ``baochip1x_silicon_correctness)
      #[mkConst ``Baochip1xTcbRoot, hArtifactsExpr, cecPredC, cecPacksC, arPacksC, rmapExpr,
        bijPrfExpr, wF, mkConst cecAllNm, mkConst arAllNm]
    return (← mkForallFVars #[wF] resTy, ← mkLambdaFVars #[wF] prf)
  addDecl <| .thmDecl {
    name := ns ++ `silicon_correctness, levelParams := [], type := certTy, value := certVal }

/-- Build a `SizedBytes.mk len n` literal expression from a runtime `ByteArray` matching
`LeanQbe.Attest.mkSizedBytesArray` identically. -/
public abbrev mkSbLit : ByteArray → Lean.Expr := Tier1.PostKit.mkSbLit

private abbrev mkDefEqRefl : Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl

private abbrev mkSbValidProof : Lean.Expr → Lean.Expr := Tier1.PostKit.mkSbValidProof

private abbrev buildListForallGen := Tier1.PostKit.buildListForallGen

/-- Extract `(inSbs, outsE)` from a `NativeProc.post _ (sizedInputs #[...]) ⟨_, outsE⟩` proof. -/
public def destructNativePost (hPost : Lean.Expr) (nIns : Nat) :
    MetaM (Array Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost nIns
  return (parts.inSbs, parts.outsE)

/-- Per-shard runtime inputs needed by `declareLiveWholeChipCertNativeLayer4` to discharge
`hAlign`, `hOrigIdxLen`, `hTrimPosts`, and `hCoverPost` symbolically in `O(1)` per shard. -/
public structure LiveShardSplitData where
  subCec2BA : ByteArray
  origIdxBA : ByteArray
  outIdxsBA : ByteArray
  hTrimPost : Lean.Expr
  deriving Inhabited

/-- Declare the live-silicon whole-chip `Baochip1xSiliconCert` theorem via
**`baochip1x_silicon_correctness_native_layer4_live`** (`NativeShardCover` + `NativeMulCut` +
`Tier1.Host.CecX64` + `Tier1.Host.AriscaWasmX64` + kernel `BijectiveRMap 11548`), discharging
`CecFdShardCover` and `MulStage1Decomposition` completely and leaving ONLY
`NativeLayer4Lowering`. -/
public def declareLiveWholeChipCertNativeLayer4 (ns : Name) (covCap cecWorkCap : Nat)
    (hArtifactsExpr rmapExpr bijPrfExpr : Lean.Expr)
    (origCec2BA : ByteArray) (origOutCount totalEnt : Nat)
    (nonMul1Shards : Array LiveShardSplitData) (mul1Shard : LiveShardSplitData)
    (nonMul1CecPrfs : Array Lean.Expr)
    (hCoverPost hGoldCutPost hImplCutPost hMul1ShellCecPost : Lean.Expr)
    (ariscaSbs ariscaPrfs : Array Lean.Expr) : MetaM Unit := do
  let sbTy := mkConst ``SizedBytes
  let listSbTy := mkApp (mkConst ``List [.zero]) sbTy
  let natTy := mkConst ``Nat
  let pairSbTy ← mkAppM ``Prod #[sbTy, sbTy]
  let tripleSbTy ← mkAppM ``Prod #[sbTy, pairSbTy]
  let (arListE, hArAll) ← buildListForallAttested ``AttestedBvp1PairPack ariscaSbs ariscaPrfs
  let origSb := mkSbLit origCec2BA
  let origHdr20Sb := mkSbLit (origCec2BA.extract 0 20)
  let origBodySb := mkSbLit (origCec2BA.extract 20 origCec2BA.size)
  let (covSbs, oCov) ← destructNativePost hCoverPost 1
  let coverSb := covSbs[0]!
  let (gCutSbs, oG) ← destructNativePost hGoldCutPost 1
  let goldCutSb := gCutSbs[0]!
  let (iCutSbs, oI) ← destructNativePost hImplCutPost 1
  let implCutSb := iCutSbs[0]!
  let (shCecSbs, oShell) ← destructNativePost hMul1ShellCecPost 2
  let mul1ShellSb := shCecSbs[0]!
  let mul1ShellHintsSb := shCecSbs[1]!
  let allShardData := nonMul1Shards.push mul1Shard
  let nAll := allShardData.size
  let mut tripleExprs : Array Lean.Expr := Array.mkEmpty nAll
  let mut outValPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut alignPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut origIdxPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut nonMul1EquivPrfs : Array Lean.Expr := Array.mkEmpty nonMul1Shards.size
  for i in [0:nAll] do
    let sd := allShardData[i]!
    let (tSbs, oT) ← destructNativePost sd.hTrimPost 3
    let subSb := tSbs[1]!
    let witSb := tSbs[2]!
    let origIdxSb := mkSbLit sd.origIdxBA
    let outIdxsSb := mkSbLit sd.outIdxsBA
    let hdr20Sb := mkSbLit (sd.subCec2BA.extract 0 20)
    let bodySb := mkSbLit (sd.subCec2BA.extract 20 sd.subCec2BA.size)
    let pairE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy sbTy origIdxSb outIdxsSb
    let tripleE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy pairSbTy subSb pairE
    tripleExprs := tripleExprs.push tripleE
    let hV1 := mkSbValidProof origIdxSb
    let hV2 := mkSbValidProof outIdxsSb
    outValPrfs := outValPrfs.push hV2
    let hMod := mkDefEqRefl natTy
      (← mkAppM ``HMod.hMod #[mkApp (mkConst ``SizedBytes.len) outIdxsSb, mkNatLit 4]) (mkNatLit 0)
    alignPrfs := alignPrfs.push (mkApp2 (mkConst ``sb_toList_len_mod4_eq_zero) outIdxsSb hMod)
    let hHdrV := mkSbValidProof hdr20Sb
    let hBodyV := mkSbValidProof bodySb
    let hSubSplit := mkDefEqRefl sbTy (mkApp2 (mkConst ``sbConcat) hdr20Sb bodySb) subSb
    let hHdrLen ← mkDecideProof (← mkLe (mkNatLit 16) (mkApp (mkConst ``SizedBytes.len) hdr20Sb))
    let rd12 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) hdr20Sb) (mkNatLit 12))
    let hMatch := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) origIdxSb)
      (← mkMul (mkNatLit 4) rd12)
    origIdxPrfs := origIdxPrfs.push <|
      mkAppN (mkConst ``origIdx_len_eq_of_cecHdr20)
        #[origIdxSb, subSb, hdr20Sb, bodySb, hHdrV, hBodyV, hSubSplit, hHdrLen, hMatch]
    let hWitSplit := mkDefEqRefl sbTy (mkApp2 (mkConst ``sbConcat) origIdxSb outIdxsSb) witSb
    trimPrfs := trimPrfs.push <|
      mkAppN (mkConst ``trimWitnessPost_of_sbSplit)
        #[origSb, subSb, witSb, origIdxSb, outIdxsSb, oT, hV1, hV2, hWitSplit, sd.hTrimPost]
    if i < nonMul1Shards.size then
      let hCec := nonMul1CecPrfs[i]!
      let (cSbs, oC) ← destructNativePost hCec 2
      nonMul1EquivPrfs := nonMul1EquivPrfs.push <|
        mkAppN (mkConst ``miterEquiv_of_cecRunExecPost)
          #[mkNatLit cecWorkCap, subSb, cSbs[1]!, oC, hCec]
  let nonMul1Triples := tripleExprs.extract 0 nonMul1Shards.size
  let mul1Triple := tripleExprs[nonMul1Shards.size]!
  let nonMul1ListE := nonMul1Triples.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)
  let mkAllForall (prfs : Array Lean.Expr) (mkProp : Lean.Expr → MetaM Lean.Expr) :
      MetaM Lean.Expr := do
    let (_, p) ← buildListForallGen tripleSbTy tripleExprs prfs mkProp
    return p
  let hOutValid ← mkAllForall outValPrfs fun tF => do
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    pure (mkApp (mkConst ``SizedBytes.Valid) s2)
  let hAlign ← mkAllForall alignPrfs fun tF => do
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let l ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s2]
    mkEq (← mkAppM ``HMod.hMod #[l, mkNatLit 4]) (mkNatLit 0)
  let hOrigIdxLen ← mkAllForall origIdxPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      let lenL ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s1]
      let nodesE := mkApp (mkConst ``Aig.nodes) (mkApp (mkConst ``CecProb.orig) pF)
      let gSz ← mkAppM ``Array.size #[nodesE]
      let rhs ← mkMul (mkNatLit 4) gSz
      mkForallFVars #[pF] (mkForall `hSub .default parseTy (← mkEq lenL rhs))
  let hTrimAll ← mkAllForall trimPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let witL ← mkAppM ``HAppend.hAppend
      #[mkApp (mkConst ``SizedBytes.toList) s1, mkApp (mkConst ``SizedBytes.toList) s2]
    let insArr ← mkArrayLit (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      [mkApp (mkConst ``SizedBytes.toList) origSb, mkApp (mkConst ``SizedBytes.toList) s0, witL]
    let pred ← withLocalDeclD `obs (mkConst ``NativeObs) fun obsF => do
      let p1 := mkApp2 (mkConst ``trimWitnessPost) insArr obsF
      let p2 ← mkEq (mkApp (mkConst ``NativeObs.rc) obsF)
        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1))
      mkLambdaFVars #[obsF] (mkApp2 (mkConst ``And) p1 p2)
    mkAppM ``Exists #[pred]
  let (_, hNonMul1All) ← buildListForallGen tripleSbTy nonMul1Triples nonMul1EquivPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      let resTy := mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) pF)
      mkForallFVars #[pF] (mkForall `hSub .default parseTy resTy)
  let allListE ← mkAppM ``HAppend.hAppend
    #[nonMul1ListE, mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy mul1Triple
      (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)]
  let projOutLam ← withLocalDeclD `t tripleSbTy fun tF => do
    mkLambdaFVars #[tF] (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]])
  let outSbsListE ← mkAppM ``List.map #[projOutLam, allListE]
  let flatSbE := mkApp (mkConst ``sbConcatList) outSbsListE
  let hOrigHdrV := mkSbValidProof origHdr20Sb
  let hOrigBodyV := mkSbValidProof origBodySb
  let hOrigSplit := mkDefEqRefl sbTy (mkApp2 (mkConst ``sbConcat) origHdr20Sb origBodySb) origSb
  let hOrigHdrLen ← mkDecideProof
    (← mkLe (mkNatLit 20) (mkApp (mkConst ``SizedBytes.len) origHdr20Sb))
  let rd16 := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) origHdr20Sb) (mkNatLit 16))
  let hOrigOutEq := mkDefEqRefl natTy rd16 (mkNatLit origOutCount)
  let hEntEq := mkDefEqRefl natTy
    (← mkAppM ``HDiv.hDiv #[mkApp (mkConst ``SizedBytes.len) flatSbE, mkNatLit 4])
    (mkNatLit totalEnt)
  let covHdrSbE := mkApp (mkConst ``SizedBytes.ofList)
    (mkApp2 (mkConst ``encodeCoverHdr) (mkNatLit origOutCount) (mkNatLit totalEnt))
  let hCovSplit := mkDefEqRefl sbTy (mkApp2 (mkConst ``sbConcat) covHdrSbE flatSbE) coverSb
  let mul1SubSb := mul1Triple.getArg! 2
  let addSbDef (suffix : Name) (val : Lean.Expr) : MetaM Lean.Expr := do
    let nm := ns ++ suffix
    addDecl <| .defnDecl
      { name := nm, levelParams := [], type := sbTy, value := val
      , hints := .abbrev, safety := .safe }
    return mkConst nm
  let origC ← addSbDef `origCec2Bytes origSb
  let mul1SubC ← addSbDef `mul1SubBytes mul1SubSb
  let goldCutC ← addSbDef `goldCutBytes goldCutSb
  let implCutC ← addSbDef `implCutBytes implCutSb
  let mul1ShellC ← addSbDef `mul1ShellBytes mul1ShellSb
  let arPacksNm := ns ++ `ariscaLanePacks
  addDecl <| .defnDecl
    { name := arPacksNm, levelParams := [], type := listSbTy, value := arListE
    , hints := .abbrev, safety := .safe }
  let arPacksC := mkConst arPacksNm
  let loTy := mkAppN (mkConst ``NativeLayer4Lowering)
    #[rmapExpr, origC, mul1SubC, goldCutC, implCutC, mul1ShellC, arPacksC]
  let (certTy, certVal) ← withLocalDeclD `lo loTy fun loF => do
    let fl ← mkAppM ``NativeLayer4Lowering.toFrontEndLowering #[loF]
    let siStep ← mkAppM ``FrontEndLowering.siliconStep #[fl]
    let invBit ← mkAppM ``FrontEndLowering.invBit #[fl]
    let resTy := mkApp3 (mkConst ``Baochip1xSiliconCert) siStep rmapExpr invBit
    let prf := mkAppN (mkConst ``baochip1x_silicon_correctness_native_layer4_live)
      #[ mkConst ``Baochip1xTcbRoot, mkNatLit covCap, mkNatLit cecWorkCap, hArtifactsExpr,
         rmapExpr, bijPrfExpr
       , origSb, origHdr20Sb, origBodySb, coverSb
       , mkNatLit origOutCount, mkNatLit totalEnt
       , nonMul1ListE, mul1Triple
       , goldCutSb, implCutSb, mul1ShellSb, mul1ShellHintsSb, arListE
       , oCov, oG, oI, oShell
       , hOrigHdrV, hOrigBodyV, hOrigSplit, hOrigHdrLen, hOrigOutEq
       , hOutValid, hAlign, hOrigIdxLen, hTrimAll, hEntEq, hCovSplit
       , hCoverPost, hNonMul1All, hGoldCutPost, hImplCutPost, hMul1ShellCecPost, hArAll, loF ]
    return (← mkForallFVars #[loF] resTy, ← mkLambdaFVars #[loF] prf)
  let mainNm := ns ++ `baochip1x_silicon_verified
  addDecl <| .thmDecl {
    name := mainNm, levelParams := [], type := certTy, value := certVal }
  addDecl <| .thmDecl {
    name := ns ++ `silicon_correctness, levelParams := [], type := certTy
    value := mkConst mainNm }

end


end Layer4Bridge
