/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.ZeroGapCore
public import Bao1xNetlist.WholeAttest
public import Bao1xNetlist.AriscaMulBridge
public import Tier1.PostKit
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.ZeroGapCore
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts
meta import Bao1xNetlist.WholeAttest
meta import Bao1xNetlist.AriscaMulBridge
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
meta import LeanQbe.T.Examples.Cec.MulCutNative.Cert
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound

/-!
# Baochip-1x Tier-1 `MetaM` Zero-Gap Ground Certificate Builder (`ZeroGapBridge`)

Thin Tier-1 `MetaM` declaration builder (`LiveZeroGapBundle`, `declareLiveWholeChipCertZeroGap`)
wiring the pure `<= std3` Tier-0 core `ZeroGapCore`
([`ZeroGapCore.lean`](../../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/ZeroGapCore.lean))
and `WholeAttest.Baochip1xTcbRoot` into the 100% closed zero-hypothesis ground theorems
`Live.baochip1x_silicon_verified` and `Live.silicon_correctness`.
-/

set_option autoImplicit false

namespace ZeroGapBridge

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open AriscaBridge
open AriscaMulBridge
open WholeAttest
open Layer4Core
open ZeroGapCore

meta section

public abbrev mkSbLit : ByteArray → Lean.Expr := Tier1.PostKit.mkSbLit

private abbrev mkDefEqRefl : Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl

private abbrev mkSbValidProof : Lean.Expr → Lean.Expr := Tier1.PostKit.mkSbValidProof

private abbrev buildListForallGen := Tier1.PostKit.buildListForallGen

public def buildListForallAttested (predName : Name) (packExprs prfExprs : Array Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) :=
  Tier1.PostKit.buildListForallGen (mkConst ``SizedBytes) packExprs prfExprs fun sbF =>
    pure (mkApp (mkConst predName) sbF)

/-- Extract `(inSbs, outsE)` from a `NativeProc.post _ (sizedInputs #[...]) ⟨_, outsE⟩` proof. -/
public def destructNativePost (hPost : Lean.Expr) (nIns : Nat) :
    MetaM (Array Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost nIns
  return (parts.inSbs, parts.outsE)

/-- Per-shard runtime inputs needed by `declareLiveWholeChipCertZeroGap` to discharge
`hAlign`, `hOrigIdxLen`, `hTrimPosts`, and `hCoverPost` symbolically in `O(1)` per shard. -/
public structure LiveShardSplitData where
  subCec2BA : ByteArray
  origIdxBA : ByteArray
  outIdxsBA : ByteArray
  hTrimPost : Lean.Expr
  deriving Inhabited

/-- Factor a large proof term out as a top-level theorem declaration so kernel WHNF memory
stays bounded and `zeroGap_exists` checks in milliseconds. -/
private def addCheckedThm (ns : Name) (tag : String) (val : Lean.Expr) : MetaM Lean.Expr := do
  let nm := ns ++ Name.mkSimple s!"_chk_{tag}"
  addDecl <| .thmDecl { name := nm, levelParams := [], type := ← inferType val, value := val }
  return mkConst nm

end

/-! ## 5. `MetaM` Zero-Gap Ground Theorem Builder (`declareLiveWholeChipCertZeroGap`) -/

meta section

/-- All runtime buffers & live `runExec` postconditions needed by
`declareLiveWholeChipCertZeroGap` to emit the 100% closed zero-hypothesis
`Live.baochip1x_silicon_verified` + `Live.silicon_correctness` ground theorems. -/
public structure LiveZeroGapBundle where
  covCap            : Nat
  cecWorkCap        : Nat
  hArtifactsExpr    : Lean.Expr
  nlSbExpr          : Lean.Expr
  hVexShaExpr       : Lean.Expr
  elabSbExpr        : Lean.Expr
  rmapExpr          : Lean.Expr
  bijPrfExpr        : Lean.Expr
  rmapFwdExpr       : Lean.Expr
  rmapInvExpr       : Lean.Expr
  rmapChkExpr       : Lean.Expr
  invBitMask        : Nat
  origCec2BA        : ByteArray
  origOutCount      : Nat
  totalEnt          : Nat
  nonMul1Shards     : Array LiveShardSplitData
  mul1Shard         : LiveShardSplitData
  nonMul1CecPrfs    : Array Lean.Expr
  hCoverPost        : Lean.Expr
  hGoldCutPost      : Lean.Expr
  hImplCutPost      : Lean.Expr
  hMulLinkPost      : Lean.Expr
  hMul1ShellCecPost : Lean.Expr
  ariscaSbs         : Array Lean.Expr
  ariscaPrfs        : Array Lean.Expr
  hModWordPost      : Lean.Expr
  hElabPost         : Lean.Expr
  hEmapPost         : Lean.Expr
  hVspPost          : Lean.Expr
  mwwBA             : ByteArray
  emapBA            : ByteArray

private def rdU32BAHelper (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8) |||
  ((ba.get! (off + 2)).toNat <<< 16) ||| ((ba.get! (off + 3)).toNat <<< 24)

private structure ShardMulProofs where
  origHdr20Sb   : Lean.Expr
  origBodySb    : Lean.Expr
  nonMul1ListE  : Lean.Expr
  mul1Triple    : Lean.Expr
  hOrigHdrV     : Lean.Expr
  hOrigBodyV    : Lean.Expr
  hOrigSplit    : Lean.Expr
  hOrigHdrLen   : Lean.Expr
  hOrigOutEq    : Lean.Expr
  hOutValid     : Lean.Expr
  hAlign        : Lean.Expr
  hOrigIdxLen   : Lean.Expr
  hTrimAll      : Lean.Expr
  hEntEq        : Lean.Expr
  hCovSplit     : Lean.Expr
  hNonMul1All   : Lean.Expr
  hMulBufLens   : Lean.Expr
  hCutsValid    : Lean.Expr
  hCutsFrame    : Lean.Expr
  hLanesFrame   : Lean.Expr

private def mkBltLen (sbE : Lean.Expr) : Lean.Expr :=
  mkDefEqRefl (mkConst ``Bool)
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) sbE))
      (mkNatLit 4294967296))
    (mkConst ``Bool.true)

private def mkAllBltLen (bsE : Lean.Expr) : Lean.Expr :=
  let sbTy := mkConst ``SizedBytes
  let lam := mkLambda `b .default sbTy
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) (mkBVar 0)))
      (mkNatLit 4294967296))
  mkDefEqRefl (mkConst ``Bool) (mkApp3 (mkConst ``List.all [.zero]) sbTy bsE lam) (mkConst ``Bool.true)

private def mkSbConcatEq (a b full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_eq_of_fast)
    #[a, b, full, mkBltLen a,
      mkDefEqRefl (mkConst ``SizedBytes) (mkApp2 (mkConst ``sbConcatFast) a b) full]

private def mkSbConcat3Eq (a b c full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat3_eq_of_fast)
    #[a, b, c, full, mkBltLen a, mkBltLen b,
      mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp2 (mkConst ``sbConcatFast) b c)) full]

private def mkSbConcatListEq (bsE full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcatList_eq_of_fast)
    #[bsE, full, mkAllBltLen bsE,
      mkDefEqRefl (mkConst ``SizedBytes) (mkApp (mkConst ``sbConcatListFast) bsE) full]

private def mkSbConcatAndListEq (a bsE full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_sbConcatList_eq_of_fast)
    #[a, bsE, full, mkBltLen a, mkAllBltLen bsE,
      mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp (mkConst ``sbConcatListFast) bsE)) full]

private def buildZeroGapShardAndMulProofs (ns : Name) (b : LiveZeroGapBundle)
    (origSb coverSb goldCutSb implCutSb mul1ShellSb cutsAndSubSb bvpLanesSb arListE : Lean.Expr) :
    MetaM ShardMulProofs := do
  let sbTy := mkConst ``SizedBytes
  let natTy := mkConst ``Nat
  let pairSbTy ← mkAppM ``Prod #[sbTy, sbTy]
  let tripleSbTy ← mkAppM ``Prod #[sbTy, pairSbTy]
  let allShardData := b.nonMul1Shards.push b.mul1Shard
  let nAll := allShardData.size
  let mut tripleExprs : Array Lean.Expr := Array.mkEmpty nAll
  let mut outValPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut alignPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut origIdxPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut nonMul1EquivPrfs : Array Lean.Expr := Array.mkEmpty b.nonMul1Shards.size
  for i in [0:nAll] do
    let sd := allShardData[i]!
    let (tSbs, oT) ← destructNativePost sd.hTrimPost 3
    let subSb := tSbs[1]!; let witSb := tSbs[2]!
    let origIdxSb := mkSbLit sd.origIdxBA; let outIdxsSb := mkSbLit sd.outIdxsBA
    let hdr20Sb := mkSbLit (sd.subCec2BA.extract 0 20)
    let bodySb := mkSbLit (sd.subCec2BA.extract 20 sd.subCec2BA.size)
    let pairE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy sbTy origIdxSb outIdxsSb
    let tripleE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy pairSbTy subSb pairE
    tripleExprs := tripleExprs.push tripleE
    let hV1 := mkSbValidProof origIdxSb; let hV2 := mkSbValidProof outIdxsSb
    outValPrfs := outValPrfs.push hV2
    let hMod := mkDefEqRefl natTy
      (← mkAppM ``HMod.hMod #[mkApp (mkConst ``SizedBytes.len) outIdxsSb, mkNatLit 4]) (mkNatLit 0)
    alignPrfs := alignPrfs.push (mkApp2 (mkConst ``sb_toList_len_mod4_eq_zero) outIdxsSb hMod)
    let hHdrV := mkSbValidProof hdr20Sb; let hBodyV := mkSbValidProof bodySb
    let hSubSplit := mkSbConcatEq hdr20Sb bodySb subSb
    let hHdrLen ← mkDecideProof (← mkLe (mkNatLit 16) (mkApp (mkConst ``SizedBytes.len) hdr20Sb))
    let rd12 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) hdr20Sb) (mkNatLit 12))
    let hMatch := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) origIdxSb)
      (← mkMul (mkNatLit 4) rd12)
    origIdxPrfs := origIdxPrfs.push <|
      mkAppN (mkConst ``origIdx_len_eq_of_cecHdr20)
        #[origIdxSb, subSb, hdr20Sb, bodySb, hHdrV, hBodyV, hSubSplit, hHdrLen, hMatch]
    let hWitSplit := mkSbConcatEq origIdxSb outIdxsSb witSb
    trimPrfs := trimPrfs.push <|
      mkAppN (mkConst ``trimWitnessPost_of_sbSplit)
        #[origSb, subSb, witSb, origIdxSb, outIdxsSb, oT, hV1, hV2, hWitSplit, sd.hTrimPost]
    if i < b.nonMul1Shards.size then
      let hCec := b.nonMul1CecPrfs[i]!
      let (cSbs, oC) ← destructNativePost hCec 2
      nonMul1EquivPrfs := nonMul1EquivPrfs.push <|
        mkAppN (mkConst ``miterEquiv_of_cecRunExecPost)
          #[mkNatLit b.cecWorkCap, subSb, cSbs[1]!, oC, hCec]
  let nonMul1Triples := tripleExprs.extract 0 b.nonMul1Shards.size
  let mul1Triple := tripleExprs[b.nonMul1Shards.size]!
  let mul1SubSb := mul1Triple.getArg! 2
  let nonMul1ListE := nonMul1Triples.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)
  let mkAllForall (prfs : Array Lean.Expr) (mkProp : Lean.Expr → MetaM Lean.Expr) :
      MetaM Lean.Expr := do
    let (_, p) ← buildListForallGen tripleSbTy tripleExprs prfs mkProp; return p
  let hOutValid ← mkAllForall outValPrfs fun tF => do
    pure (mkApp (mkConst ``SizedBytes.Valid) (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]))
  let hAlign ← mkAllForall alignPrfs fun tF => do
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let l ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s2]
    mkEq (← mkAppM ``HMod.hMod #[l, mkNatLit 4]) (mkNatLit 0)
  let hOrigIdxLen ← mkAllForall origIdxPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]; let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      let lenL ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s1]
      let gSz ← mkAppM ``Array.size
        #[mkApp (mkConst ``Aig.nodes) (mkApp (mkConst ``CecProb.orig) pF)]
      mkForallFVars #[pF] (mkForall `hSub .default parseTy (← mkEq lenL (← mkMul (mkNatLit 4) gSz)))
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
      mkForallFVars #[pF] (mkForall `hSub .default parseTy
        (mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) pF)))
  let allListE ← mkAppM ``HAppend.hAppend
    #[nonMul1ListE, mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy mul1Triple
      (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)]
  let projOutLam ← withLocalDeclD `t tripleSbTy fun tF => do
    mkLambdaFVars #[tF] (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]])
  let flatListE ← mkAppM ``List.map #[projOutLam, allListE]
  let flatSbE := mkApp (mkConst ``sbConcatList) flatListE
  let origHdr20Sb := mkSbLit (b.origCec2BA.extract 0 20)
  let origBodySb := mkSbLit (b.origCec2BA.extract 20 b.origCec2BA.size)
  let hOrigHdrV := mkSbValidProof origHdr20Sb; let hOrigBodyV := mkSbValidProof origBodySb
  let hOrigSplit := mkSbConcatEq origHdr20Sb origBodySb origSb
  let hOrigHdrLen ← mkDecideProof
    (← mkLe (mkNatLit 20) (mkApp (mkConst ``SizedBytes.len) origHdr20Sb))
  let rd16 := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) origHdr20Sb) (mkNatLit 16))
  let hOrigOutEq := mkDefEqRefl natTy rd16 (mkNatLit b.origOutCount)
  let hEntEq := mkDefEqRefl natTy
    (← mkAppM ``HDiv.hDiv #[mkApp (mkConst ``SizedBytes.len) flatSbE, mkNatLit 4])
    (mkNatLit b.totalEnt)
  let covHdrSbE := mkApp (mkConst ``SizedBytes.ofList)
    (mkApp2 (mkConst ``encodeCoverHdr) (mkNatLit b.origOutCount) (mkNatLit b.totalEnt))
  let hCovSplit := mkSbConcatAndListEq covHdrSbE flatListE coverSb
  let p32 := mkNatLit (2 ^ 32)
  let mkLenLt (sbE : Lean.Expr) : MetaM Lean.Expr := do
    mkDecideProof (← mkLt (mkApp (mkConst ``SizedBytes.len) sbE) p32)
  let arVLPrfs ← b.ariscaSbs.mapM fun sbE => do
    mkAppM ``And.intro #[mkSbValidProof sbE, ← mkLenLt sbE]
  let (_, hArVLAll) ← buildListForallGen sbTy b.ariscaSbs arVLPrfs fun sbF => do
    mkAppM ``And #[mkApp (mkConst ``SizedBytes.Valid) sbF,
      ← mkLt (mkApp (mkConst ``SizedBytes.len) sbF) p32]
  let hMulBufLens ← mkAppM ``And.intro #[← mkLenLt mul1SubSb,
    ← mkAppM ``And.intro #[← mkLenLt mul1ShellSb,
      ← mkAppM ``And.intro #[← mkLenLt goldCutSb,
        ← mkAppM ``And.intro #[← mkLenLt implCutSb, hArVLAll]]]]
  let hCutsValid ← mkAppM ``And.intro #[mkSbValidProof mul1SubSb,
    ← mkAppM ``And.intro #[mkSbValidProof mul1ShellSb,
      ← mkAppM ``And.intro #[mkSbValidProof goldCutSb, mkSbValidProof implCutSb]]]
  let cutsListE := [mul1SubSb, mul1ShellSb, goldCutSb, implCutSb].foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) sbTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) sbTy)
  let hCutsFrame := mkSbConcatListEq (mkApp (mkConst ``frameSbList) cutsListE) cutsAndSubSb
  let hLanesFrame := mkSbConcatListEq (mkApp (mkConst ``frameSbList) arListE) bvpLanesSb
  let hOrigSplit ← addCheckedThm ns "origSplit" hOrigSplit
  let hOrigOutEq ← addCheckedThm ns "origOutEq" hOrigOutEq
  let hOutValid ← addCheckedThm ns "outValid" hOutValid
  let hAlign ← addCheckedThm ns "align" hAlign
  let hOrigIdxLen ← addCheckedThm ns "origIdxLen" hOrigIdxLen
  let hTrimAll ← addCheckedThm ns "trimAll" hTrimAll
  let hEntEq ← addCheckedThm ns "entEq" hEntEq
  let hCovSplit ← addCheckedThm ns "covSplit" hCovSplit
  let hNonMul1All ← addCheckedThm ns "nonMul1All" hNonMul1All
  let hMulBufLens ← addCheckedThm ns "mulBufLens" hMulBufLens
  let hCutsValid ← addCheckedThm ns "cutsValid" hCutsValid
  let hCutsFrame ← addCheckedThm ns "cutsFrame" hCutsFrame
  let hLanesFrame ← addCheckedThm ns "lanesFrame" hLanesFrame
  return { origHdr20Sb, origBodySb, nonMul1ListE, mul1Triple, hOrigHdrV, hOrigBodyV, hOrigSplit
         , hOrigHdrLen, hOrigOutEq, hOutValid, hAlign, hOrigIdxLen, hTrimAll, hEntEq, hCovSplit
         , hNonMul1All, hMulBufLens, hCutsValid, hCutsFrame, hLanesFrame }

private structure BoundarySliceProofs where
  hWordHdr   : Lean.Expr
  hEmapDims  : Lean.Expr
  hOrigAVal  : Lean.Expr
  hMwwInPi   : Lean.Expr
  hMwwInSt   : Lean.Expr
  hEmapPiBnd : Lean.Expr
  hEmapFlop  : Lean.Expr
  hRmapAgree : Lean.Expr
  hPoIdxEq   : Lean.Expr

private def buildZeroGapBoundaryProofs (ns : Name) (b : LiveZeroGapBundle)
    (invMaskC origSb wordWitSb emapSb : Lean.Expr)
    (sm : ShardMulProofs) : MetaM BoundarySliceProofs := do
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``Baochip1xState)
  let inSzE := mkApp (mkConst ``QType.size) (mkConst ``Baochip1xSiliconWrapIn)
  let outSzE := mkApp (mkConst ``QType.size) (mkConst ``Baochip1xOut)
  let nFns := rdU32BAHelper b.mwwBA 4
  let nFr := rdU32BAHelper b.mwwBA 8
  let nSl := rdU32BAHelper b.mwwBA 12
  let nSL := rdU32BAHelper b.mwwBA 16
  let nAux := rdU32BAHelper b.mwwBA 20
  let rootFrOff := mwwFrameMetaOff nFns + 8 * (nFr - 1)
  let rootBase := rdU32BAHelper b.mwwBA (rootFrOff + 4)
  let rootSlOff := mwwSlotMetaOff nFns nFr + 12 * rootBase
  let rootInLitOff := rdU32BAHelper b.mwwBA rootSlOff
  let piByteOff := mwwSlotLitsOff nFns nFr nSl + 4 * rootInLitOff
  let stByteOff := piByteOff + 4 * Baochip1xSiliconWrapIn.size
  let stEndOff := stByteOff + 4 * Baochip1xState.size
  let poByteOff := mwwPoIdxOff nFns nFr nSl nSL nAux
  let rmByteOff := mwwRmapOff nFns nFr nSl nSL nAux 2319
  let sliceSb (ba : ByteArray) (lo hi : Nat) : Lean.Expr := mkSbLit (ba.extract lo hi)
  let wHdr40Sb := sliceSb b.mwwBA 0 40
  let wRest0Sb := sliceSb b.mwwBA 40 b.mwwBA.size
  let hWHdrSp := mkSbConcatEq wHdr40Sb wRest0Sb wordWitSb
  let mkHdrRd (off : Nat) : Lean.Expr := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) wHdr40Sb) (mkNatLit off))
  let hWordHdr := mkAppN (mkConst ``mwwHdr_of_split)
    #[ wHdr40Sb, wRest0Sb, wordWitSb, mkSbValidProof wHdr40Sb, mkSbValidProof wRest0Sb, hWHdrSp
     , ← mkDecideProof (← mkLe (mkNatLit 40) (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))
     , mkDefEqRefl natTy (mkHdrRd 24) (mkNatLit 2319)
     , mkDefEqRefl natTy (mkHdrRd 28) stateSzE
     , mkDefEqRefl natTy (mkHdrRd 32) stateSzE
     , mkDefEqRefl natTy (mkHdrRd 36) outSzE ]
  let wPrePiSb := sliceSb b.mwwBA 0 piByteOff
  let wPiSb := sliceSb b.mwwBA piByteOff stByteOff
  let wPostPiSb := sliceSb b.mwwBA stByteOff b.mwwBA.size
  let wPreStSb := sliceSb b.mwwBA 0 stByteOff
  let wStSb := sliceSb b.mwwBA stByteOff stEndOff
  let wPostStSb := sliceSb b.mwwBA stEndOff b.mwwBA.size
  let wPrePoSb := sliceSb b.mwwBA 0 poByteOff
  let wPoSb := sliceSb b.mwwBA poByteOff rmByteOff
  let wRmSb := sliceSb b.mwwBA rmByteOff b.mwwBA.size
  let wPreRmSb := sliceSb b.mwwBA 0 rmByteOff
  let eNPi := rdU32BAHelper b.emapBA 8
  let eHdr24Sb := sliceSb b.emapBA 0 24
  let eRest0Sb := sliceSb b.emapBA 24 b.emapBA.size
  let ePiSb := sliceSb b.emapBA 24 (24 + 4 * eNPi)
  let ePostPiSb := sliceSb b.emapBA (24 + 4 * eNPi) b.emapBA.size
  let ePreFlSb := sliceSb b.emapBA 0 (24 + 4 * eNPi)
  let eFlSb := sliceSb b.emapBA (24 + 4 * eNPi) (24 + 4 * (eNPi + Baochip1xState.size))
  let ePostFlSb := sliceSb b.emapBA (24 + 4 * (eNPi + Baochip1xState.size)) b.emapBA.size
  let hOrigAVal ← do
    let rd8 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) sm.origHdr20Sb) (mkNatLit 8))
    let hGe ← mkDecideProof (← mkLe (← mkAdd inSzE stateSzE) rd8)
    let hEq8 := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[sm.origHdr20Sb, sm.origBodySb, origSb, mkNatLit 8, sm.hOrigHdrV, sm.hOrigBodyV,
        sm.hOrigSplit,
        ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) sm.origHdr20Sb))]
    let hEq8N ← mkCongrArg (mkConst ``UInt32.toNat) hEq8
    let leLam ← withLocalDeclD `x natTy fun xF => do
      mkLambdaFVars #[xF] (← mkLe (← mkAdd inSzE stateSzE) xF)
    mkEqMPR (← mkCongrArg leLam hEq8N) hGe
  let hEmapSp0 := mkSbConcatEq eHdr24Sb eRest0Sb emapSb
  let mkEmapRdWordEq (idx want : Nat) : MetaM Lean.Expr := do
    let hRdU := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[eHdr24Sb, eRest0Sb, emapSb, mkNatLit (4 * idx), mkSbValidProof eHdr24Sb,
        mkSbValidProof eRest0Sb, hEmapSp0,
        ← mkDecideProof (← mkLe (mkNatLit (4 * idx + 4))
          (mkApp (mkConst ``SizedBytes.len) eHdr24Sb))]
    let hLenE ← mkDecideProof (← mkLe (mkNatLit (4 * idx + 4))
      (mkApp (mkConst ``SizedBytes.len) emapSb))
    let leLam ← withLocalDeclD `l natTy fun lF => do
      mkLambdaFVars #[lF] (← mkLe (mkNatLit (4 * idx + 4)) lF)
    let hLenList ← mkEqMPR
      (← mkCongrArg leLam (mkApp (mkConst ``SizedBytes.toList_length) emapSb)) hLenE
    let h32 := mkAppN (mkConst ``rd32At_eq_rdU32At)
      #[mkApp (mkConst ``SizedBytes.toList) emapSb, mkNatLit (4 * idx), hLenList]
    let hComb ← mkEqTrans h32 hRdU
    mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hComb)
      (mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
        (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) eHdr24Sb)
          (mkNatLit (4 * idx)))) (mkNatLit want))
  let hEmapNPi ← mkEmapRdWordEq 2 eNPi
  let hEmapNFlop ← mkEmapRdWordEq 3 Baochip1xState.size
  let hEmapNPo ← mkEmapRdWordEq 4 2319
  let hEmapDims ← mkAppM ``And.intro #[hEmapNFlop, hEmapNPo]
  let mkMwwWordEq (off val : Nat) : MetaM Lean.Expr := do
    if off + 4 ≤ 40 then
      let hRd := mkAppN (mkConst ``rdU32At_sbConcat_left)
        #[wHdr40Sb, wRest0Sb, wordWitSb, mkNatLit off, mkSbValidProof wHdr40Sb,
          mkSbValidProof wRest0Sb, hWHdrSp,
          ← mkDecideProof (← mkLe (mkNatLit (off + 4))
            (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))]
      mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hRd)
        (mkDefEqRefl natTy (mkHdrRd off) (mkNatLit val))
    else
      let preS := sliceSb b.mwwBA 0 off
      let midS := sliceSb b.mwwBA off (off + 4)
      let postS := sliceSb b.mwwBA (off + 4) b.mwwBA.size
      let hSp := mkSbConcat3Eq preS midS postS wordWitSb
      let hOff := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) preS) (mkNatLit off)
      let hMid := mkAppN (mkConst ``rdU32At_sbMiddle0)
        #[preS, midS, postS, wordWitSb, mkNatLit off, mkSbValidProof preS, mkSbValidProof midS,
          mkSbValidProof postS, hSp, hOff,
          ← mkDecideProof (← mkLe (mkNatLit 4) (mkApp (mkConst ``SizedBytes.len) midS))]
      mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hMid)
        (mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
          (mkApp2 (mkConst ``sbWord32) midS (mkNatLit 0))) (mkNatLit val))
  let hW4 ← mkMwwWordEq 4 nFns
  let hW8 ← mkMwwWordEq 8 nFr
  let hW12 ← mkMwwWordEq 12 nSl
  let hW16 ← mkMwwWordEq 16 nSL
  let hW20 ← mkMwwWordEq 20 nAux
  let hW24 ← mkMwwWordEq 24 2319
  let hRootBase ← mkMwwWordEq (rootFrOff + 4) rootBase
  let hRootInOff ← mkMwwWordEq rootSlOff rootInLitOff
  let hFrOff := mkDefEqRefl natTy
    (← mkAdd (← mkAdd (mkApp (mkConst ``mwwFrameMetaOff) (mkNatLit nFns))
      (← mkMul (mkNatLit 8) (← mkSub (mkNatLit nFr) (mkNatLit 1)))) (mkNatLit 4))
    (mkNatLit (rootFrOff + 4))
  let hSlOff := mkDefEqRefl natTy
    (← mkAdd (mkApp2 (mkConst ``mwwSlotMetaOff) (mkNatLit nFns) (mkNatLit nFr))
      (← mkMul (mkNatLit 12) (mkNatLit rootBase)))
    (mkNatLit rootSlOff)
  let hPiOffConst := mkDefEqRefl natTy
    (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
      (← mkMul (mkNatLit 4) (mkNatLit rootInLitOff)))
    (mkApp (mkConst ``SizedBytes.len) wPrePiSb)
  let hStOffConst := mkDefEqRefl natTy
    (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
      (← mkMul (mkNatLit 4) (← mkAdd (mkNatLit rootInLitOff) inSzE)))
    (mkApp (mkConst ``SizedBytes.len) wPreStSb)
  let hPoOffConst := mkDefEqRefl natTy
    (mkAppN (mkConst ``mwwPoIdxOff)
      #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux])
    (mkApp (mkConst ``SizedBytes.len) wPrePoSb)
  let hRmOffConst := mkDefEqRefl natTy
    (mkAppN (mkConst ``mwwRmapOff)
      #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux, mkNatLit 2319])
    (mkApp (mkConst ``SizedBytes.len) wPreRmSb)
  let hPiOffEq := mkAppN (mkConst ``mwwPiOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
      mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
      mkApp (mkConst ``SizedBytes.len) wPrePiSb,
      hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hPiOffConst]
  let hStOffEq := mkAppN (mkConst ``mwwStOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
      mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
      mkApp (mkConst ``SizedBytes.len) wPreStSb,
      hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hStOffConst]
  let hPoOffEq := mkAppN (mkConst ``mwwPoOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
      mkApp (mkConst ``SizedBytes.len) wPrePoSb,
      hW4, hW8, hW12, hW16, hW20, hPoOffConst]
  let hRmOffEq := mkAppN (mkConst ``mwwRmOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
      mkNatLit 2319, mkApp (mkConst ``SizedBytes.len) wPreRmSb,
      hW4, hW8, hW12, hW16, hW20, hW24, hRmOffConst]
  let mkMidSp (pre mid post full : Lean.Expr) : Lean.Expr :=
    mkSbConcat3Eq pre mid post full
  let hMwwInPi ← do
    let pred ← withLocalDeclD `k natTy fun kF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      mkLambdaFVars #[kF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``canonicalBaochipPiLit) kF])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wPiSb, pred, mkNatLit 0, inSzE]
    pure <| mkAppN (mkConst ``mwwRootInPi_of_slice)
      #[ wordWitSb, wPrePiSb, wPiSb, wPostPiSb
       , mkSbValidProof wPrePiSb, mkSbValidProof wPiSb, mkSbValidProof wPostPiSb
       , mkMidSp wPrePiSb wPiSb wPostPiSb wordWitSb, hPiOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) inSzE) (mkApp (mkConst ``SizedBytes.len) wPiSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hMwwInSt ← do
    let pred ← withLocalDeclD `g natTy fun gF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let idx ← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) gF)
      mkLambdaFVars #[gF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) idx])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wStSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``mwwRootInSt_of_slice)
      #[ wordWitSb, wPreStSb, wStSb, wPostStSb
       , mkSbValidProof wPreStSb, mkSbValidProof wStSb, mkSbValidProof wPostStSb
       , mkMidSp wPreStSb wStSb wPostStSb wordWitSb, hStOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) wStSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hPoIdxEq ← do
    let pred ← withLocalDeclD `j natTy fun jF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      mkLambdaFVars #[jF, wF] (← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) wF,
        mkApp (mkConst ``siliconOutSrcBit) jF])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wPoSb, pred, mkNatLit 0, mkNatLit 2319]
    pure <| mkAppN (mkConst ``mwwPoIdx_of_slice)
      #[ wordWitSb, wPrePoSb, wPoSb, wRmSb
       , mkSbValidProof wPrePoSb, mkSbValidProof wPoSb, mkSbValidProof wRmSb
       , mkMidSp wPrePoSb wPoSb wRmSb wordWitSb, hPoOffEq
       , ← mkDecideProof (← mkLe (mkNatLit (4 * 2319)) (mkApp (mkConst ``SizedBytes.len) wPoSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hRmapAgree ← do
    let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c1 ← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) sh,
        mkApp2 (mkConst ``PackedPerm16k.get) b.rmapFwdExpr uF]
      let lo ← mkAppM ``HAnd.hAnd #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c2 ← mkAppM ``BEq.beq #[← mkAppM ``bne #[lo, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)],
        mkApp2 (mkConst ``Nat.testBit) invMaskC uF]
      mkLambdaFVars #[uF, wF] (mkApp2 (mkConst ``and) c1 c2)
    let chkE := mkAppN (mkConst ``checkSbWords) #[wRmSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``mwwRmap_of_slice)
      #[ wordWitSb, wPreRmSb, wRmSb, b.rmapFwdExpr, b.rmapInvExpr, b.rmapChkExpr, invMaskC
       , mkSbValidProof wPreRmSb, mkSbValidProof wRmSb
       , mkSbConcatEq wPreRmSb wRmSb wordWitSb, hRmOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) wRmSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hEmapPiBnd ← do
    let pred ← withLocalDeclD `i natTy fun iF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let c1 ← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0xFFFFFFFF)]
      let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c2 ← mkDecide (← mkLe (mkApp (mkConst ``UInt32.toNat) sh) inSzE)
      mkLambdaFVars #[iF, wF] (mkApp2 (mkConst ``or) c1 c2)
    let chkE := mkAppN (mkConst ``checkSbWords) #[ePiSb, pred, mkNatLit 0, mkNatLit eNPi]
    pure <| mkAppN (mkConst ``emapPiBnd_of_slice)
      #[ emapSb, eHdr24Sb, ePiSb, ePostPiSb, mkNatLit eNPi
       , mkSbValidProof eHdr24Sb, mkSbValidProof ePiSb, mkSbValidProof ePostPiSb
       , mkMidSp eHdr24Sb ePiSb ePostPiSb emapSb
       , mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) eHdr24Sb) (mkNatLit 24), hEmapNPi
       , ← mkDecideProof (← mkLe (mkNatLit (4 * eNPi)) (mkApp (mkConst ``SizedBytes.len) ePiSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hEmapFlop ← do
    let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let base := mkApp (mkConst ``UInt32.ofNat) (← mkMul (mkNatLit 2)
        (← mkAdd (← mkAdd inSzE (mkNatLit 1))
          (mkApp2 (mkConst ``PackedPerm16k.get) b.rmapFwdExpr uF)))
      let invU ← mkAppM ``ite #[← mkEq (mkApp2 (mkConst ``Nat.testBit) invMaskC uF)
        (mkConst ``Bool.true),
        mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1), mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)]
      let rhs ← mkAppM ``HXor.hXor #[base, invU]
      mkLambdaFVars #[uF, wF] (← mkAppM ``BEq.beq #[wF, rhs])
    let chkE := mkAppN (mkConst ``checkSbWords) #[eFlSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``emapFlop_of_slice)
      #[ emapSb, ePreFlSb, eFlSb, ePostFlSb, mkNatLit eNPi
       , b.rmapFwdExpr, b.rmapInvExpr, b.rmapChkExpr, invMaskC
       , mkSbValidProof ePreFlSb, mkSbValidProof eFlSb, mkSbValidProof ePostFlSb
       , mkMidSp ePreFlSb eFlSb ePostFlSb emapSb, hEmapNPi
       , mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) ePreFlSb)
           (← mkMul (mkNatLit 4) (mkApp (mkConst ``offEmapFlop) (mkNatLit eNPi)))
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) eFlSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hWordHdr ← addCheckedThm ns "wordHdr" hWordHdr
  let hEmapDims ← addCheckedThm ns "emapDims" hEmapDims
  let hOrigAVal ← addCheckedThm ns "origAVal" hOrigAVal
  let hMwwInPi ← addCheckedThm ns "mwwInPi" hMwwInPi
  let hMwwInSt ← addCheckedThm ns "mwwInSt" hMwwInSt
  let hPoIdxEq ← addCheckedThm ns "poIdxEq" hPoIdxEq
  let hRmapAgree ← addCheckedThm ns "rmapAgree" hRmapAgree
  let hEmapPiBnd ← addCheckedThm ns "emapPiBnd" hEmapPiBnd
  let hEmapFlop ← addCheckedThm ns "emapFlop" hEmapFlop
  return { hWordHdr, hEmapDims, hOrigAVal, hMwwInPi, hMwwInSt, hEmapPiBnd, hEmapFlop
         , hRmapAgree, hPoIdxEq }

/-- Declare concrete ground definitions (`Live.invBitMask`, `Live.invBit`, `Live.siliconWire`,
`Live.siliconEmap`, `Live.siliconEncodePhysPi`, `Live.siliconStep`) and the **100% CLOSED,
ZERO-HYPOTHESIS** ground theorems `Live.baochip1x_silicon_verified` + `Live.silicon_correctness`
via `baochip1x_zero_gap_live`, with ZERO `FrontEndLowering` or `NativeLayer4Lowering` parameters! -/
public def declareLiveWholeChipCertZeroGap (ns : Name) (b : LiveZeroGapBundle) : MetaM Unit := do
  let natTy := mkConst ``Nat
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``Baochip1xState)
  let finStTy := mkApp (mkConst ``Fin) stateSzE
  let boolTy := mkConst ``Bool
  let invMaskNm := ns ++ `invBitMask
  addDecl <| .defnDecl
    { name := invMaskNm, levelParams := [], type := natTy, value := mkNatLit b.invBitMask
    , hints := .abbrev, safety := .safe }
  let invMaskC := mkConst invMaskNm
  let invBitNm := ns ++ `invBit
  let invBitVal ← withLocalDeclD `u finStTy fun uF => do
    mkLambdaFVars #[uF] (mkApp2 (mkConst ``Nat.testBit) invMaskC (← mkAppM ``Fin.val #[uF]))
  addDecl <| .defnDecl
    { name := invBitNm, levelParams := [], type := ← mkArrow finStTy boolTy, value := invBitVal
    , hints := .abbrev, safety := .safe }
  let invBitC := mkConst invBitNm
  let (arListE, hArAll) ← buildListForallAttested ``AttestedBvp1PairPack b.ariscaSbs b.ariscaPrfs
  let (covSbs, oCov) ← destructNativePost b.hCoverPost 1
  let (gCutSbs, oG) ← destructNativePost b.hGoldCutPost 1
  let (iCutSbs, oI) ← destructNativePost b.hImplCutPost 1
  let (linkSbs, oL) ← destructNativePost b.hMulLinkPost 3
  let (shCecSbs, oShell) ← destructNativePost b.hMul1ShellCecPost 2
  let (mwSbs, oW) ← destructNativePost b.hModWordPost 3
  let (elabSbs, oE) ← destructNativePost b.hElabPost 1
  let (emapSbs, oM) ← destructNativePost b.hEmapPost 3
  let (vspSbs, oV) ← destructNativePost b.hVspPost 3
  let coverSb := covSbs[0]!; let goldCutSb := gCutSbs[0]!; let implCutSb := iCutSbs[0]!
  let cutsAndSubSb := linkSbs[0]!; let bvpLanesSb := linkSbs[1]!; let linkWitSb := linkSbs[2]!
  let mul1ShellSb := shCecSbs[0]!; let mul1ShellHintsSb := shCecSbs[1]!
  let pkgC := mwSbs[0]!
  let origC := mwSbs[1]!
  let wordWitC := mwSbs[2]!
  let elabC := elabSbs[0]!
  let emapC := emapSbs[2]!
  let nlC := vspSbs[0]!
  let vspC := vspSbs[2]!
  let hPkgEq ← do
    let sbTy := mkConst ``SizedBytes
    let pkgVal := (← getConstInfo ``QuartzWordCerts.baochip1xModWordPkg).value!
    -- `ModWordPkg.mk (List.toArray [fn0, ..., fn61])`
    let mut cur := (pkgVal.getArg! 0).getArg! 1
    let mut fnExprs : Array Lean.Expr := #[]
    while true do
      match cur with
      | .letE _ _ v b _ => cur := b.instantiate1 v
      | _ =>
        if cur.isAppOfArity ``List.cons 3 then
          fnExprs := fnExprs.push (cur.getArg! 1)
          cur := cur.getArg! 2
        else break
    let fns := QuartzWordCerts.baochip1xModWordPkg.fns
    if fnExprs.size != fns.size then
      throwError "ZeroGapBridge: expected {fns.size} fn exprs in baochip1xModWordPkg, got {fnExprs.size}"
    let mut litExprs : Array Lean.Expr := Array.mkEmpty fns.size
    let mut eqPrfs : Array Lean.Expr := Array.mkEmpty fns.size
    let encFnC := mkConst ``encodeModWordFnSizedFast
    for i in [0:fns.size] do
      let litE := mkSbLit (encodeModWordFnBA fns[i]!)
      litExprs := litExprs.push litE
      let lhs := mkApp encFnC fnExprs[i]!
      let ty ← mkEq lhs litE
      let nm := ns ++ Name.mkSimple s!"_chk_pkgFn_{i}"
      addDecl <| .thmDecl { name := nm, levelParams := [], type := ty, value := mkDefEqRefl sbTy lhs litE }
      eqPrfs := eqPrfs.push (mkConst nm)
    let nilSb := mkApp (mkConst ``List.nil [.zero]) sbTy
    let mut hMap := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``List [.zero]) sbTy) nilSb
    let mut lhsAcc := nilSb
    let mut rhsAcc := nilSb
    for revI in [0:fns.size] do
      let i := fns.size - 1 - revI
      let lhsI := mkApp encFnC fnExprs[i]!
      let rhsI := litExprs[i]!
      hMap := mkAppN (mkConst ``list_cons_eq) #[sbTy, lhsI, rhsI, lhsAcc, rhsAcc, eqPrfs[i]!, hMap]
      lhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy lhsI lhsAcc
      rhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy rhsI rhsAcc
    let hConcat := mkDefEqRefl sbTy
      (mkApp2 (mkConst ``sbConcatFast)
        (mkApp (mkConst ``QuartzWordCerts.encodeModWordPkgHdrSized) (mkNatLit fns.size))
        (mkApp (mkConst ``sbConcatListFast) rhsAcc))
      pkgC
    pure <| mkAppN (mkConst ``baochip1xQuartzPkgSb_eq_of_fnLits)
      #[pkgC, rhsAcc, mkBltLen pkgC, hMap, hConcat]
  let hNlEq := mkDefEqRefl (mkConst ``SizedBytes) b.nlSbExpr nlC
  let hShaTy ← inferType b.hVexShaExpr
  let shaFn := (hShaTy.getArg! 1).appFn!
  let shaRhs := hShaTy.getArg! 2
  let shaLam := mkLambda `s .default (mkConst ``SizedBytes)
    (mkApp3 (mkConst ``Eq [.succ .zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      (mkApp shaFn (mkApp (mkConst ``SizedBytes.toList) (mkBVar 0)))
      shaRhs)
  let hVexShaC ← mkEqMP (← mkCongrArg shaLam hNlEq) b.hVexShaExpr
  let hPkgEq ← addCheckedThm ns "pkgEq" hPkgEq
  let hVexShaC ← addCheckedThm ns "vexShaC" hVexShaC
  let hArAll ← addCheckedThm ns "arAll" hArAll
  let sm ← buildZeroGapShardAndMulProofs ns b origC coverSb goldCutSb implCutSb mul1ShellSb
    cutsAndSubSb bvpLanesSb arListE
  let bp ← buildZeroGapBoundaryProofs ns b invMaskC origC wordWitC emapC sm
  let hExPrf := mkAppN (mkConst ``ZeroGapCore.baochip1x_zero_gap_live)
    #[ mkConst ``Baochip1xTcbRoot, mkNatLit b.covCap, mkNatLit b.cecWorkCap
     , b.hArtifactsExpr, b.rmapExpr, invBitC, b.bijPrfExpr
     , nlC, elabC, pkgC, origC, emapC, vspC, wordWitC, coverSb
     , hPkgEq
     , sm.origHdr20Sb, sm.origBodySb, mkNatLit b.origOutCount, mkNatLit b.totalEnt
     , sm.nonMul1ListE, sm.mul1Triple
     , goldCutSb, implCutSb, mul1ShellSb, mul1ShellHintsSb
     , cutsAndSubSb, bvpLanesSb, linkWitSb, arListE
     , oW, oE, oM, oV, oCov, oG, oI, oL, oShell
     , sm.hOrigHdrV, sm.hOrigBodyV, sm.hOrigSplit, sm.hOrigHdrLen, sm.hOrigOutEq
     , sm.hOutValid, sm.hAlign, sm.hOrigIdxLen, sm.hTrimAll, sm.hEntEq, sm.hCovSplit
     , b.hCoverPost, sm.hNonMul1All, sm.hMulBufLens, sm.hCutsValid, sm.hCutsFrame, sm.hLanesFrame
     , b.hGoldCutPost, b.hImplCutPost, b.hMulLinkPost, b.hMul1ShellCecPost, hArAll
     , b.hModWordPost, bp.hWordHdr, b.hElabPost, b.hEmapPost, b.hVspPost, hVexShaC
     , bp.hEmapDims, bp.hOrigAVal, bp.hMwwInPi, bp.hMwwInSt, bp.hEmapPiBnd, bp.hEmapFlop
     , bp.hRmapAgree, bp.hPoIdxEq ]
  let exNm := ns ++ `zeroGap_exists
  addDecl <| .thmDecl
    { name := exNm, levelParams := [], type := ← inferType hExPrf, value := hExPrf }
  let exC := mkConst exNm
  let wNm := ns ++ `siliconWire
  let wVal ← mkAppM ``Classical.choose #[exC]
  addDecl <| .defnDecl
    { name := wNm, levelParams := [], type := mkConst ``ElabAigWire, value := wVal
    , hints := .opaque, safety := .safe }
  let exSpec1 ← mkAppM ``Classical.choose_spec #[exC]
  let emapNm := ns ++ `siliconEmap
  let emapVal ← mkAppM ``Classical.choose #[exSpec1]
  addDecl <| .defnDecl
    { name := emapNm, levelParams := [], type := mkConst ``ElabToMiterMap, value := emapVal
    , hints := .opaque, safety := .safe }
  let exSpec2 ← mkAppM ``Classical.choose_spec #[exSpec1]
  let hFlopNm := ns ++ `siliconWire_nFlop
  let hFlopVal ← mkAppM ``Classical.choose #[exSpec2]
  addDecl <| .thmDecl
    { name := hFlopNm, levelParams := [], type := ← inferType hFlopVal, value := hFlopVal }
  let exSpec3 ← mkAppM ``Classical.choose_spec #[exSpec2]
  let encNm := ns ++ `siliconEncodePhysPi
  let encVal := mkApp3 (mkConst ``encodePhysPiOfEmap)
    (mkConst ``Baochip1xSiliconWrapIn)
    (mkApp (mkConst ``ElabToMiterMap.piMap) (mkConst emapNm))
    (mkApp (mkConst ``ElabAigWire.nPi) (mkConst wNm))
  addDecl <| .defnDecl
    { name := encNm, levelParams := [], type := ← inferType encVal, value := encVal
    , hints := .abbrev, safety := .safe }
  let stepNm := ns ++ `siliconStep
  let stepVal := mkAppN (mkConst ``siliconStepOfElabWire)
    #[ mkConst ``Baochip1xSiliconWrapIn, mkConst ``Baochip1xState, mkNatLit 2319
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm ]
  addDecl <| .defnDecl
    { name := stepNm, levelParams := [], type := ← inferType stepVal, value := stepVal
    , hints := .abbrev, safety := .safe }
  let certPrf ← mkAppM ``And.right #[← mkAppM ``And.right #[exSpec3]]
  let certTy ← inferType certPrf
  let mainNm := ns ++ `baochip1x_silicon_verified
  addDecl <| .thmDecl { name := mainNm, levelParams := [], type := certTy, value := certPrf }
  addDecl <| .thmDecl
    { name := ns ++ `silicon_correctness, levelParams := [], type := certTy
    , value := mkConst mainNm }

end

end ZeroGapBridge
