/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.ZeroGapCore
public import Bao1xNetlist.WholeAttest
public import Bao1xNetlist.AriscaMulBridge
public import Bao1xNetlist.ZeroGapMeta
public import Tier1.PostKit
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import Bao1xNetlist.ZeroGapMeta
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.ZeroGapCore
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts
meta import Bao1xNetlist.WholeAttest
meta import Bao1xNetlist.AriscaMulBridge
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound

/-!
# Baochip-1x Tier-1 `MetaM` Zero-Gap Ground Certificate Builder (`ZeroGapBridge`)

Thin Tier-1 `MetaM` declaration builder (`LiveZeroGapBundle`, `declareLiveWholeChipCertZeroGap`)
wiring the pure `<= std3` Tier-0 core `ZeroGapCore`
([`ZeroGapCore.lean`](../../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/ZeroGapCore.lean)),
shared [`ZeroGapMeta.lean`](ZeroGapMeta.lean), and `WholeAttest.Baochip1xTcbRoot` into the 100%
closed zero-hypothesis ground theorems `Live.baochip1x_silicon_verified` and
`Live.silicon_correctness`.
-/

set_option autoImplicit false

namespace ZeroGapBridge

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open Bao1xNetlist.ZeroGapMeta
open AriscaBridge
open WholeAttest
open Layer4Core
open ZeroGapCore

meta section

public abbrev mkSbLit : ByteArray → Lean.Expr := Tier1.PostKit.mkSbLit

public abbrev buildListForallAttested := Bao1xNetlist.ZeroGapMeta.buildListForallAttested

public abbrev destructNativePost := Bao1xNetlist.ZeroGapMeta.destructNativePost

/-- Per-shard runtime inputs needed by `declareLiveWholeChipCertZeroGap` to discharge
`hAlign`, `hOrigIdxLen`, `hTrimPosts`, and `hCoverPost` symbolically in `O(1)` per shard. -/
public abbrev LiveShardSplitData := Bao1xNetlist.ZeroGapMeta.LiveShardSplitData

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

/-- Declare concrete ground definitions (`Live.invBitMask`, `Live.invBit`, `Live.siliconWire`,
`Live.siliconEmap`, `Live.siliconEncodePhysPi`, `Live.siliconStep`) and the **100% CLOSED,
ZERO-HYPOTHESIS** ground theorems `Live.baochip1x_silicon_verified` + `Live.silicon_correctness`
via `baochip1x_zero_gap_live`, with ZERO `FrontEndLowering` or `NativeLayer4Lowering` parameters! -/
public def declareLiveWholeChipCertZeroGap (ns : Name) (b : LiveZeroGapBundle) : MetaM Unit := do
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``Baochip1xState)
  let inSzE := mkApp (mkConst ``QType.size) (mkConst ``Baochip1xSiliconWrapIn)
  let outSzE := mkApp (mkConst ``QType.size) (mkConst ``Baochip1xOut)
  let (invMaskC, invBitC) ← declareInvBitDefs ns stateSzE b.invBitMask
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
  let pkgC := mwSbs[0]!; let origC := mwSbs[1]!; let wordWitC := mwSbs[2]!
  let elabC := elabSbs[0]!; let emapC := emapSbs[2]!
  let nlC := vspSbs[0]!; let vspC := vspSbs[2]!
  let hPkgEq ← buildModWordPkgEqProof "ZeroGapBridge" ns ``QuartzWordCerts.baochip1xModWordPkg
    QuartzWordCerts.baochip1xModWordPkg.fns ``QuartzWordCerts.encodeModWordPkgHdrSized
    ``baochip1xQuartzPkgSb_eq_of_fnLits pkgC
  let hVexShaC ← transportSha256Eq ns "vexShaC" b.nlSbExpr nlC b.hVexShaExpr
  let hArAll ← addCheckedThm ns "arAll" hArAll
  let sp ← buildZeroGapShardProofs ns b.cecWorkCap
    { sbMod4Lemma := ``sb_toList_len_mod4_eq_zero
    , origIdxLenLemma := ``origIdx_len_eq_of_cecHdr20
    , trimSplitLemma := ``trimWitnessPost_of_sbSplit
    , miterEquivLemma := ``miterEquiv_of_cecRunExecPost }
    b.origCec2BA b.origOutCount b.totalEnt b.nonMul1Shards b.mul1Shard b.nonMul1CecPrfs
    origC coverSb
  let mf ← buildMulCutFramingProofs ns "" sp.mulSubSb mul1ShellSb goldCutSb implCutSb
    cutsAndSubSb bvpLanesSb arListE b.ariscaSbs
  let bp ← buildZeroGapBoundaryProofs ns
    { inSz := Baochip1xSiliconWrapIn.size, stateSz := Baochip1xState.size, nPo := 2319
    , inSzE, stateSzE, outSzE
    , piLitFnName := ``canonicalBaochipPiLit, poSrcFnName := ``siliconOutSrcBit
    , mwwHdrLemma := ``mwwHdr_of_split, mwwStOffLemma := ``mwwStOff_of_words
    , mwwRootInPiLemma := ``mwwRootInPi_of_slice, mwwRootInStLemma := ``mwwRootInSt_of_slice
    , mwwPoIdxLemma := ``mwwPoIdx_of_slice, mwwRmapLemma := ``mwwRmap_of_slice
    , emapPiBndLemma := ``emapPiBnd_of_slice, emapFlopLemma := ``emapFlop_of_slice
    , rmapFwdE := b.rmapFwdExpr, rmapInvE := b.rmapInvExpr, rmapChkE := b.rmapChkExpr
    , mwwBA := b.mwwBA, emapBA := b.emapBA }
    invMaskC origC wordWitC emapC sp
  let hExPrf := mkAppN (mkConst ``ZeroGapCore.baochip1x_zero_gap_live)
    #[ mkConst ``Baochip1xTcbRoot, mkNatLit b.covCap, mkNatLit b.cecWorkCap
     , b.hArtifactsExpr, b.rmapExpr, invBitC, b.bijPrfExpr
     , nlC, elabC, pkgC, origC, emapC, vspC, wordWitC, coverSb
     , hPkgEq
     , sp.origHdr20Sb, sp.origBodySb, mkNatLit b.origOutCount, mkNatLit b.totalEnt
     , sp.nonMulListE, sp.mulTriple
     , goldCutSb, implCutSb, mul1ShellSb, mul1ShellHintsSb
     , cutsAndSubSb, bvpLanesSb, linkWitSb, arListE
     , oW, oE, oM, oV, oCov, oG, oI, oL, oShell
     , sp.hOrigHdrV, sp.hOrigBodyV, sp.hOrigSplit, sp.hOrigHdrLen, sp.hOrigOutEq
     , sp.hOutValid, sp.hAlign, sp.hOrigIdxLen, sp.hTrimAll, sp.hEntEq, sp.hCovSplit
     , b.hCoverPost, sp.hNonMulAll, mf.hBufLens, mf.hCutsValid, mf.hCutsFrame, mf.hLanesFrame
     , b.hGoldCutPost, b.hImplCutPost, b.hMulLinkPost, b.hMul1ShellCecPost, hArAll
     , b.hModWordPost, bp.hWordHdr, b.hElabPost, b.hEmapPost, b.hVspPost, hVexShaC
     , bp.hEmapDims, bp.hOrigAVal, bp.hMwwInPi, bp.hMwwInSt, bp.hEmapPiBnd, bp.hEmapFlop
     , bp.hRmapAgree, bp.hPoIdxEq ]
  let exNm := ns ++ `zeroGap_exists
  addDeclHB <| .thmDecl
    { name := exNm, levelParams := [], type := ← inferType hExPrf, value := hExPrf }
  let exC := mkConst exNm
  let wNm := ns ++ `siliconWire
  let wVal ← mkAppM ``Classical.choose #[exC]
  addDeclHB <| .defnDecl
    { name := wNm, levelParams := [], type := mkConst ``ElabAigWire, value := wVal
    , hints := .opaque, safety := .safe }
  let exSpec1 ← mkAppM ``Classical.choose_spec #[exC]
  let emapNm := ns ++ `siliconEmap
  let emapVal ← mkAppM ``Classical.choose #[exSpec1]
  addDeclHB <| .defnDecl
    { name := emapNm, levelParams := [], type := mkConst ``ElabToMiterMap, value := emapVal
    , hints := .opaque, safety := .safe }
  let exSpec2 ← mkAppM ``Classical.choose_spec #[exSpec1]
  let hFlopNm := ns ++ `siliconWire_nFlop
  let hFlopVal ← mkAppM ``Classical.choose #[exSpec2]
  addDeclHB <| .thmDecl
    { name := hFlopNm, levelParams := [], type := ← inferType hFlopVal, value := hFlopVal }
  let exSpec3 ← mkAppM ``Classical.choose_spec #[exSpec2]
  let encNm := ns ++ `siliconEncodePhysPi
  let encVal := mkApp3 (mkConst ``encodePhysPiOfEmap)
    (mkConst ``Baochip1xSiliconWrapIn)
    (mkApp (mkConst ``ElabToMiterMap.piMap) (mkConst emapNm))
    (mkApp (mkConst ``ElabAigWire.nPi) (mkConst wNm))
  addDeclHB <| .defnDecl
    { name := encNm, levelParams := [], type := ← inferType encVal, value := encVal
    , hints := .abbrev, safety := .safe }
  let stepNm := ns ++ `siliconStep
  let stepVal := mkAppN (mkConst ``siliconStepOfElabWire)
    #[ mkConst ``Baochip1xSiliconWrapIn, mkConst ``Baochip1xState, mkNatLit 2319
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm ]
  addDeclHB <| .defnDecl
    { name := stepNm, levelParams := [], type := ← inferType stepVal, value := stepVal
    , hints := .abbrev, safety := .safe }
  let certPrf ← mkAppM ``And.right #[← mkAppM ``And.right #[exSpec3]]
  let certTy ← inferType certPrf
  let mainNm := ns ++ `baochip1x_silicon_verified
  addDeclHB <| .thmDecl { name := mainNm, levelParams := [], type := certTy, value := certPrf }
  addDeclHB <| .thmDecl
    { name := ns ++ `silicon_correctness, levelParams := [], type := certTy
    , value := mkConst mainNm }

end

end ZeroGapBridge
