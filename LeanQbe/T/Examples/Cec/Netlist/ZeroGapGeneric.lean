/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Chip-Agnostic Tier-0 Silicon Miter Spec & Multi-Cut Live Composition (`ZeroGapGeneric`)

Pure-Lean `<= std3` (`0` Bao1x/ISA/solver/`LeanQbeAttest` imports) chip-parameterized silicon
miter composition core shared across Baochip-1x (`cram_axi`, `1` multiplier cut), BIO (`bio_bdma`,
`0..N` multiplier cuts), and future Quartz-modeled ASIC blocks:

1. **`ChipZeroGapSpec`:** Pure Tier-0 chip-description record packaging a chip's Quartz model
   `mod : QSeqModule In State Out`, its kernel-verified `W2AG` v1 `ModWordPkg` (`pkg`, `callees`,
   `pkgSb`), physical pin precondition `pinPred` together with non-vacuity witness `hPinNonEmpty`,
   connected output projection `projOut`, canonical `MWW1` PI/PO index maps (`piLitFn`, `poSrcBit`)
   with their proofs, and pinned SHA-256 digest `netlistSha256`.
2. **`ChipZeroGapCert` & `chipZeroGapCert_of_posts`:** Conjunction of
   `Nonempty (BijectiveRMap spec.State.size rmap)`, `∃ inp, spec.pinPred inp`,
   `QSeqSiliconStepEquiv` on `siliconStepOfElabWire w`, SHA-256 pinning of `nlBs`, and
   `ByteSpanNetlistSat nlBs w v`.
3. **`LiveMulCutSbBundle` & `chip_zero_gap_live`:** `SizedBytes`-level composition theorem
   combining the verified native checker postconditions with `0`, `1`, or arbitrary `N`
   multiplier-cut shards into `ChipZeroGapCert spec`.

**TCB boundary:** `ByteSpanNetlistSat` (`VSP1`) verifies contiguous byte-span partitioning of
`nlBs` and structural/dead-net self-consistency against `w : ElabAigWire`; it does **not** parse
Verilog syntax or verify cell-type/port bindings against `nlBs`. The Lean netlist elaborator
(`Parser`, `Hier`, `ClockTrace`, `Elab`, composite sequential wrappers such as `D-MB-CDN`,
`tieUndrivenModOutputs`, and `emitElabAigWitness`) remains in the TCB for `nlBs → w`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric

open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative

/-! ## 1. Tier-0 Chip-Description Record (`ChipZeroGapSpec`) & Certificate -/

/-- Pure Tier-0 chip-description record instantiated by both main Baochip-1x (`cram_axi`) and
BIO (`bio_bdma`) to drive the shared silicon miter composition theorem `chip_zero_gap_live`
(`<= std3`). -/
public structure ChipZeroGapSpec where
  In            : QType
  State         : QType
  Out           : QType
  nConnPo       : Nat
  mod           : QSeqModule In State Out
  hModWf        : mod.Wf
  pkg           : ModWordPkg
  callees       : List (Option Nat)
  hPkgRoot      : pkg.fns[pkg.fns.size - 1]? = some (flattenModQSeq callees mod)
  hCallees      : CalleesOk pkg (pkg.fns.size - 1) callees (mod.step QType.interp QType.interpFn)
  pkgSb         : SizedBytes
  hPkgParse     : parseModWordPkg pkgSb.toList = some pkg
  pinPred       : In.interp → Prop
  hPinNonEmpty  : ∃ inp : In.interp, pinPred inp
  projOut       : Out.interp → BitVec nConnPo
  piLitFn       : Nat → UInt32
  hPiLitOk      : ∀ k < In.size,
    (piLitFn k >>> 1).toNat ≤ In.size ∧
    ∀ inp : In.interp, pinPred inp →
      evalPiLit (In.pack inp) (piLitFn k) = (In.pack inp).getLsbD k
  poSrcBit      : Nat → Nat
  hPoSrcOk      : ∀ (out : Out.interp) (j : Fin nConnPo),
    (Out.pack out).getLsbD (poSrcBit j.val) = (projOut out).getLsbD j.val
  h32           : 2 * (In.size + 1 + State.size) < 2 ^ 32
  netlistSha256 : List UInt8

/-- Generic silicon miter certificate for any `spec : ChipZeroGapSpec`:
non-vacuous conjunction of bijective register correspondence `Nonempty (BijectiveRMap ...)`,
pin-precondition satisfiability `∃ inp, spec.pinPred inp`, `QSeqSiliconStepEquiv` on concrete
`siliconStepOfElabWire w`, SHA-256 pinning of `nlBs` to `spec.netlistSha256`, and byte-span /
`ELAG` witness consistency `ByteSpanNetlistSat nlBs w v` (note: `ByteSpanNetlistSat` does not
verify Verilog parsing/elaboration semantics of `nlBs → w`; the Lean netlist elaborator remains
in the TCB for that step). -/
public abbrev ChipZeroGapCert (spec : ChipZeroGapSpec)
    (nlBs vspWitBs : List UInt8)
    (w : ElabAigWire) (poMap : Array Nat) (hFlopSz : w.nFlop = spec.State.size)
    (encodePhysPi : spec.In.interp → Bits w.nPi)
    (rmap : Fin spec.State.size → Fin spec.State.size)
    (invBit : Fin spec.State.size → Bool) : Prop :=
  Nonempty (BijectiveRMap spec.State.size rmap) ∧
  (∃ inp : spec.In.interp, spec.pinPred inp) ∧
  QSeqSiliconStepEquiv spec.mod spec.pinPred spec.projOut
    (siliconStepOfElabWire w poMap hFlopSz encodePhysPi) rmap invBit ∧
  sha256Digest nlBs = spec.netlistSha256 ∧
  (∃ v : VerilogSpanWire,
    parseVerilogSpanWire vspWitBs = some v ∧
    ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
      let ρ := encodeEnvRaw w.nPi w.nFlop inp st
      ByteSpanNetlistSat nlBs w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))

/-! ## 2. `SizedBytes`-Level Multi-Cut Witness Bundle (`LiveMulCutSbBundle`) -/

/-- `SizedBytes`-level runtime witness bundle for ONE multiplier-cut shard (`MulCutNative` v2 +
shell `MiterEquiv` + `arisca` `BVP1` lane UNSAT packs) (`<= std3`, solver-agnostic). -/
public structure LiveMulCutSbBundle where
  shard         : SizedBytes × SizedBytes × SizedBytes
  goldCutSb     : SizedBytes
  implCutSb     : SizedBytes
  shellSb       : SizedBytes
  cutsAndSubSb  : SizedBytes
  bvpLanesSb    : SizedBytes
  linkWitSb     : SizedBytes
  ariscaLaneSbs : List SizedBytes
  oG            : NativeOutputs
  oI            : NativeOutputs
  oL            : NativeOutputs
  hBufLens      : shard.1.len < 2 ^ 32 ∧ shellSb.len < 2 ^ 32 ∧
    goldCutSb.len < 2 ^ 32 ∧ implCutSb.len < 2 ^ 32 ∧
    ∀ b ∈ ariscaLaneSbs, b.Valid ∧ b.len < 2 ^ 32
  hCutsValid    : shard.1.Valid ∧ shellSb.Valid ∧ goldCutSb.Valid ∧ implCutSb.Valid
  hCutsFrame    : sbConcatList (frameSbList [shard.1, shellSb, goldCutSb, implCutSb]) =
    cutsAndSubSb
  hLanesFrame   : sbConcatList (frameSbList ariscaLaneSbs) = bvpLanesSb
  hGoldCutPost  : NativeProc.post aigCutSubstCheckProc (sizedInputs #[goldCutSb])
    (NativeObs.mk 1#64 oG)
  hImplCutPost  : NativeProc.post aigCutSubstCheckProc (sizedInputs #[implCutSb])
    (NativeObs.mk 1#64 oI)
  hMulLinkPost  : NativeProc.post mulCutLinkCheckProc
    (sizedInputs #[cutsAndSubSb, bvpLanesSb, linkWitSb]) (NativeObs.mk 1#64 oL)
  hShellEquiv   : ∀ pShell : CecProb,
    parseCecProb shellSb.toList = some pShell → MiterEquiv pShell.toMiter
  hArisca       : ∀ sb ∈ ariscaLaneSbs,
    ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse sb.toList = some prog → prog.Unsat

public section

/-- Construct `ChipZeroGapCert spec` directly from kernel `BijectiveRMap`, multi-cut
`SiliconMiterBridge` bundles, and the SHA-256 digest proof on `nlBs` (`<= std3`). -/
theorem chipZeroGapCert_of_posts (spec : ChipZeroGapSpec)
    {nlBs elabBs origBs mapBs vspWitBs wordWitBs : List UInt8}
    {origProb : CecProb} {w : ElabAigWire} {emap : ElabToMiterMap}
    (encodePhysPi : spec.In.interp → Bits w.nPi)
    (rmap : Fin spec.State.size → Fin spec.State.size)
    (invBit : Fin spec.State.size → Bool)
    (hBij : BijectiveRMap spec.State.size rmap)
    (hNetSha : sha256Digest nlBs = spec.netlistSha256)
    (hOrigParse : parseCecProb origBs = some origProb)
    (hFlopSz : w.nFlop = spec.State.size)
    (hConnPo : emap.nConnPo = spec.nConnPo)
    (hLeft : ModWordLeftBundle spec.mod origBs origProb spec.nConnPo wordWitBs)
    (hRight : ElabRightBundle nlBs elabBs origBs mapBs vspWitBs w emap)
    (hMiter : MultiCutFullMiterBundle origBs origProb)
    (hBound : BoundaryAlign spec.pinPred spec.projOut origProb wordWitBs w emap
      encodePhysPi rmap invBit) :
    ChipZeroGapCert spec nlBs vspWitBs w emap.poMap hFlopSz encodePhysPi rmap invBit :=
  let ⟨hStep, hVsp⟩ :=
    qSeqSiliconStepEquiv_of_multiCut_posts spec.mod spec.pinPred spec.projOut
      encodePhysPi rmap invBit hOrigParse hFlopSz hConnPo hLeft hRight hMiter hBound
  ⟨⟨hBij⟩, spec.hPinNonEmpty, hStep, hNetSha, hVsp⟩

/-- Convert a `SizedBytes`-level `LiveMulCutSbBundle` into a `MulCutShardBundle` (`<= std3`). -/
def LiveMulCutSbBundle.toMulCutShardBundle (c : LiveMulCutSbBundle) : MulCutShardBundle := by
  have hCutsEq : packFramedBytes
      [(sbTripleToShardEntry c.shard).subBs, c.shellSb.toList, c.goldCutSb.toList,
        c.implCutSb.toList] = c.cutsAndSubSb.toList := by
    have h4 := packFramedBytes_eq_sbConcatList [c.shard.1, c.shellSb, c.goldCutSb, c.implCutSb]
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact ⟨c.hCutsValid.1, c.hBufLens.1⟩
        · exact ⟨c.hCutsValid.2.1, c.hBufLens.2.1⟩
        · exact ⟨c.hCutsValid.2.2.1, c.hBufLens.2.2.1⟩
        · exact ⟨c.hCutsValid.2.2.2, c.hBufLens.2.2.2.1⟩)
    rw [c.hCutsFrame] at h4; exact h4
  have hLanesEq : packFramedBytes (c.ariscaLaneSbs.map SizedBytes.toList) =
      c.bvpLanesSb.toList := by
    have hL := packFramedBytes_eq_sbConcatList c.ariscaLaneSbs c.hBufLens.2.2.2.2
    rw [c.hLanesFrame] at hL; exact hL
  exact
    { shard := sbTripleToShardEntry c.shard
    , shellBs := c.shellSb.toList
    , goldCutBs := c.goldCutSb.toList
    , implCutBs := c.implCutSb.toList
    , linkWitBs := c.linkWitSb.toList
    , bvpLanes := c.ariscaLaneSbs.map SizedBytes.toList
    , hBufLens := ⟨by dsimp only [sbTripleToShardEntry]
                      rw [SizedBytes.toList_length]; exact c.hBufLens.1,
        by rw [SizedBytes.toList_length]; exact c.hBufLens.2.1,
        by rw [SizedBytes.toList_length]; exact c.hBufLens.2.2.1,
        by rw [SizedBytes.toList_length]; exact c.hBufLens.2.2.2.1,
        fun b hb => by
          rcases List.mem_map.mp hb with ⟨sb, hsb, rfl⟩
          rw [SizedBytes.toList_length]; exact (c.hBufLens.2.2.2.2 sb hsb).2⟩
    , hGoldCutPost := ⟨NativeObs.mk 1#64 c.oG, mulCutPost_of_runExecPost rfl c.hGoldCutPost, rfl⟩
    , hImplCutPost := ⟨NativeObs.mk 1#64 c.oI, mulCutPost_of_runExecPost rfl c.hImplCutPost, rfl⟩
    , hMulLinkPost := ⟨NativeObs.mk 1#64 c.oL,
        by rw [hCutsEq, hLanesEq]; exact mulCutLinkPost_of_runExecPost c.hMulLinkPost, rfl⟩
    , hShellEquiv := c.hShellEquiv
    , hBvpUnsat := fun b hb prog hP => by
        rcases List.mem_map.mp hb with ⟨sb, hsb, rfl⟩
        exact c.hArisca sb hsb prog hP }

/-! ## 3. Generic Multi-Cut Live Composition Theorem (`chip_zero_gap_live`, `<= std3`) -/

/-- **Generic Live Composition Theorem (`chip_zero_gap_live`, `<= std3`):**
Composes kernel `BijectiveRMap`, the verified native checker postconditions, shard equivalences,
and `0..N` multiplier-cut shards (`cutBundles`) into `ChipZeroGapCert spec` (`BijectiveRMap` +
non-vacuous `pinPred` + `QSeqSiliconStepEquiv` on `siliconStepOfElabWire w` + SHA-256 pinning +
`ByteSpanNetlistSat nlBs w v`) for any `spec : ChipZeroGapSpec`. Note that `ByteSpanNetlistSat`
checks byte-span/structural witness consistency rather than Verilog syntax/cell semantics, so the
Lean netlist elaborator remains in the TCB for `nlBs → w`. -/
theorem chip_zero_gap_live
    (spec : ChipZeroGapSpec) (covCap : Nat)
    (rmap : Fin spec.State.size → Fin spec.State.size)
    (invBit : Fin spec.State.size → Bool)
    (hBij : BijectiveRMap spec.State.size rmap)
    (nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb : SizedBytes)
    (hPkgEq : pkgSb = spec.pkgSb)
    (origHdr20Sb origBodySb : SizedBytes)
    (origOutCount totalEnt : Nat)
    (plainSbShards : List (SizedBytes × SizedBytes × SizedBytes))
    (cutBundles : List LiveMulCutSbBundle)
    (oW oE oM oV oCov : NativeOutputs)
    (hOrigHdrV : origHdr20Sb.Valid) (hOrigBodyV : origBodySb.Valid)
    (hOrigSplit : sbConcat origHdr20Sb origBodySb = origSb)
    (hOrigHdrLen : 20 ≤ origHdr20Sb.len)
    (hOrigOutEq : (rdU32At origHdr20Sb.toList 16).toNat = origOutCount)
    (hOutValid : ∀ t ∈ (plainSbShards ++ cutBundles.map (·.shard)), t.2.2.Valid)
    (hAlign : ∀ t ∈ (plainSbShards ++ cutBundles.map (·.shard)), t.2.2.toList.length % 4 = 0)
    (hOrigIdxLen : ∀ t ∈ (plainSbShards ++ cutBundles.map (·.shard)), ∀ subProb,
      parseCecProb t.1.toList = some subProb → t.2.1.toList.length = 4 * subProb.orig.nodes.size)
    (hTrimPosts : ∀ t ∈ (plainSbShards ++ cutBundles.map (·.shard)),
      ∃ obs : NativeObs,
        trimWitnessPost #[origSb.toList, t.1.toList, t.2.1.toList ++ t.2.2.toList] obs ∧
        obs.rc = 1#64)
    (hEntEq :
      (sbConcatList ((plainSbShards ++ cutBundles.map (·.shard)).map (·.2.2))).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList ((plainSbShards ++ cutBundles.map (·.shard)).map (·.2.2))) = coverSb)
    (hCoverPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 oCov))
    (hPlainEquiv : ∀ t ∈ plainSbShards, ∀ subProb,
      parseCecProb t.1.toList = some subProb → MiterEquiv subProb.toMiter)
    (hModWordPost : NativeProc.post modWordToMiterCheckProc
      (sizedInputs #[pkgSb, origSb, wordWitSb]) (NativeObs.mk 1#64 oW))
    (hWordHdr : (rdU32At wordWitSb.toList 24).toNat = spec.nConnPo ∧
      (rdU32At wordWitSb.toList 28).toNat = spec.State.size ∧
      (rdU32At wordWitSb.toList 32).toNat = spec.State.size ∧
      (rdU32At wordWitSb.toList 36).toNat = spec.Out.size)
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb]) (NativeObs.mk 1#64 oE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 oM))
    (hVspPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 oV))
    (hNetSha : sha256Digest nlSb.toList = spec.netlistSha256)
    (hEmapDims : rdWord emapSb.toList 3 = spec.State.size ∧ rdWord emapSb.toList 4 = spec.nConnPo)
    (hOrigA : spec.In.size + spec.State.size ≤ (rdU32At origSb.toList 8).toNat)
    (hMwwInPi : ∀ k < spec.In.size, mwwRootInLit wordWitSb.toList k = spec.piLitFn k)
    (hMwwInSt : ∀ g < spec.State.size,
      mwwRootInLit wordWitSb.toList (spec.In.size + g) =
        UInt32.ofNat (2 * (spec.In.size + 1 + g)))
    (hEmapPiBnd : ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ spec.In.size)
    (hEmapFlop : ∀ u : Fin spec.State.size,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (spec.In.size + 1 + (rmap u).val)) ^^^
          (if invBit u then 1 else 0))
    (hRmapAgree : ∀ u : Fin spec.State.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (rmap u).val ∧ ((rw &&& 1) != 0) = invBit u)
    (hPoIdxEq : ∀ j : Fin spec.nConnPo,
      mwwPoIdxAt wordWitSb.toList j.val = spec.poSrcBit j.val) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = spec.State.size),
      parseElabAigWire elabSb.toList = some w ∧
      parseElabToMiterMap emapSb.toList = some emap ∧
      ChipZeroGapCert spec nlSb.toList vspSb.toList w emap.poMap hFlopSz
        (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit := by
  subst hPkgEq
  have hModRaw := modWordRawOk_of_runExecPost hModWordPost
  obtain ⟨origProb, hOrigParse, hOrigLay⟩ := exists_parseCecProb_of_modWordRawOk hModRaw
  have hElabRaw : elabAigPost #[elabSb.toList] (NativeObs.mk 1#64 oE) := by
    simpa [elabAigCheckProc, sizedInputs] using hElabPost
  obtain ⟨_, w, hElabParse, _⟩ := hElabRaw rfl (by simp)
  have hEmapP := elabToMiterPost_of_runExecPost hEmapPost
  have hEmapChk : checkElabToMiterWire elabSb.toList origSb.toList emapSb.toList = true :=
    hEmapP rfl (by simp)
  obtain ⟨emap, hMapParse, hMapPi, hMapFlop, hMapPo, hMapPiGet, hMapFlopGet⟩ :=
    exists_parseElabToMiterMap_of_check hEmapChk
  obtain ⟨hWPiEq, hWFlopEq⟩ := elabToMiter_dims_eq hElabParse hMapParse hEmapChk
  have hFlopSz : w.nFlop = spec.State.size := hWFlopEq.trans (hMapFlop.trans hEmapDims.1)
  have hConnPoEq : emap.nConnPo = spec.nConnPo := hMapPo.trans hEmapDims.2
  have hLeft : ModWordLeftBundle spec.mod origSb.toList origProb spec.nConnPo wordWitSb.toList :=
    { pkgBs := spec.pkgSb.toList
    , pkg := spec.pkg
    , callees := spec.callees
    , hPost := ⟨NativeObs.mk 1#64 oW,
        by simpa [modWordToMiterCheckProc, sizedInputs] using hModWordPost, rfl⟩
    , hPkg := spec.hPkgParse
    , hRoot := spec.hPkgRoot
    , hWf := spec.hModWf
    , hCallees := spec.hCallees
    , hConnPo := hWordHdr.1
    , hFlopW := hWordHdr.2.1
    , hStateW := hWordHdr.2.2.1
    , hOutW := hWordHdr.2.2.2 }
  have hRight : ElabRightBundle nlSb.toList elabSb.toList origSb.toList emapSb.toList vspSb.toList
      w emap :=
    { hElabPost := ⟨NativeObs.mk 1#64 oE, hElabRaw, rfl⟩
    , hElabParse := hElabParse
    , hEmapPost := ⟨NativeObs.mk 1#64 oM, hEmapP, rfl⟩
    , hMapParse := hMapParse
    , hVspPost := ⟨NativeObs.mk 1#64 oV, verilogSpanPost_of_runExecPost hVspPost, rfl⟩ }
  let allSbs := plainSbShards ++ cutBundles.map (·.shard)
  let plainShards := plainSbShards.map sbTripleToShardEntry
  let cutShards := cutBundles.map LiveMulCutSbBundle.toMulCutShardBundle
  have hCutShardMap : cutShards.map (·.shard) =
      (cutBundles.map (·.shard)).map sbTripleToShardEntry := by
    simp only [cutShards, List.map_map]; rfl
  have hMapAll : plainShards ++ cutShards.map (·.shard) = allSbs.map sbTripleToShardEntry := by
    simp only [allSbs, plainShards, hCutShardMap, List.map_append]
  have hMapOuts :
      ((plainShards ++ cutShards.map (·.shard)).map (·.outIdxsBs)) =
        (allSbs.map (·.2.2)).map SizedBytes.toList := by
    rw [hMapAll, List.map_map, List.map_map]; rfl
  have hCovRaw := maskCoverPost_of_sbList origOutCount totalEnt (allSbs.map (·.2.2))
    hOrigHdrV hOrigBodyV hOrigSplit hOrigHdrLen hOrigOutEq hOrigParse
    (fun b hb => by rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩; exact hOutValid t ht)
    hEntEq hCovSplit hCoverPost
  have hCovMatch :
      maskCoverPost
        #[encodeCoverHdr origProb.outs.length
            (((plainShards ++ cutShards.map (·.shard)).map (·.outIdxsBs)).flatten.length / 4) ++
          ((plainShards ++ cutShards.map (·.shard)).map (·.outIdxsBs)).flatten]
        (NativeObs.mk 1#64 oCov) := by
    rwa [hMapOuts]
  have hMiter : MultiCutFullMiterBundle origSb.toList origProb :=
    { plainShards := plainShards
    , cutShards := cutShards
    , hAlign := fun s hs => by
        rw [hMapAll] at hs; rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩; exact hAlign t ht
    , hOrigIdxLen := fun s hs subProb hSub => by
        rw [hMapAll] at hs; rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
        exact hOrigIdxLen t ht subProb hSub
    , hTrimPosts := fun s hs => by
        rw [hMapAll] at hs; rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩; exact hTrimPosts t ht
    , hCoverPost := ⟨NativeObs.mk 1#64 oCov, hCovMatch, rfl⟩
    , hPlainEquiv := fun s hs subProb hSub => by
        rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩; exact hPlainEquiv t ht subProb hSub }
  have hOrigA' : spec.In.size + spec.State.size ≤ origProb.orig.A := by
    rw [← hOrigLay.nPi_eq]; exact hOrigA
  have hBound : BoundaryAlign spec.pinPred spec.projOut origProb wordWitSb.toList
      w emap (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit :=
    boundaryAlign_of_origEnvOfPack hFlopSz hOrigA' spec.h32
      (fun k hk => by rw [hMwwInPi k hk]; exact spec.hPiLitOk k hk)
      hMwwInSt
      (fun i hi => by
        have hiM : i < emap.nPi := hWPiEq ▸ hi
        rw [hMapPiGet i hiM]
        exact hEmapPiBnd i (hMapPi ▸ hiM))
      (fun u => by
        have huM : u.val < emap.nFlop := hMapFlop.symm ▸ hEmapDims.1.symm ▸ u.isLt
        rw [hMapFlopGet u.val huM, hMapPi]
        exact hEmapFlop u)
      hRmapAgree
      (fun out j => by rw [hPoIdxEq j]; exact spec.hPoSrcOk out j)
  exact ⟨w, emap, hFlopSz, hElabParse, hMapParse,
    chipZeroGapCert_of_posts spec (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit hBij
      hNetSha hOrigParse hFlopSz hConnPoEq hLeft hRight hMiter hBound⟩

#assert_std3 chipZeroGapCert_of_posts
#assert_std3 chip_zero_gap_live

end

end LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
