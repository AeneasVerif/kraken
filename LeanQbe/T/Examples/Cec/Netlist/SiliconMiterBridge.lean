/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Tier-0 Silicon Miter Composition Bridge
  (`LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge`)

Strictly Tier-0, ISA-free, solver-free, `<= std3` (`0` `sorry`, `0` warnings, `0` `LeanQbeAttest` /
`Amd64` / `Arm64` / `FastInterp` / `Kissat` imports) composition theorems uniting the verified
native miter checkers for a chip's Quartz model `m : QSeqModule` and elaborated `ElabAigWire` `w`:

1. **Left half (`WordAigNative.modWordToMiterCheckProc`):**
   `QSeqModule.stepFn` → `origProb.outs[*].1` (`modWordPkg_eq_origProb_left_of_post`).
2. **Right half (`ElabAigNative.elabAigCheckProc` + `elabToMiterCheckProc` +
   `VerilogSpanNative.verilogSpanCheckProc`):**
   `w : ElabAigWire` → concrete `siliconStepOfElabWire` → `origProb.outs[*].2`
   (`elabWire_eq_origProb_right`), together with `ByteSpanNetlistSat nlBs w v`
   (`checkVerilogSpanWire_sound`).
3. **Full Miter Equivalence (`ShardCoverNative` + `MulCutNative` v2):**
   - `plainShards` + `0..N` `cutShards`, each linked by `trimWitnessProc` and covered by
     `maskCoverProc` (`miterEquiv_of_native_trim_cover`),
   - each multiplier cut shard discharged by `aigCutSubstCheckProc` × `2` + `mulCutLinkCheckProc` +
     shell `MiterEquiv` + `BVP1` lane UNSAT packs (`miterEquiv_mul1Sub_of_mulCutLinkPosts`).
4. **Master Conclusion & TCB Boundary:**
   - Generic chip-parameterized `QSeqSiliconStepEquiv` & `qSeqSiliconStepEquiv_of_multiCut_posts`
     (chip-specific specializations, such as `baochip1xSiliconCorrectness_of_zero_gap_posts`, live
     under `Quartz/Bao1x/Netlist/SiliconMiterBao1x.lean`).
   - **TCB note:** `VSP1` (`ByteSpanNetlistSat`) checks contiguous byte-span partitioning of `nlBs`
     and `ELAG` structural/dead-net self-consistency; it does **not** parse Verilog syntax or
     verify cell/port semantic binding to `nlBs`. The Lean netlist elaborator (`Parser`, `Hier`,
     `ClockTrace`, `Elab`, composite sequential wrappers such as `D-MB-CDN`,
     `tieUndrivenModOutputs`, and `emitElabAigWitness`) remains in the TCB for `nlBs → w`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative

/-! ## 1. Concrete `ElabAigWire` Silicon Step & Constructive Miter-PI Environment -/

/-- Concrete sequential step function of a verified `ElabAigWire` `w` under connected-PO index map
`poMap` and physical PI encoder `encodePhysPi`, returning `(nextState, connPo)` directly as packed
`BitVec`s matching `SiliconStepEquiv` (`<= std3`). -/
@[expose] public def siliconStepOfElabWire
    {In State : QType} {nConnPo : Nat}
    (w : ElabAigWire) (poMap : Array Nat)
    (hFlopSz : w.nFlop = State.size)
    (encodePhysPi : In.interp → Bits w.nPi)
    (a : BitVec State.size) (inp : In.interp) :
    BitVec State.size × BitVec nConnPo :=
  let stBits : Bits w.nFlop := fun u => a.getLsbD u.val
  let (aSt', aOut') := elabWireSiliconStep w poMap nConnPo (encodePhysPi inp) stBits
  ( bvOfFn fun u => aSt' ⟨u.val, hFlopSz.symm ▸ u.isLt⟩
  , bvOfFn fun j => aOut' j )

/-- Evaluate a constant (`0`/`1`) or primary-input literal (`1 ≤ l / 2 ≤ nIn`) directly on packed
input bits `inBits` with optional inversion bit `(l &&& 1) != 0`. -/
@[expose] public def evalPiLit {nIn : Nat} (inBits : BitVec nIn) (l : UInt32) : Bool :=
  let v := (l >>> 1).toNat
  let base := if v = 0 then false else inBits.getLsbD (v - 1)
  xor base ((l &&& 1) != 0)

/-- Constructive physical PI encoder derived directly from an `EMAP` v1 `piMap` array: maps every
dead/unmapped PI (`0xFFFFFFFF`) to `false` and every active PI literal via `evalPiLit`. -/
@[expose] public def encodePhysPiOfEmap {In : QType}
    (piMap : Array UInt32) (nPi : Nat) (inp : In.interp) : Bits nPi :=
  fun i =>
    let ml := piMap.getD i.val 0xFFFFFFFF
    if ml == 0xFFFFFFFF then false else evalPiLit (In.pack inp) ml

/-- Canonical `origProb.orig` PI valuation induced by `(inp, st)`:
- `1 .. In.size` evaluate to bits `0 .. In.size - 1` of `In.pack inp`,
- `In.size + 1 .. In.size + State.size` evaluate to bits `0 .. State.size - 1` of `State.pack st`.
-/
@[expose] public def origEnvOfPack {In State : QType}
    (inp : In.interp) (st : State.interp) (p : Nat) : Bool :=
  if p = 0 then false
  else if p ≤ In.size then (In.pack inp).getLsbD (p - 1)
  else if p ≤ In.size + State.size then (State.pack st).getLsbD (p - In.size - 1)
  else false

/-- Generic chip-parameterized single-step equivalence between `m : QSeqModule In State Out`
(under `pinPred` and connected-output projection `projOut`) and `siliconStep` under
`(rmap, invBit)`. Definitionally equal to `Baochip1x.Verify.CorrectnessSpec.SiliconStepEquiv`
when instantiated to `qBaochip1xSiliconWrap`, `SiliconFunctionalPins`, and `projSiliconOut`. -/
@[expose] public def QSeqSiliconStepEquiv {In State Out : QType} {nConnPo : Nat}
    (m : QSeqModule In State Out)
    (pinPred : In.interp → Prop)
    (projOut : Out.interp → BitVec nConnPo)
    (siliconStep : BitVec State.size → In.interp → BitVec State.size × BitVec nConnPo)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool := fun _ => false) : Prop :=
  ∀ (q : State.interp) (a : BitVec State.size) (inp : In.interp),
    pinPred inp →
    StatesRelated rmap invBit q a →
    let (q', qOut) := m.stepFn q inp
    let (a', aOut) := siliconStep a inp
    StatesRelated rmap invBit q' a' ∧ projOut qOut = aOut

/-! ## 2. Native Postcondition Witness Bundles (Arch-Free, Pure `Prop`) -/

/-- Native multiplier-cut shard bundle for ONE cut shard (`MulCutNative` v2: `aigCutSubstCheckProc`
× `2`, `mulCutLinkCheckProc` × `1`, `shell` `MiterEquiv`, and `BVP1` lane UNSAT packs) (`<= std3`).
Allows a chip to carry `0`, `1` (e.g. `cram_axi` or a grouped `bio_bdma` cut), or arbitrary `N`
cut shards. -/
public structure MulCutShardBundle where
  shard        : NativeShardEntry
  shellBs      : List UInt8
  goldCutBs    : List UInt8
  implCutBs    : List UInt8
  linkWitBs    : List UInt8
  bvpLanes     : List (List UInt8)
  hBufLens     : shard.subBs.length < 2 ^ 32 ∧ shellBs.length < 2 ^ 32 ∧
    goldCutBs.length < 2 ^ 32 ∧ implCutBs.length < 2 ^ 32 ∧
    ∀ b ∈ bvpLanes, b.length < 2 ^ 32
  hGoldCutPost : ∃ obsG : NativeObs, mulCutPost #[goldCutBs] obsG ∧ obsG.rc = 1#64
  hImplCutPost : ∃ obsI : NativeObs, mulCutPost #[implCutBs] obsI ∧ obsI.rc = 1#64
  hMulLinkPost : ∃ obsL : NativeObs,
    mulCutLinkPost
      #[packFramedBytes [shard.subBs, shellBs, goldCutBs, implCutBs],
        packFramedBytes bvpLanes, linkWitBs] obsL ∧ obsL.rc = 1#64
  hShellEquiv  : ∀ pShell : CecProb,
    parseCecProb shellBs = some pShell → MiterEquiv pShell.toMiter
  hBvpUnsat    : ∀ b ∈ bvpLanes, ∀ prog : BVProgInit.BVLogicalExpr,
    BVProgInit.parse b = some prog → prog.Unsat

/-- Generalized full-miter equivalence bundle combining `ShardCoverNative` (`plainShards` +
`0..N` `cutShards`, `trimWitnessPost` × `M`, `maskCoverPost` × `1`) and `MulCutNative` v2
per cut shard (`<= std3`). Supports `0` cuts, `1` cut (e.g. `cram_axi` or a grouped `bio_bdma`
cut), or arbitrary `N` cuts uniformly. -/
public structure MultiCutFullMiterBundle (origBs : List UInt8) (origProb : CecProb) where
  plainShards : List NativeShardEntry
  cutShards   : List MulCutShardBundle
  hAlign      : ∀ s ∈ (plainShards ++ cutShards.map (·.shard)), s.outIdxsBs.length % 4 = 0
  hOrigIdxLen : ∀ s ∈ (plainShards ++ cutShards.map (·.shard)), ∀ subProb,
    parseCecProb s.subBs = some subProb → s.origIdxBs.length = 4 * subProb.orig.nodes.size
  hTrimPosts  : ∀ s ∈ (plainShards ++ cutShards.map (·.shard)),
    ∃ obs : NativeObs,
      trimWitnessPost #[origBs, s.subBs, s.origIdxBs ++ s.outIdxsBs] obs ∧ obs.rc = 1#64
  hCoverPost  : ∃ obs : NativeObs,
    let allShards := plainShards ++ cutShards.map (·.shard)
    maskCoverPost #[encodeCoverHdr origProb.outs.length
      ((allShards.map (·.outIdxsBs)).flatten.length / 4) ++
      (allShards.map (·.outIdxsBs)).flatten] obs ∧ obs.rc = 1#64
  hPlainEquiv : ∀ s ∈ plainShards, ∀ subProb,
    parseCecProb s.subBs = some subProb → MiterEquiv subProb.toMiter

/-- Native full-miter equivalence bundle combining `ShardCoverNative` (`nonMul1Shards` +
`mul1Shard`, `trimWitnessPost` × `N`, `maskCoverPost` × `1`) and `MulCutNative` v2
(`aigCutSubstCheckProc` × `2`, `mulCutLinkCheckProc` × `1`, `mul1Shell` `MiterEquiv`, and `BVP1`
lane UNSAT packs) (`<= std3`). -/
public structure FullMiterNativeBundle (origBs : List UInt8) (origProb : CecProb) where
  nonMul1Shards : List NativeShardEntry
  mul1Shard     : NativeShardEntry
  hAlign        : ∀ s ∈ (nonMul1Shards ++ [mul1Shard]), s.outIdxsBs.length % 4 = 0
  hOrigIdxLen   : ∀ s ∈ (nonMul1Shards ++ [mul1Shard]), ∀ subProb,
    parseCecProb s.subBs = some subProb → s.origIdxBs.length = 4 * subProb.orig.nodes.size
  hTrimPosts    : ∀ s ∈ (nonMul1Shards ++ [mul1Shard]),
    ∃ obs : NativeObs,
      trimWitnessPost #[origBs, s.subBs, s.origIdxBs ++ s.outIdxsBs] obs ∧ obs.rc = 1#64
  hCoverPost    : ∃ obs : NativeObs,
    let allShards := nonMul1Shards ++ [mul1Shard]
    maskCoverPost #[encodeCoverHdr origProb.outs.length
      ((allShards.map (·.outIdxsBs)).flatten.length / 4) ++
      (allShards.map (·.outIdxsBs)).flatten] obs ∧ obs.rc = 1#64
  hNonMul1Equiv : ∀ s ∈ nonMul1Shards, ∀ subProb,
    parseCecProb s.subBs = some subProb → MiterEquiv subProb.toMiter
  mul1ShellBs   : List UInt8
  goldCutBs     : List UInt8
  implCutBs     : List UInt8
  linkWitBs     : List UInt8
  bvpLanes      : List (List UInt8)
  hBufLens      : mul1Shard.subBs.length < 2 ^ 32 ∧ mul1ShellBs.length < 2 ^ 32 ∧
    goldCutBs.length < 2 ^ 32 ∧ implCutBs.length < 2 ^ 32 ∧
    ∀ b ∈ bvpLanes, b.length < 2 ^ 32
  hGoldCutPost  : ∃ obsG : NativeObs, mulCutPost #[goldCutBs] obsG ∧ obsG.rc = 1#64
  hImplCutPost  : ∃ obsI : NativeObs, mulCutPost #[implCutBs] obsI ∧ obsI.rc = 1#64
  hMulLinkPost  : ∃ obsL : NativeObs,
    mulCutLinkPost
      #[packFramedBytes [mul1Shard.subBs, mul1ShellBs, goldCutBs, implCutBs],
        packFramedBytes bvpLanes, linkWitBs] obsL ∧ obsL.rc = 1#64
  hShellEquiv   : ∀ pShell : CecProb,
    parseCecProb mul1ShellBs = some pShell → MiterEquiv pShell.toMiter
  hBvpUnsat     : ∀ b ∈ bvpLanes, ∀ prog : BVProgInit.BVLogicalExpr,
    BVProgInit.parse b = some prog → prog.Unsat

/-- Left-half `QSeqModule → origProb.outs[*].1` native bundle certified by `modWordToMiterCheckProc`
(`<= std3`). -/
public structure ModWordLeftBundle
    {In State Out : QType} (m : QSeqModule In State Out)
    (origBs : List UInt8) (origProb : CecProb)
    (nConnPo : Nat) (wordWitBs : List UInt8) where
  pkgBs    : List UInt8
  pkg      : ModWordPkg
  callees  : List (Option Nat)
  hPost    : ∃ obsW : NativeObs, modWordToMiterPost #[pkgBs, origBs, wordWitBs] obsW ∧
    obsW.rc = 1#64
  hPkg     : parseModWordPkg pkgBs = some pkg
  hRoot    : pkg.fns[pkg.fns.size - 1]? = some (flattenModQSeq callees m)
  hWf      : m.Wf
  hCallees : CalleesOk pkg (pkg.fns.size - 1) callees (m.step QType.interp QType.interpFn)
  hConnPo  : (rdU32At wordWitBs 24).toNat = nConnPo
  hFlopW   : (rdU32At wordWitBs 28).toNat = State.size
  hStateW  : (rdU32At wordWitBs 32).toNat = State.size
  hOutW    : (rdU32At wordWitBs 36).toNat = Out.size

/-- Right-half `nlBs → ELAG → EMAP → origProb.outs[*].2` native bundle certified by
`elabAigCheckProc`, `elabToMiterCheckProc`, and `verilogSpanCheckProc` (`<= std3`). -/
public structure ElabRightBundle
    (nlBs elabBs origBs emapBs vspWitBs : List UInt8)
    (w : ElabAigWire) (emap : ElabToMiterMap) : Prop where
  hElabPost  : ∃ obsE : NativeObs, elabAigPost #[elabBs] obsE ∧ obsE.rc = 1#64
  hElabParse : parseElabAigWire elabBs = some w
  hEmapPost  : ∃ obsM : NativeObs, elabToMiterPost #[elabBs, origBs, emapBs] obsM ∧
    obsM.rc = 1#64
  hMapParse  : parseElabToMiterMap emapBs = some emap
  hVspPost   : ∃ obsV : NativeObs, verilogSpanPost #[nlBs, elabBs, vspWitBs] obsV ∧
    obsV.rc = 1#64

/-- Pure I/O & `RMap` boundary alignment tying the left (`MWW1`) and right (`EMAP`) miter boundaries
to `(pinPred, projOut, encodePhysPi, rmap, invBit)` (`<= std3`). -/
public structure BoundaryAlign
    {In State Out : QType} {nConnPo : Nat}
    (pinPred : In.interp → Prop)
    (projOut : Out.interp → BitVec nConnPo)
    (origProb : CecProb) (wordWitBs : List UInt8)
    (w : ElabAigWire) (emap : ElabToMiterMap)
    (encodePhysPi : In.interp → Bits w.nPi)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool) : Prop where
  hEnvAlign : ∀ (q : State.interp) (a : BitVec State.size) (inp : In.interp),
    pinPred inp → StatesRelated rmap invBit q a →
    ∃ ρ : Nat → Bool,
      (∀ k < State.size + In.size,
        origProb.orig.evalLit ρ (mwwRootInLit wordWitBs k) =
          (State.pack q ++ In.pack inp).getLsbD k) ∧
      (∀ i : Fin w.nPi,
        (let ml := emap.piMap.getD i.val 0xFFFFFFFF
         if ml == 0xFFFFFFFF then false else origProb.orig.evalLit ρ ml) =
          encodePhysPi inp i) ∧
      (∀ u : Fin w.nFlop,
        origProb.orig.evalLit ρ (emap.flopMap.getD u.val 0) = a.getLsbD u.val)
  hRmapAgree : ∀ u : Fin State.size,
    let rw := mwwRmapWordAt wordWitBs u.val
    (rw >>> 1).toNat = (rmap u).val ∧ ((rw &&& 1) != 0) = invBit u
  hPoAgree : ∀ (out : Out.interp) (j : Fin nConnPo),
    (Out.pack out).getLsbD (mwwPoIdxAt wordWitBs j.val) = (projOut out).getLsbD j.val

/-! ## 3. Constructive Boundary-Alignment Helper (`boundaryAlign_of_origEnvOfPack`) -/

public section

/-- `evalLit` on `origEnvOfPack` for any constant or PI literal (`(l >>> 1).toNat ≤ In.size`)
equals `evalPiLit (In.pack inp) l`. -/
theorem evalLit_origEnvOfPack_pi {In State : QType} {g : Aig}
    (hA : In.size ≤ g.A) (inp : In.interp) (st : State.interp)
    {l : UInt32} (hl : (l >>> 1).toNat ≤ In.size) :
    g.evalLit (origEnvOfPack (State := State) inp st) l = evalPiLit (In.pack inp) l := by
  unfold Aig.evalLit evalPiLit
  by_cases h0 : (l >>> 1).toNat = 0
  · simp only [h0, Aig.evalNode_zero, ↓reduceIte]
  · have h1 : 1 ≤ (l >>> 1).toNat := by omega
    rw [Aig.evalNode_atom g _ h1 (by omega)]
    simp only [origEnvOfPack, h0, hl, ↓reduceIte]

/-- `evalLit` on `origEnvOfPack` for a state-latch literal
`UInt32.ofNat (2 * (In.size + 1 + gIdx)) ^^^ (if inv then 1 else 0)` evaluates to
`(State.pack st).getLsbD gIdx ^^ inv`. -/
theorem evalLit_origEnvOfPack_state {In State : QType} {g : Aig}
    (hA : In.size + State.size ≤ g.A)
    (h32 : 2 * (In.size + 1 + State.size) < 2 ^ 32)
    (inp : In.interp) (st : State.interp)
    {gIdx : Nat} (hg : gIdx < State.size) (inv : Bool) :
    g.evalLit (origEnvOfPack (In := In) (State := State) inp st)
      (UInt32.ofNat (2 * (In.size + 1 + gIdx)) ^^^ (if inv then 1 else 0)) =
      ((State.pack st).getLsbD gIdx ^^ inv) := by
  let lit : UInt32 := UInt32.ofNat (2 * (In.size + 1 + gIdx))
  have hLitN : lit.toNat = 2 * (In.size + 1 + gIdx) := by
    change (BitVec.ofNat 32 (2 * (In.size + 1 + gIdx))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hDiv : (lit >>> 1).toNat = In.size + 1 + gIdx := by
    rw [UInt32.toNat_shiftRight, hLitN, show (1 : UInt32).toNat % 32 = 1 from rfl,
        Nat.shiftRight_eq_div_pow]; omega
  have hAnd : (lit &&& 1) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (lit &&& 1).toNat = 0
    rw [UInt32.toNat_and, hLitN, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  have hEvalLit : g.evalLit (origEnvOfPack (In := In) (State := State) inp st) lit =
      (State.pack st).getLsbD gIdx := by
    unfold Aig.evalLit
    rw [hDiv, hAnd, show ((0 : UInt32) != 0) = false from rfl, Bool.xor_false,
        Aig.evalNode_atom g _ (by omega) (by omega)]
    have hNe0 : ¬ (In.size + 1 + gIdx = 0) := by omega
    have hNotIn : ¬ (In.size + 1 + gIdx ≤ In.size) := by omega
    have hLeTot : In.size + 1 + gIdx ≤ In.size + State.size := by omega
    simp only [origEnvOfPack, hNe0, hNotIn, hLeTot, ↓reduceIte]
    have hSub : In.size + 1 + gIdx - In.size - 1 = gIdx := by omega
    rw [hSub]
  dsimp only [lit] at hEvalLit
  cases inv with
  | false =>
    have hx : UInt32.ofNat (2 * (In.size + 1 + gIdx)) ^^^ (0 : UInt32) =
        UInt32.ofNat (2 * (In.size + 1 + gIdx)) := by
      apply UInt32.eq_of_toBitVec_eq; exact BitVec.xor_zero
    simp only [Bool.false_eq_true, ↓reduceIte, hx, Bool.xor_false]
    exact hEvalLit
  | true =>
    simp only [↓reduceIte, Aig.evalLit_xor_one, hEvalLit, Bool.xor_true]

/-- Constructive discharge of `BoundaryAlign` using `origEnvOfPack` and `encodePhysPiOfEmap`
from purely structural PI/state literal checks (`<= std3`). -/
theorem boundaryAlign_of_origEnvOfPack
    {In State Out : QType} {nConnPo : Nat}
    {pinPred : In.interp → Prop}
    {projOut : Out.interp → BitVec nConnPo}
    {origProb : CecProb} {wordWitBs : List UInt8}
    {w : ElabAigWire} {emap : ElabToMiterMap}
    {rmap : Fin State.size → Fin State.size}
    {invBit : Fin State.size → Bool}
    (hFlopSz : w.nFlop = State.size)
    (hOrigA : In.size + State.size ≤ origProb.orig.A)
    (h32 : 2 * (In.size + 1 + State.size) < 2 ^ 32)
    (hMwwInPi : ∀ k < In.size,
      (mwwRootInLit wordWitBs k >>> 1).toNat ≤ In.size ∧
      ∀ inp : In.interp, pinPred inp →
        evalPiLit (In.pack inp) (mwwRootInLit wordWitBs k) = (In.pack inp).getLsbD k)
    (hMwwInSt : ∀ g < State.size,
      mwwRootInLit wordWitBs (In.size + g) = UInt32.ofNat (2 * (In.size + 1 + g)))
    (hEmapPiBnd : ∀ i < w.nPi,
      let ml := emap.piMap.getD i 0xFFFFFFFF
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ In.size)
    (hEmapFlop : ∀ u : Fin State.size,
      emap.flopMap.getD u.val 0 =
        UInt32.ofNat (2 * (In.size + 1 + (rmap u).val)) ^^^ (if invBit u then 1 else 0))
    (hRmapAgree : ∀ u : Fin State.size,
      let rw := mwwRmapWordAt wordWitBs u.val
      (rw >>> 1).toNat = (rmap u).val ∧ ((rw &&& 1) != 0) = invBit u)
    (hPoAgree : ∀ (out : Out.interp) (j : Fin nConnPo),
      (Out.pack out).getLsbD (mwwPoIdxAt wordWitBs j.val) = (projOut out).getLsbD j.val) :
    BoundaryAlign pinPred projOut origProb wordWitBs w emap
      (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit := by
  refine ⟨fun q a inp hPins hRel => ⟨origEnvOfPack inp q, ?_, ?_, ?_⟩, hRmapAgree, hPoAgree⟩
  · intro k hk
    rw [BitVec.getLsbD_append]
    by_cases hIn : k < In.size
    · simp only [hIn, ↓reduceIte]
      have ⟨hBnd, hEq⟩ := hMwwInPi k hIn
      rw [evalLit_origEnvOfPack_pi (by omega) inp q hBnd, hEq inp hPins]
    · simp only [hIn, ↓reduceIte]
      have hg : k - In.size < State.size := by omega
      have hkEq : In.size + (k - In.size) = k := by omega
      have hEv := evalLit_origEnvOfPack_state (In := In) (State := State) hOrigA h32 inp q hg false
      have hx : UInt32.ofNat (2 * (In.size + 1 + (k - In.size))) ^^^ (0 : UInt32) =
          UInt32.ofNat (2 * (In.size + 1 + (k - In.size))) := by
        apply UInt32.eq_of_toBitVec_eq; exact BitVec.xor_zero
      simp only [Bool.false_eq_true, ↓reduceIte, hx, Bool.xor_false] at hEv
      rw [← hkEq, hMwwInSt (k - In.size) hg, hEv]
      have hSub : In.size + (k - In.size) - In.size = k - In.size := by omega
      rw [hSub]
  · intro i
    unfold encodePhysPiOfEmap
    dsimp only
    by_cases hDead : emap.piMap.getD i.val 0xFFFFFFFF = 0xFFFFFFFF
    · simp [hDead]
    · have hBeq : (emap.piMap.getD i.val 0xFFFFFFFF == 0xFFFFFFFF) = false :=
        beq_eq_false_iff_ne.mpr hDead
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      exact evalLit_origEnvOfPack_pi (by omega) inp q (hEmapPiBnd i.val i.isLt hDead)
  · intro u
    have huSt : u.val < State.size := hFlopSz ▸ u.isLt
    let uFin : Fin State.size := ⟨u.val, huSt⟩
    rw [hEmapFlop uFin,
        evalLit_origEnvOfPack_state (In := In) (State := State) hOrigA h32 inp q
          (rmap uFin).isLt (invBit uFin)]
    rw [hRel, applyRMap, getLsbD_bvOfFn _ _ huSt]

/-! ## 4. Full Miter Equivalence Composition (`ShardCoverNative` + `MulCutNative` v2) -/

/-- Discharge `MiterEquiv` for a single `MulCutShardBundle` via `MulCutNative` v2 (`<= std3`). -/
theorem MulCutShardBundle.miterEquiv (c : MulCutShardBundle) :
    ∀ subProb : CecProb,
      parseCecProb c.shard.subBs = some subProb → MiterEquiv subProb.toMiter := by
  obtain ⟨obsG, hGoldPost, hGoldRc⟩ := c.hGoldCutPost
  obtain ⟨obsI, hImplPost, hImplRc⟩ := c.hImplCutPost
  obtain ⟨obsL, hLinkPost, hLinkRc⟩ := c.hMulLinkPost
  exact miterEquiv_mul1Sub_of_mulCutLinkPosts c.hBufLens
    hGoldPost hGoldRc hImplPost hImplRc hLinkPost hLinkRc c.hShellEquiv c.hBvpUnsat

/-- **Multi-Cut Full-Miter Equivalence (`miterEquiv_of_multiCut_bundle`, `<= std3`):**
Composes `ShardCoverNative.miterEquiv_of_native_trim_cover` over `plainShards ++ cutShards`
with `MulCutShardBundle.miterEquiv` for each of `0..N` multiplier cut shards into full
`MiterEquiv origProb.toMiter`. -/
theorem miterEquiv_of_multiCut_bundle
    {origBs : List UInt8} {origProb : CecProb}
    (hOrig : parseCecProb origBs = some origProb)
    (b : MultiCutFullMiterBundle origBs origProb) :
    MiterEquiv origProb.toMiter := by
  obtain ⟨obsCov, hCovPost, hCovRc⟩ := b.hCoverPost
  refine miterEquiv_of_native_trim_cover hOrig (b.plainShards ++ b.cutShards.map (·.shard))
    b.hAlign b.hOrigIdxLen
    (fun s hs => by
      obtain ⟨obsT, hTPost, hTRc⟩ := b.hTrimPosts s hs
      exact trimWitnessOk_of_post hTPost hTRc)
    (maskCoverOk_of_post hCovPost hCovRc)
    (fun s hs subProb hSubParse => ?_)
  rcases List.mem_append.mp hs with hPlain | hCut
  · exact b.hPlainEquiv s hPlain subProb hSubParse
  · rcases List.mem_map.mp hCut with ⟨c, _, rfl⟩
    exact c.miterEquiv subProb hSubParse

/-- Embed a single-cut `FullMiterNativeBundle` into `MultiCutFullMiterBundle` (`1` cut shard). -/
def FullMiterNativeBundle.toMultiCut {origBs : List UInt8} {origProb : CecProb}
    (b : FullMiterNativeBundle origBs origProb) :
    MultiCutFullMiterBundle origBs origProb where
  plainShards := b.nonMul1Shards
  cutShards :=
    [{ shard := b.mul1Shard
     , shellBs := b.mul1ShellBs
     , goldCutBs := b.goldCutBs
     , implCutBs := b.implCutBs
     , linkWitBs := b.linkWitBs
     , bvpLanes := b.bvpLanes
     , hBufLens := b.hBufLens
     , hGoldCutPost := b.hGoldCutPost
     , hImplCutPost := b.hImplCutPost
     , hMulLinkPost := b.hMulLinkPost
     , hShellEquiv := b.hShellEquiv
     , hBvpUnsat := b.hBvpUnsat }]
  hAlign := b.hAlign
  hOrigIdxLen := b.hOrigIdxLen
  hTrimPosts := b.hTrimPosts
  hCoverPost := b.hCoverPost
  hPlainEquiv := b.hNonMul1Equiv

/-- **Full-Miter Equivalence from Native Checker Posts (`<= std3`):**
Composes `ShardCoverNative.miterEquiv_of_native_trim_cover` (`nonMul1Shards` + `mul1Shard`) with
`MulCutNative.miterEquiv_mul1Sub_of_mulCutLinkPosts` (discharging the single-cut `MulStage1`
linkage obligations natively) into full `MiterEquiv origProb.toMiter`. -/
theorem miterEquiv_full_of_zero_gap_posts
    {origBs : List UInt8} {origProb : CecProb}
    (hOrig : parseCecProb origBs = some origProb)
    (b : FullMiterNativeBundle origBs origProb) :
    MiterEquiv origProb.toMiter :=
  miterEquiv_of_multiCut_bundle hOrig b.toMultiCut

/-! ## 5. Generic Silicon Miter Composition Theorems (`<= std3`) -/

/-- **Generic Single-Step Composition (`qSeqSiliconStepEquiv_of_miter_and_posts`, `<= std3`):**
Unites:
- Left half: `WordAigNative.modWordPkg_eq_origProb_left_of_post`
- Right half: `ElabAigNative.elabWire_eq_origProb_right` + `checkVerilogSpanWire_sound`
- Full miter equivalence: `MiterEquiv origProb.toMiter`
- Boundary alignment: `BoundaryAlign`
into `QSeqSiliconStepEquiv` on the concrete `siliconStepOfElabWire w` alongside
`ByteSpanNetlistSat nlBs w v` (which checks byte-span partitioning of `nlBs` and `ELAG` structural
consistency; the Lean netlist elaborator remains in the TCB for `nlBs → w`). -/
theorem qSeqSiliconStepEquiv_of_miter_and_posts
    {In State Out : QType} {nConnPo : Nat}
    {origBs elabBs emapBs vspWitBs nlBs wordWitBs : List UInt8}
    {origProb : CecProb} {w : ElabAigWire} {emap : ElabToMiterMap}
    (m : QSeqModule In State Out)
    (pinPred : In.interp → Prop)
    (projOut : Out.interp → BitVec nConnPo)
    (encodePhysPi : In.interp → Bits w.nPi)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool)
    (hOrig : parseCecProb origBs = some origProb)
    (hFlopSz : w.nFlop = State.size)
    (hConnPoEq : emap.nConnPo = nConnPo)
    (hLeft : ModWordLeftBundle m origBs origProb nConnPo wordWitBs)
    (hRight : ElabRightBundle nlBs elabBs origBs emapBs vspWitBs w emap)
    (hMiter : MiterEquiv origProb.toMiter)
    (hBound : BoundaryAlign pinPred projOut origProb wordWitBs w emap encodePhysPi rmap invBit) :
    QSeqSiliconStepEquiv m pinPred projOut
      (siliconStepOfElabWire w emap.poMap hFlopSz encodePhysPi) rmap invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspWitBs = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlBs w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))) := by
  obtain ⟨obsW, hWPost, hWRc⟩ := hLeft.hPost
  obtain ⟨obsE, hEPost, hERc⟩ := hRight.hElabPost
  obtain ⟨obsM, hMPost, hMRc⟩ := hRight.hEmapPost
  obtain ⟨obsV, hVPost, hVRc⟩ := hRight.hVspPost
  have hElabRes := hEPost hERc (by simp)
  have hElabChk : checkElabAigWire elabBs = true := hElabRes.1
  obtain ⟨w', hW'Parse, hW'Wf⟩ := hElabRes.2
  have hWEq : w = w' := Option.some.inj (hRight.hElabParse.symm.trans hW'Parse)
  have hElabWf : w.toAig.Wf := hWEq ▸ hW'Wf
  have hEmapChk : checkElabToMiterWire elabBs origBs emapBs = true := hMPost hMRc (by simp)
  have hVspChk : checkVerilogSpanWire nlBs elabBs vspWitBs = true := hVPost hVRc (by simp)
  -- Right-half evaluation agreement (`elabWire_eq_origProb_right`)
  obtain ⟨_, _, _, hOutLenR, hRightEval⟩ :=
    elabWire_eq_origProb_right hRight.hElabParse hElabWf hOrig hRight.hMapParse hEmapChk
  -- Raw Verilog byte-span witness (`checkVerilogSpanWire_sound`)
  obtain ⟨wV, vV, hWVParse, hVVParse, _, hByteSat⟩ := checkVerilogSpanWire_sound hElabChk hVspChk
  have hWVEq : w = wV := Option.some.inj (hRight.hElabParse.symm.trans hWVParse)
  subst hWVEq
  constructor
  · intro q a inp hPins hRel
    obtain ⟨ρ, hRootIn, hPiEq, hFlopEq⟩ := hBound.hEnvAlign q a inp hPins hRel
    have hLeftRes := modWordPkg_eq_origProb_left_of_post m hWPost hWRc hLeft.hPkg hOrig
      hLeft.hRoot hLeft.hWf hLeft.hCallees hLeft.hStateW hLeft.hOutW ρ q inp hRootIn
    dsimp only at hLeftRes
    rw [hLeft.hConnPo, hLeft.hFlopW] at hLeftRes
    obtain ⟨_, hOutLenL, hLeftPo, hLeftFlop⟩ := hLeftRes
    obtain ⟨hRightPo, hRightFlop⟩ := hRightEval ρ
    -- Match `wPiEnv = encodePhysPi inp` and `wFlopEnv = fun u => a.getLsbD u.val`
    have hPiFun : (fun i : Fin w.nPi =>
        let ml := emap.piMap.getD i.val 0xFFFFFFFF
        if ml == 0xFFFFFFFF then false else origProb.orig.evalLit ρ ml) = encodePhysPi inp :=
      funext hPiEq
    have hFlopFun : (fun u : Fin w.nFlop =>
        origProb.orig.evalLit ρ (emap.flopMap.getD u.val 0)) = (fun u => a.getLsbD u.val) :=
      funext hFlopEq
    rw [hPiFun, hFlopFun] at hRightPo hRightFlop
    have hMiterAt : ∀ k < origProb.outs.length,
        origProb.orig.evalLit ρ (origProb.outs.getD k (0, 0)).1 =
          origProb.orig.evalLit ρ (origProb.outs.getD k (0, 0)).2 := by
      intro k hk
      have hGet : origProb.outs.getD k (0, 0) = origProb.outs[k]'hk := by
        simp [List.getD_eq_getElem?_getD, hk]
      rw [hGet]
      exact hMiter ρ (origProb.outs[k]'hk) (List.getElem_mem hk)
    dsimp only [siliconStepOfElabWire]
    constructor
    · -- `StatesRelated rmap invBit q' a'`
      unfold StatesRelated applyRMap
      apply BitVec.eq_of_getLsbD_eq
      intro u hu
      rw [getLsbD_bvOfFn _ _ hu, getLsbD_bvOfFn _ _ hu]
      let uFin : Fin State.size := ⟨u, hu⟩
      let uW : Fin w.nFlop := ⟨u, hFlopSz.symm ▸ hu⟩
      have hEqL := hLeftFlop u hu
      have hEqM := hMiterAt (nConnPo + u) (by omega)
      have hEqR := hRightFlop uW
      rw [hConnPoEq] at hEqR
      have ⟨hRmIdx, hRmInv⟩ := hBound.hRmapAgree uFin
      rw [hRmIdx, hRmInv] at hEqL
      dsimp only [elabWireSiliconStep] at hEqR ⊢
      exact hEqR.symm.trans (hEqM.symm.trans hEqL)
    · -- `projOut qOut = aOut`
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [getLsbD_bvOfFn _ _ hj]
      let jFin : Fin nConnPo := ⟨j, hj⟩
      let jE : Fin emap.nConnPo := ⟨j, hConnPoEq.symm ▸ hj⟩
      have hEqL := hLeftPo j hj
      have hEqM := hMiterAt j (by omega)
      have hEqR := hRightPo jE
      have hPo := hBound.hPoAgree (m.stepFn q inp).2 jFin
      dsimp only [elabWireSiliconStep] at hEqR ⊢
      exact hPo.symm.trans (hEqL.symm.trans (hEqM.trans hEqR))
  · exact ⟨vV, hVVParse, hByteSat⟩

/-- **Generic Single-Cut End-to-End Composition (`qSeqSiliconStepEquiv_of_zero_gap_posts`,
`<= std3`):**
Unites the native checkers (`modWordToMiterCheckProc`, `elabAigCheckProc`, `elabToMiterCheckProc`,
`verilogSpanCheckProc`, `trimWitnessProc`, `maskCoverProc`, `aigCutSubstCheckProc`,
`mulCutLinkCheckProc`, plus `MiterEquiv` on plain shards + shell and `Unsat` on `BVP1` lanes) into
`QSeqSiliconStepEquiv` on `siliconStepOfElabWire w` plus `ByteSpanNetlistSat nlBs w v`. -/
theorem qSeqSiliconStepEquiv_of_zero_gap_posts
    {In State Out : QType} {nConnPo : Nat}
    {origBs elabBs emapBs vspWitBs nlBs wordWitBs : List UInt8}
    {origProb : CecProb} {w : ElabAigWire} {emap : ElabToMiterMap}
    (m : QSeqModule In State Out)
    (pinPred : In.interp → Prop)
    (projOut : Out.interp → BitVec nConnPo)
    (encodePhysPi : In.interp → Bits w.nPi)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool)
    (hOrig : parseCecProb origBs = some origProb)
    (hFlopSz : w.nFlop = State.size)
    (hConnPoEq : emap.nConnPo = nConnPo)
    (hLeft : ModWordLeftBundle m origBs origProb nConnPo wordWitBs)
    (hRight : ElabRightBundle nlBs elabBs origBs emapBs vspWitBs w emap)
    (hMiter : FullMiterNativeBundle origBs origProb)
    (hBound : BoundaryAlign pinPred projOut origProb wordWitBs w emap encodePhysPi rmap invBit) :
    QSeqSiliconStepEquiv m pinPred projOut
      (siliconStepOfElabWire w emap.poMap hFlopSz encodePhysPi) rmap invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspWitBs = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlBs w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))) :=
  qSeqSiliconStepEquiv_of_miter_and_posts m pinPred projOut encodePhysPi rmap invBit
    hOrig hFlopSz hConnPoEq hLeft hRight (miterEquiv_full_of_zero_gap_posts hOrig hMiter) hBound

/-- **Generic Multi-Cut End-to-End Composition (`qSeqSiliconStepEquiv_of_multiCut_posts`,
`<= std3`):**
Generalizes `qSeqSiliconStepEquiv_of_zero_gap_posts` to arbitrary `0..N` multiplier-cut shards
(`MultiCutFullMiterBundle`). -/
theorem qSeqSiliconStepEquiv_of_multiCut_posts
    {In State Out : QType} {nConnPo : Nat}
    {origBs elabBs emapBs vspWitBs nlBs wordWitBs : List UInt8}
    {origProb : CecProb} {w : ElabAigWire} {emap : ElabToMiterMap}
    (m : QSeqModule In State Out)
    (pinPred : In.interp → Prop)
    (projOut : Out.interp → BitVec nConnPo)
    (encodePhysPi : In.interp → Bits w.nPi)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool)
    (hOrig : parseCecProb origBs = some origProb)
    (hFlopSz : w.nFlop = State.size)
    (hConnPoEq : emap.nConnPo = nConnPo)
    (hLeft : ModWordLeftBundle m origBs origProb nConnPo wordWitBs)
    (hRight : ElabRightBundle nlBs elabBs origBs emapBs vspWitBs w emap)
    (hMiter : MultiCutFullMiterBundle origBs origProb)
    (hBound : BoundaryAlign pinPred projOut origProb wordWitBs w emap encodePhysPi rmap invBit) :
    QSeqSiliconStepEquiv m pinPred projOut
      (siliconStepOfElabWire w emap.poMap hFlopSz encodePhysPi) rmap invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspWitBs = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlBs w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))) :=
  qSeqSiliconStepEquiv_of_miter_and_posts m pinPred projOut encodePhysPi rmap invBit
    hOrig hFlopSz hConnPoEq hLeft hRight (miterEquiv_of_multiCut_bundle hOrig hMiter) hBound

#assert_std3 evalLit_origEnvOfPack_pi
#assert_std3 evalLit_origEnvOfPack_state
#assert_std3 boundaryAlign_of_origEnvOfPack
#assert_std3 MulCutShardBundle.miterEquiv
#assert_std3 miterEquiv_of_multiCut_bundle
#assert_std3 miterEquiv_full_of_zero_gap_posts
#assert_std3 qSeqSiliconStepEquiv_of_miter_and_posts
#assert_std3 qSeqSiliconStepEquiv_of_zero_gap_posts
#assert_std3 qSeqSiliconStepEquiv_of_multiCut_posts

end

end LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
