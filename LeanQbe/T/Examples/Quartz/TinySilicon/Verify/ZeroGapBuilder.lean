/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
public import LeanQbe.T.Examples.Cec.ElabAigNative.Emit
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.SiliconEmit
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Chip-Agnostic Tier-0 Open-PDK Post-P&R Zero-Gap Witness Builder
(`LeanQbe.T.Examples.Quartz.TinySilicon.Verify.ZeroGapBuilder`)

Pure Tier-0 (`<= std3`, `0` `LeanQbeAttest`/`Tier1` imports) builder taking ANY Quartz
`QSeqModule` (flattened as a `ModWordPkg`) together with ANY raw post-P&R open-PDK gate-level
Verilog netlist (`nlBytes`, e.g., LibreLane `final/nl/<top>.nl.v` containing CTS clock buffers,
hold buffers, tie cells, and decap/filler cells) and an auditable `CellLib` (`sg13g2Lib` or
`gf180Lib`), and emitting all packed binary witness buffers ready for live x86-64 attestation via
`SiliconMiterBridge.qSeqSiliconStepEquiv_of_miter_and_posts`:
- `pkgBA` (`W2AG` v1)
- `origProb` & `origCec2BA` (`CEC2` 1-step miter)
- `mww1BA` (`MWW1` witness for `modWordToMiterCheckProc`)
- `elabWire` & `elabBA` (`ELAG` v1 witness for `elabAigCheckProc`)
- `emap` & `emapBA` (`EMAP` v1 witness for `elabToMiterCheckProc`)
- `vspWire` & `vspBA` (`VSP1` v1 witness for `verilogSpanCheckProc`)
- `rmap` (`RMap` verified bijective via `checkBijectivePermRMap`)

All witness emission in this module is 100% UNTRUSTED — every single buffer is checked fail-closed
by the formally proved x86-64 JIT checkers and stitched inside Lean's kernel via
`SiliconMiterBridge.qSeqSiliconStepEquiv_of_miter_and_posts` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Verify.ZeroGapBuilder

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001

@[expose] public section

/-! ## 1. Port & Flop Name Alignment Helpers (Untrusted) -/

/-- Build a map from `(portName, bitIdx)` to packed LSB-first Gold bit index from `PortSlice`s. -/
def buildPortSliceBitMap (slices : List PortSlice) : Std.HashMap (String × Nat) Nat := Id.run do
  let mut mp : Std.HashMap (String × Nat) Nat := {}
  let mut off : Nat := 0
  for s in slices do
    for b in [0:s.width] do
      mp := mp.insert (s.name, b) (off + b)
    off := off + s.width
  return mp

/-- Parse an escaped or plain state-bit identifier like `state_q[12]` or `\state_q[12]` into
`some 12`. -/
def parseBracketBitIdx? (regName s : String) : Option Nat :=
  let cleaned := if s.startsWith "\\" then (s.drop 1).trimAscii.toString else s.trimAscii.toString
  if cleaned == regName then some 0
  else
    let pfx := regName ++ "["
    if cleaned.startsWith pfx && cleaned.endsWith "]" then
      let inner := (cleaned.drop pfx.length).dropEnd 1 |>.toString
      inner.toNat?
    else none

/-- Extract the Q-net string (if simple identifier or bit-select) of each DFF lane in `m.insts`
in the exact order emitted by `elaborateModule`. -/
def collectDffQNetStrings (m : NetlistModule) (lib : CellLib) : Array String := Id.run do
  let mut out : Array String := #[]
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | some (.dff spec) =>
      for lane in spec.lanes do
        let qStr :=
          match inst.conns.find? (fun c => c.port == lane.qPin) with
          | some { expr := some (.ident nm), .. } => nm
          | some { expr := some (.bitSelect nm idx), .. } => s!"{nm}[{idx}]"
          | _ =>
            match lane.qnPin with
            | some qnp =>
              match inst.conns.find? (fun c => c.port == qnp) with
              | some { expr := some (.ident nm), .. } => nm
              | some { expr := some (.bitSelect nm idx), .. } => s!"{nm}[{idx}]"
              | _ => ""
            | none => ""
        out := out.push qStr
    | _ => pure ()
  return out

/-- Parse a physical flop Q-net string against flat (`state_q`, `state_q_raw`, `state_aon_q`,
`state_aon_raw_q`) or split-bank ICG (`state_aon_lo_q`, `state_aon_lo_raw_q`, `state_gated_q`,
`state_gated_raw_q`, `state_aon_hi_q`, `state_aon_hi_raw_q`, `state_aon_q`, `state_aon_raw_q`)
register names into `some (goldBitIdx, isRaw)`.
`bankLayout? = some (loAonW, gatedW)` partitions `stateW` into `[0, loAonW)` low AON,
`[loAonW, loAonW + gatedW)` gated, and `[loAonW + gatedW, stateW)` high AON. -/
def parseStateBankBitIdx? (stateW : Nat) (bankLayout? : Option (Nat × Nat))
    (regName qStr : String) : Option (Nat × Bool) :=
  if let some i := parseBracketBitIdx? regName qStr then
    if i < stateW then some (i, false) else none
  else if let some i := parseBracketBitIdx? (regName ++ "_raw") qStr then
    if i < stateW then some (i, true) else none
  else
    match bankLayout? with
    | none =>
      if let some i := parseBracketBitIdx? "state_aon_q" qStr then
        if i < stateW then some (i, false) else none
      else if let some i := parseBracketBitIdx? "state_aon_raw_q" qStr then
        if i < stateW then some (i, true) else none
      else none
    | some (loAonW, gatedW) =>
      let gLo := min loAonW stateW
      let gHi := min (gLo + gatedW) stateW
      let hiAonW := stateW - gHi
      if let some i := parseBracketBitIdx? "state_aon_lo_q" qStr then
        if i < gLo then some (i, false) else none
      else if let some i := parseBracketBitIdx? "state_aon_lo_raw_q" qStr then
        if i < gLo then some (i, true) else none
      else if let some i := parseBracketBitIdx? "state_gated_q" qStr then
        if i < gHi - gLo then some (gLo + i, false) else none
      else if let some i := parseBracketBitIdx? "state_gated_raw_q" qStr then
        if i < gHi - gLo then some (gLo + i, true) else none
      else if let some i := parseBracketBitIdx? "state_aon_hi_q" qStr then
        if i < hiAonW then some (gHi + i, false) else none
      else if let some i := parseBracketBitIdx? "state_aon_hi_raw_q" qStr then
        if i < hiAonW then some (gHi + i, true) else none
      else if let some i := parseBracketBitIdx? "state_aon_q" qStr then
        if gLo == 0 && gatedW > 0 then
          if i < hiAonW then some (gHi + i, false) else none
        else if i < stateW then some (i, false) else none
      else if let some i := parseBracketBitIdx? "state_aon_raw_q" qStr then
        if gLo == 0 && gatedW > 0 then
          if i < hiAonW then some (gHi + i, true) else none
        else if i < stateW then some (i, true) else none
      else none

/-- Build a bijective `RMap` mapping each elaborated post-P&R flop `u < stateW` to its Gold
`state_q[k]` bit index (and inversion bit when `*_raw_q` XOR-masked async-reset banks are used).
Matches flat and split-bank Q-nets directly and assigns any remaining OpenROAD-renamed
output-buffered flop (`net34` etc.) cleanly. -/
def inferStateRegRMap (m : NetlistModule) (lib : CellLib) (stateW : Nat)
    (regName : String := "state_q")
    (bankLayout? : Option (Nat × Nat) := none)
    (invGoldMask : Nat := 0) : Except String RMap := do
  let qNets := collectDffQNetStrings m lib
  if qNets.size != stateW then
    .error s!"inferStateRegRMap: found {qNets.size} DFF lanes, expected {stateW}"
  let mut assigned : Array (Option (Nat × Bool)) := Array.replicate stateW none
  let mut usedGold : Array Bool := Array.replicate stateW false
  let mut anyRaw : Bool := false
  for u in [0:stateW] do
    if let some (gIdx, isRaw) := parseStateBankBitIdx? stateW bankLayout? regName (qNets[u]!) then
      if gIdx < stateW && !usedGold[gIdx]! then
        if isRaw then anyRaw := true
        let inv := isRaw && invGoldMask.testBit gIdx
        assigned := assigned.set! u (some (gIdx, inv))
        usedGold := usedGold.set! gIdx true
  -- Collect unmatched physical flops and unmatched Gold state indices
  let mut freeImpl : Array Nat := #[]
  let mut freeGold : Array Nat := #[]
  for u in [0:stateW] do
    if assigned[u]!.isNone then freeImpl := freeImpl.push u
    if !usedGold[u]! then freeGold := freeGold.push u
  if freeImpl.size != freeGold.size then
    let msg :=
      s!"inferStateRegRMap: internal mismatch freeImpl={freeImpl.size} freeGold={freeGold.size}"
    .error msg
  if freeImpl.size == 1 then
    let gIdx := freeGold[0]!
    assigned := assigned.set! freeImpl[0]! (some (gIdx, anyRaw && invGoldMask.testBit gIdx))
  else if freeImpl.size > 1 then
    -- Fallback: pair in sorted order (checked fail-closed by CEC)
    for k in [0:freeImpl.size] do
      let gIdx := freeGold[k]!
      assigned := assigned.set! freeImpl[k]! (some (gIdx, anyRaw && invGoldMask.testBit gIdx))
  let mut entries : Array RMapEntry := Array.mkEmpty stateW
  for u in [0:stateW] do
    match assigned[u]! with
    | some (gIdx, inv) => entries := entries.push (.goldBit gIdx inv)
    | none => .error s!"inferStateRegRMap: flop {u} unassigned"
  let rm : RMap := { entries := entries, piConsts := [] }
  if !checkBijectivePermRMap rm stateW then
    .error s!"inferStateRegRMap: inferred RMap is not a bijection on {stateW} flops"
  .ok rm

/-! ## 2. Complete Post-P&R Zero-Gap Witness Bundle -/

/-- All untrusted binary witness buffers and parsed structures needed to discharge
`SiliconMiterBridge.qSeqSiliconStepEquiv_of_miter_and_posts` on a post-P&R open-PDK netlist. -/
structure PostPnrZeroGapBundle where
  nlBytes     : ByteArray
  nlElab      : ElabNetlist
  rm          : RMap
  pkgBA       : ByteArray
  gGold       : AigerSeq
  gImplRaw    : AigerSeq
  gImpl       : AigerSeq
  origProb    : CecProb
  origCec2BA  : ByteArray
  mww1BA      : ByteArray
  elabWire    : ElabAigWire
  elabBA      : ByteArray
  emap        : ElabToMiterMap
  emapBA      : ByteArray
  vspWire     : VerilogSpanWire
  vspBA       : ByteArray
  piKeysMsb         : Array (String × Nat)
  poKeysMsb         : Array (String × Nat)
  latchReport?      : Option LatchRfAuditReport := none
  latchEnImpPoSpecs : Array (String × Nat × Nat) := #[]

/-- Build the complete Zero-Gap witness bundle directly from raw post-P&R Verilog bytes
(`nlBytes`), a `CellLib` (`sg13g2Lib` or `gf180Lib`), a flattened `ModWordPkg`, and the named
`inSlices` / `outSlices` matching `QType.pack`. -/
def buildPostPnrZeroGapBundle
    (nlBytes : ByteArray) (topModName : String) (lib : CellLib)
    (pkg : ModWordPkg) (inW stateW outW : Nat)
    (inSlices outSlices : List PortSlice)
    (regName : String := "state_q")
    (rmOverride? : Option RMap := none)
    (bankLayout? : Option (Nat × Nat) := none)
    (invGoldMask : Nat := 0)
    (connOutW? : Option Nat := none)
    (cutBb : Bool := false)
    (latchCfg? : Option LatchRfAuditCfg := none) : Except String PostPnrZeroGapBundle := do
  let connOutW := connOutW?.getD outW
  if connOutW > outW then
    .error s!"buildPostPnrZeroGapBundle: connOutW {connOutW} > outW {outW}"
  let src := String.fromUTF8! nlBytes
  let design ← parseDesign src
  let topModRaw ←
    match design.modules.find? (fun m => m.name == topModName) with
    | some m => .ok m
    | none => .error s!"buildPostPnrZeroGapBundle: module `{topModName}` not found"
  let (topMod0, latchReport?, latchImpPortSet) ←
    match latchCfg? with
    | none => .ok (topModRaw, none, ({} : Std.HashSet String))
    | some lcfg =>
      let lres ← auditAndRewriteLatchRf topModRaw lib lcfg
      let s := lres.enImpPorts.foldl (fun acc nm => acc.insert nm) ({} : Std.HashSet String)
      .ok (lres.rewrittenMod, some lres.report, s)
  let (topMod, _) ← if cutBb then cutBlackboxes topMod0 lib else .ok (topMod0, [])
  let (nlElab, _) ← elaborateModule topMod lib
  let (piKeysMsb, poKeysMsb) := collectPortBitKeysMsb topMod
  if piKeysMsb.size != nlElab.piIds.size then
    .error s!"buildPostPnrZeroGapBundle: PI key count {piKeysMsb.size} != {nlElab.piIds.size}"
  if poKeysMsb.size != nlElab.poSigs.size then
    .error s!"buildPostPnrZeroGapBundle: PO key count {poKeysMsb.size} != {nlElab.poSigs.size}"
  let inMap := buildPortSliceBitMap inSlices
  let outMap := buildPortSliceBitMap outSlices
  let mut implPiToGoldPi : Array (Option Nat) := Array.mkEmpty piKeysMsb.size
  for k in piKeysMsb do
    implPiToGoldPi := implPiToGoldPi.push (inMap.get? k)
  let mut implPoMap : Std.HashMap (String × Nat) Nat := {}
  let mut latchEnImpPoSpecs : Array (String × Nat × Nat) := #[]
  for j in [0:poKeysMsb.size] do
    let key := poKeysMsb[j]!
    implPoMap := implPoMap.insert key j
    if latchImpPortSet.contains key.1 then
      latchEnImpPoSpecs := latchEnImpPoSpecs.push (key.1, key.2, j)
  let mut goldPoToImplPo : Array (Option Nat) := Array.replicate connOutW none
  let mut poMap : Array Nat := Array.replicate connOutW 0
  for (key, gIdx) in outMap.toList do
    match implPoMap.get? key with
    | some implJ =>
      if gIdx < connOutW then
        goldPoToImplPo := goldPoToImplPo.set! gIdx (some implJ)
        poMap := poMap.set! gIdx implJ
    | none => .error s!"buildPostPnrZeroGapBundle: missing output port bit {key.1}[{key.2}]"
  for gIdx in [0:connOutW] do
    if goldPoToImplPo[gIdx]!.isNone then
      .error s!"buildPostPnrZeroGapBundle: gold PO bit {gIdx} unmapped"
  let rm ←
    match rmOverride? with
    | some r => .ok r
    | none => inferStateRegRMap topMod lib stateW regName bankLayout? invGoldMask
  let poIdx := Array.range connOutW
  let (gGoldFull, mww1BA) ← buildBaochipModWordToMiterWitnessBA pkg inW stateW outW {} rm poIdx
  let gGold : AigerSeq :=
    if connOutW == outW then gGoldFull
    else { gGoldFull with O := connOutW, outs := poIdx.map fun idx => gGoldFull.outs.getD idx 0 }
  let (gImplRaw, elabWire) ← emitElabAigWitness nlElab
  for (pNm, _, poIdx) in latchEnImpPoSpecs do
    if elabWire.poLits.getD poIdx 0 == 0 then
      .error s!"buildPostPnrZeroGapBundle: latch imp PO `{pNm}` folded to constant 0!"
  let elabBA := fastEncodeElabAigWireBA elabWire
  let gImpl ← remapImplAigerToGoldIo gImplRaw inW connOutW implPiToGoldPi goldPoToImplPo piKeysMsb 0
  let (origProb, _, _) ← fastBuildStepMiterProb gGold gImpl rm
  let origCec2BA := encodeCecProbBA origProb
  let (emap, emapBA) ←
    emitElabToMiterWitnessFromRemapBA elabWire gImpl origProb inW implPiToGoldPi rm poMap gGold.A
  let (vspWire, vspBA) ← emitElabVerilogSpanWitness nlBytes nlElab elabWire elabBA
  let pkgBA := encodeModWordPkgBA pkg
  .ok
    { nlBytes, nlElab, rm, pkgBA, gGold, gImplRaw, gImpl, origProb, origCec2BA
    , mww1BA, elabWire, elabBA, emap, emapBA, vspWire, vspBA, piKeysMsb, poKeysMsb
    , latchReport?, latchEnImpPoSpecs }

/-! ## 3. Pure Tier-0 Sanity Check (`<= std3`) -/

#assert_std3 buildPortSliceBitMap
#assert_std3 parseBracketBitIdx?
#assert_std3 parseStateBankBitIdx?
#assert_std3 inferStateRegRMap

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Verify.ZeroGapBuilder
