/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Emit
public import LeanQbe.T.Examples.Cec.Netlist.AigLowerCore
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Chip-Agnostic Linear-Time Silicon `VSP1` v1 Witness Emitter
(`LeanQbe.T.Examples.Cec.VerilogSpanNative.SiliconEmit`)

Given raw structural Verilog source bytes `nlBytes` (e.g., multi-megabyte post-layout gate-level
netlists), an elaborated `nlTicks : ElabNetlist`, and its lowered `ELAG` v1 witness
`(elagWire, elagBA)`, emits a `VSP1` v1 witness `ByteArray` accepted by `verilogSpanCheckProc`
(`LeanQbe.T.Amd64.Examples.NativeVerilogSpan.verilogSpanReal`) in `O(N)` linear time:
- Pass 1 (`spans`): contiguous byte-span scan via `scanVerilogSpansBA`.
- Pass 2 (`insts`, `ports`): acyclic module/cell span offset table from `spans`, plus port-binding
  literal equalities extracted from `ELAG` `COPY` ops.
- Pass 3 (`cells`): `ELAG` op (`ASSIGN_COPY`, `COMB_OP`, `ICG`), flop (`DFF_FLOP`), and PI/PO
  (`BLACKBOX_CUT`) records paired with synthetic `instIdx` indices (`k % nInsts`, `u % nInsts`,
  and `0` for PIs/POs) because `ElabAigWire` does not carry per-op Verilog source-span provenance.
- Pass 4 (`clkHops`, `deadFlags`): backward clock/reset cone hops (`BUF`, `INV`, `ICG_GATE`) and
  backward-reachability dead-net isolation flags (`deadFlags[id] ∈ {0, 1}`).

**TCB note:** All definitions here are `<= std3` and chip-agnostic, and emitted payloads are
checked by `verilogSpanCheckProc` against `ByteSpanNetlistSat`. However, `ByteSpanNetlistSat`
verifies only contiguous byte-span coverage of `nlBytes` and `ELAG` structural/dead-net
consistency — it does **not** parse Verilog syntax or check that `ELAG` ops/flops match the
Verilog cell at `insts[instIdx]`. The Lean netlist elaborator (`Parser`, `Hier`, `ClockTrace`,
`Elab`, composite sequential wrappers, `tieUndrivenModOutputs`, `emitElabAigWitness`) remains in
the TCB for `nlBytes → elagWire`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.VerilogSpanNative

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.ElabAigNative

public section

/-- Read little-endian `u32` word `idx` from a `ByteArray` (returns `0` if out of bounds). -/
def rdWordBA (ba : ByteArray) (idx : Nat) : Nat :=
  let off := 4 * idx
  if h3 : off + 3 < ba.size then
    have h0 : off < ba.size := by omega
    have h1 : off + 1 < ba.size := by omega
    have h2 : off + 2 < ba.size := by omega
    let b0 := (ba.get off h0).toUInt32
    let b1 := (ba.get (off + 1) h1).toUInt32
    let b2 := (ba.get (off + 2) h2).toUInt32
    let b3 := (ba.get (off + 3) h3).toUInt32
    (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)).toNat
  else 0

/-- Fast `O(1)` header consistency check between `elagWire` and `elagBA`. -/
def verifyElagHeaderBA (w : ElabAigWire) (elagBA : ByteArray) : Except String Unit := do
  let expBytes := 4 * elabAigTotalWords w.numNets w.nPi w.nFlop w.nPo w.nAnd w.nOp
  if elagBA.size != expBytes then
    .error s!"emitElabVerilogSpanWitness: elagBA size {elagBA.size} != expected {expBytes}"
  if elagBA.size < 32 then
    .error "emitElabVerilogSpanWitness: elagBA shorter than 32-byte header"
  if rdWordBA elagBA 0 != elabAigMagic || rdWordBA elagBA 1 != elabAigVersion then
    .error "emitElabVerilogSpanWitness: elagBA magic/version mismatch"
  if rdWordBA elagBA 2 != w.numNets || rdWordBA elagBA 3 != w.nPi ||
     rdWordBA elagBA 4 != w.nFlop || rdWordBA elagBA 5 != w.nPo ||
     rdWordBA elagBA 6 != w.nAnd || rdWordBA elagBA 7 != w.nOp then
    .error "emitElabVerilogSpanWitness: elagBA header counts disagree with elagWire"
  .ok ()

/-- Build Pass 2a acyclic module/cell instance records in `O(spans.size)` linear time.
Each `MODULE_HDR` (`kind = 0`) span opens a root instance (`parentInst = vspRootParent`) and each
subsequent `CELL_INST` (`kind = 3`) span anchors as a child of the active module (`parent < i`). -/
def buildInstsFromSpans (nlBytes : ByteArray) (spans : Array VspSpan) :
    Except String (Array VspInst) := do
  if spans.isEmpty then
    .error "emitElabVerilogSpanWitness: zero Verilog spans scanned from nlBytes"
  let mut insts : Array VspInst := Array.mkEmpty (spans.size / 2 + 1)
  let mut curModInst : Option Nat := none
  for h : s in [0:spans.size] do
    let sp := spans[s]
    if sp.kind == 0 then
      let (nmOff, nmLen) := (findSpanIdentBA nlBytes sp).getD (sp.startByte, 1)
      let idx := insts.size
      insts := insts.push
        { spanIdx := s, modNameOff := nmOff, modNameLen := nmLen, parentInst := vspRootParent }
      curModInst := some idx
    else if sp.kind == 3 then
      let (nmOff, nmLen) := (findSpanIdentBA nlBytes sp).getD (sp.startByte, 1)
      let par := curModInst.getD vspRootParent
      insts := insts.push
        { spanIdx := s, modNameOff := nmOff, modNameLen := nmLen, parentInst := par }
    else if sp.kind == 4 then
      curModInst := none
  if insts.isEmpty then
    let sp0 := spans[0]!
    let (nmOff, nmLen) := (findSpanIdentBA nlBytes sp0).getD (sp0.startByte, 1)
    insts := insts.push
      { spanIdx := 0, modNameOff := nmOff, modNameLen := nmLen, parentInst := vspRootParent }
  .ok insts

/-- Mark a `NetSig` in a boolean mask array if it refers to an in-bounds net ID. -/
def markNetSig (mask : Array Bool) : NetSig → Array Bool
  | .const _ => mask
  | .net id  => if h : id < mask.size then mask.set id true h else mask

/-- Compute the backward clock/enable/reset net cone across `nlTicks.flops` and `elagWire.ops`
in one `O(nFlop + nOp)` reverse linear pass. -/
def computeClockCone (nlTicks : ElabNetlist) (w : ElabAigWire) : Array Bool := Id.run do
  let numNets := w.numNets
  let mut inClk : Array Bool := Array.replicate numNets false
  for f in nlTicks.flops do
    inClk := markNetSig inClk f.rootClock
    for en in f.enConds do
      inClk := markNetSig inClk en.enSig
      if let some te := en.teSig? then
        inClk := markNetSig inClk te
    if let some rs := f.rst.sig? then
      inClk := markNetSig inClk rs
    if let some ss := f.rst.setSig? then
      inClk := markNetSig inClk ss
  for rev in [0:w.nOp] do
    let k := w.nOp - 1 - rev
    let op := w.ops.getD k default
    if op.outId < numNets && inClk.getD op.outId false then
      if op.tag == 1 then
        if h : op.aId < inClk.size then inClk := inClk.set op.aId true h
      else if op.tag == 2 || op.tag == 3 then
        if h1 : op.aId < inClk.size then inClk := inClk.set op.aId true h1
        if h2 : op.bId < inClk.size then inClk := inClk.set op.bId true h2
  return inClk

/-- Compute backward-reachability dead-net flags (`0 = live`, `1 = dead`) over `elagWire`.
Guarantees that every flop `qId`/`nextId`, every PO `poId`, and every input of every live `ELAG`
op is marked live (`0`), matching `Spec.checkVspDeadSection` 1-to-1. -/
def computeDeadFlags (w : ElabAigWire) : Array Nat := Id.run do
  let numNets := w.numNets
  let mut live : Array Bool := Array.replicate numNets false
  for p in [0:w.nPo] do
    let poId := w.poIds.getD p 0
    if h : poId < live.size then live := live.set poId true h
  for u in [0:w.nFlop] do
    let qId := w.flopQIds.getD u 0
    let nId := w.flopNextIds.getD u 0
    if hq : qId < live.size then live := live.set qId true hq
    if hn : nId < live.size then live := live.set nId true hn
  -- Topological reverse sweep (plus up to 3 safeguard sweeps for non-topo synthetic ops)
  let mut changed := true
  for _ in [0:4] do
    if changed then
      changed := false
      for rev in [0:w.nOp] do
        let k := w.nOp - 1 - rev
        let op := w.ops.getD k default
        if op.outId < numNets && live.getD op.outId false then
          if op.tag == 1 then
            if h : op.aId < live.size then
              if !live[op.aId] then
                live := live.set op.aId true h
                changed := true
          else if op.tag == 2 || op.tag == 3 then
            if h1 : op.aId < live.size then
              if !live[op.aId] then
                live := live.set op.aId true h1
                changed := true
            if h2 : op.bId < live.size then
              if !live[op.bId] then
                live := live.set op.bId true h2
                changed := true
  -- Fail-safe: if any live op still reads a dead net (degenerate cycle), mark all live
  let mut ok := true
  for k in [0:w.nOp] do
    let op := w.ops.getD k default
    if op.outId < numNets && live.getD op.outId false then
      if op.tag == 1 then
        if !live.getD op.aId false then ok := false
      else if op.tag == 2 || op.tag == 3 then
        if !live.getD op.aId false || !live.getD op.bId false then ok := false
  let mut deadFlags : Array Nat := Array.mkEmpty numNets
  for id in [0:numNets] do
    deadFlags := deadFlags.push (if ok && !live.getD id false then 1 else 0)
  return deadFlags

/-- Extract Pass 2b port-binding literal equalities, Pass 3 cell/flop/boundary records, and
Pass 4a clock/reset trace hops from `(nlTicks, w)` in one linear pass (`O(nOp + nFlop + nPi +
nPo)`).

Fails closed when `nInsts == 0` (since every `VspPortBind`, `VspCellRec`, and non-ICG `VspClkHop`
requires `instIdx < nInsts`). For `nInsts > 0`, `ELAG` ops and flops do not carry Verilog
source-span provenance (and `w.nOp` typically exceeds `nInsts` because multi-input cells decompose
into multiple 2-input `ELAG` ops), so `instIdx` is populated with explicit synthetic modulo/root
indices (`k % nInsts` for ops, `u % nInsts` for flops, `0` for PIs/POs); see `ByteSpanNetlistSat`
for the resulting TCB boundary. -/
def buildElagBridgeTables (nlTicks : ElabNetlist) (w : ElabAigWire) (nInsts : Nat) :
    Except String (Array VspPortBind × Array VspCellRec × Array VspClkHop) := do
  if nInsts == 0 then
    .error "buildElagBridgeTables: nInsts == 0 (cannot assign valid VSP1 instIdx < nInsts)"
  let numNets := w.numNets
  let inClk := computeClockCone nlTicks w
  let mut ports : Array VspPortBind := #[]
  let mut cells : Array VspCellRec := Array.mkEmpty (w.nOp + w.nFlop + w.nPi + w.nPo)
  let mut clkHops : Array VspClkHop := #[]
  -- Explicit synthetic root instance index (`0 < nInsts`) for boundary PI/PO records.
  let rootInstIdx : Nat := 0
  for k in [0:w.nOp] do
    let op := w.ops.getD k default
    if op.outId < numNets then
      -- Synthetic round-robin instance index (`< nInsts`): `ELAG` ops lack source-span provenance.
      let instIdx := k % nInsts
      if op.tag == 1 && op.aId < numNets && op.bId ≤ 1 then
        cells := cells.push
          { instIdx := instIdx, cellKind := 0, elagIdx := k
          , aNet := op.aId, bNet := op.bId, outNet := op.outId }
        if op.bId == 0 && w.netToLit.getD op.outId 0 == w.netToLit.getD op.aId 0 then
          ports := ports.push { instIdx := instIdx, childNet := op.outId, parentNet := op.aId }
        if inClk.getD op.outId false then
          let dstL := w.netToLit.getD op.outId 0
          let srcL := w.netToLit.getD op.aId 0
          if op.bId == 0 && dstL == srcL then
            clkHops := clkHops.push
              { instIdx := instIdx, hopKind := 0, srcNet := op.aId, dstNet := op.outId }
          else if op.bId == 1 && dstL == (srcL ^^^ 1) then
            clkHops := clkHops.push
              { instIdx := instIdx, hopKind := 1, srcNet := op.aId, dstNet := op.outId }
      else if op.tag == 2 && op.aId < numNets && op.bId < numNets then
        cells := cells.push
          { instIdx := instIdx, cellKind := 3, elagIdx := k
          , aNet := op.aId, bNet := op.bId, outNet := op.outId }
        if inClk.getD op.outId false then
          clkHops := clkHops.push
            { instIdx := k, hopKind := 2, srcNet := op.aId, dstNet := op.outId }
      else
        cells := cells.push
          { instIdx := instIdx, cellKind := 1, elagIdx := k
          , aNet := op.aId, bNet := op.bId, outNet := op.outId }
  for u in [0:w.nFlop] do
    let qId := w.flopQIds.getD u 0
    let nId := w.flopNextIds.getD u 0
    let clkNet :=
      match (nlTicks.flops.getD u default).rootClock with
      | .net cid => if cid < numNets then cid else qId
      | .const _ => qId
    if qId < numNets && nId < numNets && clkNet < numNets then
      -- Synthetic round-robin instance index (`< nInsts`): `ELAG` flops lack span provenance.
      let instIdx := u % nInsts
      cells := cells.push
        { instIdx := instIdx, cellKind := 2, elagIdx := u
        , aNet := nId, bNet := clkNet, outNet := qId }
  for i in [0:w.nPi] do
    let piId := w.piIds.getD i 0
    if piId < numNets then
      cells := cells.push
        { instIdx := rootInstIdx, cellKind := 4, elagIdx := 0
        , aNet := i, bNet := 0, outNet := piId }
  for p in [0:w.nPo] do
    let poId := w.poIds.getD p 0
    if poId < numNets then
      cells := cells.push
        { instIdx := rootInstIdx, cellKind := 4, elagIdx := 1
        , aNet := p, bNet := 0, outNet := poId }
  .ok (ports, cells, clkHops)

/-- `buildElagBridgeTables` fails closed when `nInsts = 0` (`<= std3`). -/
theorem buildElagBridgeTables_zero_insts_err (nlTicks : ElabNetlist) (w : ElabAigWire) :
    (buildElagBridgeTables nlTicks w 0).isOk = false := by
  unfold buildElagBridgeTables
  rfl

/-- Chip-agnostic `O(N)` `VSP1` v1 silicon witness emitter returning `(VerilogSpanWire, ByteArray)`
ready for `verilogSpanCheckProc` (`NativeVerilogSpan.verilogSpanReal`). -/
def emitElabVerilogSpanWitness
    (nlBytes : ByteArray) (nlTicks : ElabNetlist)
    (elagWire : ElabAigWire) (elagBA : ByteArray) :
    Except String (VerilogSpanWire × ByteArray) := do
  verifyElagHeaderBA elagWire elagBA
  let spans ← scanVerilogSpansBA nlBytes
  let insts ← buildInstsFromSpans nlBytes spans
  if insts.isEmpty then
    .error "emitElabVerilogSpanWitness: zero Verilog instances built from nlBytes"
  let (ports, cells, clkHops) ← buildElagBridgeTables nlTicks elagWire insts.size
  let deadFlags := computeDeadFlags elagWire
  let v : VerilogSpanWire :=
    { nSpans      := spans.size
    , nInsts      := insts.size
    , nPorts      := ports.size
    , nCells      := cells.size
    , nClkHops    := clkHops.size
    , nDeadNets   := elagWire.numNets
    , elagNumNets := elagWire.numNets
    , elagNOp     := elagWire.nOp
    , spans       := spans
    , insts       := insts
    , ports       := ports
    , cells       := cells
    , clkHops     := clkHops
    , deadFlags   := deadFlags }
  let witBytes := 4 * vspTotalWords v.nSpans v.nInsts v.nPorts v.nCells v.nClkHops v.nDeadNets
  let totArena := nlBytes.size + elagBA.size + witBytes
  if totArena > maxNativeArenaBytes then
    .error s!"emitElabVerilogSpanWitness: arena {totArena} B exceeds maxNativeArenaBytes"
  let vspBA := fastEncodeVerilogSpanWireBA v
  .ok (v, vspBA)

/-- Chip-agnostic `O(N)` `VSP1` v1 silicon witness emitter returning `ByteArray` ready for
`LeanQbe.Attest.runExec (mkConst ``verilogSpanCheckProc) #[nlBytes, elagBA, vspBA] {}`. -/
def emitElabVerilogSpanWitnessBA
    (nlBytes : ByteArray) (nlTicks : ElabNetlist)
    (elagWire : ElabAigWire) (elagBA : ByteArray) : Except String ByteArray := do
  let (_, vspBA) ← emitElabVerilogSpanWitness nlBytes nlTicks elagWire elagBA
  .ok vspBA

end

#assert_std3 rdWordBA
#assert_std3 verifyElagHeaderBA
#assert_std3 buildInstsFromSpans
#assert_std3 computeClockCone
#assert_std3 computeDeadFlags
#assert_std3 buildElagBridgeTables
#assert_std3 buildElagBridgeTables_zero_insts_err
#assert_std3 emitElabVerilogSpanWitness
#assert_std3 emitElabVerilogSpanWitnessBA

end LeanQbe.T.Examples.Cec.VerilogSpanNative
