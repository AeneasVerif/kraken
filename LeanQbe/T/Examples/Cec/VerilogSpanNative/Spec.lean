/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Spec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure-Lean Specification & Soundness of `VerilogSpanNative` (`VSP1` v1)
(`LeanQbe.T.Examples.Cec.VerilogSpanNative.Spec`)

Defines the compact little-endian `u32` byte-span witness format `VSP1` v1 (`magic = 0x31505356`,
`version = 1`) checking byte-span partitioning of Verilog source bytes (`nlBs`) and internal
structural consistency against a verified `ELAG` v1 netlist (`elagBs`) in 4 linear zero-malloc
passes:
1. **Pass 1 (Contiguous Byte Coverage):** Every byte of `nlBs[0..nlLen)` is contiguously
   partitioned into ASCII whitespace (` `, `\t`, `\n`, `\r`), `//...\n` line comments,
   `/*...*/` block comments, and non-empty byte spans `(startByte, endByte, kind ≤ 4)`.
2. **Pass 2 (Instance Index Bounds & Port-Binding Equalities):** Every record in `v.insts` has
   in-bounds `(spanIdx, modNameOff, modNameLen ≥ 1)` offsets inside `v.spans` and acyclic
   `parentInst < i`; every record in `v.ports` checks `netToLit[childNet] == netToLit[parentNet]`
   in `ELAG` (implying `env childNet = env parentNet`).
3. **Pass 3 (Cell/Op/Flop/Boundary Records vs. `ELAG`):** Every record in `v.cells` checks
   `instIdx < v.nInsts` and consistency with the referenced `ELAG` primitive op, flop entry, or
   PI/PO index.
4. **Pass 4 (Clock/Reset Hop Consistency & Dead-Net Isolation):** Every record in `v.clkHops`
   satisfies its `BUF`/`INV`/`ICG_GATE` relation in `ELAG`, and no live `ELAG` op, flop, or PO
   reads any net marked dead (`deadFlags[id] = 1`).

**TCB boundary:** `ByteSpanNetlistSat` checks contiguous byte-span partitioning of `nlBs` and
internal self-consistency of `(w, v)` against `ELAG`. It does **not** parse Verilog syntax, verify
cell-type truth tables or port-to-net connectivity in `nlBs`, require every Verilog statement to
have a `VSP1` cell/instance record (an empty-table witness with a single covering span satisfies
`ByteSpanNetlistSat`), or semantically bind `instIdx` to the text inside `v.spans`. The Lean
netlist elaborator (`Parser`, `Hier`, `ClockTrace`, `Elab`, composite sequential wrappers such as
`D-MB-CDN`, `tieUndrivenModOutputs`, and `emitElabAigWitness`) therefore remains in the TCB for
the `nlBs → w : ElabAigWire` translation.

Main theorem (`checkVerilogSpanWire_sound`, `<= std3`, `0` `sorry`, `0` FastInterp/Kissat):
if `checkElabAigWire elagBs = true` and `checkVerilogSpanWire nlBs elagBs witBs = true`, then
`ByteSpanNetlistSat nlBs w vsp env` holds for every `ELAG` reactive valuation `env`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.VerilogSpanNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative

public section

/-! ## 1. `VSP1` v1 Wire Constants, Records & Parser/Encoder -/

/-- Little-endian `"VSP1"` magic (`0x31505356`). -/
@[expose] def vspMagic : Nat := 0x31505356

/-- Wire format version (`1`). -/
@[expose] def vspVersion : Nat := 1

/-- Sentinel `u32` parent index marking a root hierarchy instance. -/
@[expose] def vspRootParent : Nat := 0xFFFFFFFF

/-- Word offsets of the 5 sections inside a `VSP1` v1 buffer (header = `10` words `0..9`). -/
@[expose] def offVspSpan : Nat := 10
@[expose] def offVspInst (nSpans : Nat) : Nat := 10 + 3 * nSpans
@[expose] def offVspPort (nSpans nInsts : Nat) : Nat := offVspInst nSpans + 4 * nInsts
@[expose] def offVspCell (nSpans nInsts nPorts : Nat) : Nat := offVspPort nSpans nInsts + 3 * nPorts
@[expose] def offVspClk (nSpans nInsts nPorts nCells : Nat) : Nat :=
  offVspCell nSpans nInsts nPorts + 6 * nCells
@[expose] def offVspDead (nSpans nInsts nPorts nCells nClkHops : Nat) : Nat :=
  offVspClk nSpans nInsts nPorts nCells + 4 * nClkHops

/-- Total number of `u32` words in a `VSP1` v1 buffer. -/
@[expose] def vspTotalWords (nSpans nInsts nPorts nCells nClkHops nDeadNets : Nat) : Nat :=
  offVspDead nSpans nInsts nPorts nCells nClkHops + nDeadNets

/-- A declared non-whitespace/non-comment Verilog byte span (`kind ≤ 4`). -/
structure VspSpan where
  startByte : Nat
  endByte   : Nat
  kind      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One module or leaf-cell instance anchored to a Verilog span in `nlBs`. -/
structure VspInst where
  spanIdx    : Nat
  modNameOff : Nat
  modNameLen : Nat
  parentInst : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One hierarchical port connection binding `childNet` to `parentNet`. -/
structure VspPortBind where
  instIdx   : Nat
  childNet  : Nat
  parentNet : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One leaf cell / `assign` / DFF / ICG / cut-blackbox record anchored to `ELAG`.
- `cellKind = 0` (`ASSIGN_COPY`): `ELAG.ops[elagIdx]` is `COPY/NOT(outNet, aNet, bNet)`
- `cellKind = 1` (`COMB_OP`): `ELAG.ops[elagIdx]` has `outId = outNet`, `aId = aNet`, `bId = bNet`
- `cellKind = 2` (`DFF_FLOP`): `ELAG.flops[elagIdx]` has `qId = outNet`, `nextId = aNet`
- `cellKind = 3` (`ICG`): `ELAG.ops[elagIdx]` is `AND(outNet, aNet, bNet)` (`Q = CP & (E|TE)`)
- `cellKind = 4` (`BLACKBOX_CUT`): `elagIdx = 0` → `ELAG.piIds[aNet] = outNet`;
  `elagIdx = 1` → `ELAG.poIds[aNet] = outNet`. -/
structure VspCellRec where
  instIdx  : Nat
  cellKind : Nat
  elagIdx  : Nat
  aNet     : Nat
  bNet     : Nat
  outNet   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One clock/reset trace hop (`hopKind = 0` BUF, `1` INV, `2` ICG_GATE via `ELAG.ops[instIdx]`).
-/
structure VspClkHop where
  instIdx : Nat
  hopKind : Nat
  srcNet  : Nat
  dstNet  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Parsed `VSP1` v1 witness record. -/
structure VerilogSpanWire where
  nSpans      : Nat
  nInsts      : Nat
  nPorts      : Nat
  nCells      : Nat
  nClkHops    : Nat
  nDeadNets   : Nat
  elagNumNets : Nat
  elagNOp     : Nat
  spans       : Array VspSpan
  insts       : Array VspInst
  ports       : Array VspPortBind
  cells       : Array VspCellRec
  clkHops     : Array VspClkHop
  deadFlags   : Array Nat
  deriving DecidableEq, Repr, Inhabited

/-- Parse a `VSP1` v1 byte list into `VerilogSpanWire`. -/
def parseVerilogSpanWire (bs : List UInt8) : Option VerilogSpanWire :=
  if bs.length < 40 then none
  else if rdWord bs 0 != vspMagic || rdWord bs 1 != vspVersion then none
  else
    let nSpans      := rdWord bs 2
    let nInsts      := rdWord bs 3
    let nPorts      := rdWord bs 4
    let nCells      := rdWord bs 5
    let nClkHops    := rdWord bs 6
    let nDeadNets   := rdWord bs 7
    let elagNumNets := rdWord bs 8
    let elagNOp     := rdWord bs 9
    if bs.length != 4 * vspTotalWords nSpans nInsts nPorts nCells nClkHops nDeadNets then none
    else
      let oI := offVspInst nSpans
      let oP := offVspPort nSpans nInsts
      let oC := offVspCell nSpans nInsts nPorts
      let oK := offVspClk nSpans nInsts nPorts nCells
      let oD := offVspDead nSpans nInsts nPorts nCells nClkHops
      some
        { nSpans := nSpans, nInsts := nInsts, nPorts := nPorts, nCells := nCells
        , nClkHops := nClkHops, nDeadNets := nDeadNets
        , elagNumNets := elagNumNets, elagNOp := elagNOp
        , spans := Array.ofFn (n := nSpans) fun s =>
            { startByte := rdWord bs (offVspSpan + 3 * s.val)
            , endByte   := rdWord bs (offVspSpan + 3 * s.val + 1)
            , kind      := rdWord bs (offVspSpan + 3 * s.val + 2) }
        , insts := Array.ofFn (n := nInsts) fun i =>
            { spanIdx    := rdWord bs (oI + 4 * i.val)
            , modNameOff := rdWord bs (oI + 4 * i.val + 1)
            , modNameLen := rdWord bs (oI + 4 * i.val + 2)
            , parentInst := rdWord bs (oI + 4 * i.val + 3) }
        , ports := Array.ofFn (n := nPorts) fun p =>
            { instIdx   := rdWord bs (oP + 3 * p.val)
            , childNet  := rdWord bs (oP + 3 * p.val + 1)
            , parentNet := rdWord bs (oP + 3 * p.val + 2) }
        , cells := Array.ofFn (n := nCells) fun c =>
            { instIdx  := rdWord bs (oC + 6 * c.val)
            , cellKind := rdWord bs (oC + 6 * c.val + 1)
            , elagIdx  := rdWord bs (oC + 6 * c.val + 2)
            , aNet     := rdWord bs (oC + 6 * c.val + 3)
            , bNet     := rdWord bs (oC + 6 * c.val + 4)
            , outNet   := rdWord bs (oC + 6 * c.val + 5) }
        , clkHops := Array.ofFn (n := nClkHops) fun h =>
            { instIdx := rdWord bs (oK + 4 * h.val)
            , hopKind := rdWord bs (oK + 4 * h.val + 1)
            , srcNet  := rdWord bs (oK + 4 * h.val + 2)
            , dstNet  := rdWord bs (oK + 4 * h.val + 3) }
        , deadFlags := Array.ofFn (n := nDeadNets) fun d => rdWord bs (oD + d.val) }

/-- Linear-time canonical `VSP1` v1 `ByteArray` encoder (`O(N)`). -/
def fastEncodeVerilogSpanWireBA (v : VerilogSpanWire) : ByteArray := Id.run do
  let totW := vspTotalWords v.nSpans v.nInsts v.nPorts v.nCells v.nClkHops v.nDeadNets
  let mut ba := ByteArray.emptyWithCapacity (4 * totW)
  ba := pushU32LE ba (UInt32.ofNat vspMagic)
  ba := pushU32LE ba (UInt32.ofNat vspVersion)
  ba := pushU32LE ba (UInt32.ofNat v.nSpans)
  ba := pushU32LE ba (UInt32.ofNat v.nInsts)
  ba := pushU32LE ba (UInt32.ofNat v.nPorts)
  ba := pushU32LE ba (UInt32.ofNat v.nCells)
  ba := pushU32LE ba (UInt32.ofNat v.nClkHops)
  ba := pushU32LE ba (UInt32.ofNat v.nDeadNets)
  ba := pushU32LE ba (UInt32.ofNat v.elagNumNets)
  ba := pushU32LE ba (UInt32.ofNat v.elagNOp)
  for s in [0:v.nSpans] do
    let sp := v.spans.getD s default
    ba := pushU32LE ba (UInt32.ofNat sp.startByte)
    ba := pushU32LE ba (UInt32.ofNat sp.endByte)
    ba := pushU32LE ba (UInt32.ofNat sp.kind)
  for i in [0:v.nInsts] do
    let ins := v.insts.getD i default
    ba := pushU32LE ba (UInt32.ofNat ins.spanIdx)
    ba := pushU32LE ba (UInt32.ofNat ins.modNameOff)
    ba := pushU32LE ba (UInt32.ofNat ins.modNameLen)
    ba := pushU32LE ba (UInt32.ofNat ins.parentInst)
  for p in [0:v.nPorts] do
    let pr := v.ports.getD p default
    ba := pushU32LE ba (UInt32.ofNat pr.instIdx)
    ba := pushU32LE ba (UInt32.ofNat pr.childNet)
    ba := pushU32LE ba (UInt32.ofNat pr.parentNet)
  for c in [0:v.nCells] do
    let ce := v.cells.getD c default
    ba := pushU32LE ba (UInt32.ofNat ce.instIdx)
    ba := pushU32LE ba (UInt32.ofNat ce.cellKind)
    ba := pushU32LE ba (UInt32.ofNat ce.elagIdx)
    ba := pushU32LE ba (UInt32.ofNat ce.aNet)
    ba := pushU32LE ba (UInt32.ofNat ce.bNet)
    ba := pushU32LE ba (UInt32.ofNat ce.outNet)
  for h in [0:v.nClkHops] do
    let kh := v.clkHops.getD h default
    ba := pushU32LE ba (UInt32.ofNat kh.instIdx)
    ba := pushU32LE ba (UInt32.ofNat kh.hopKind)
    ba := pushU32LE ba (UInt32.ofNat kh.srcNet)
    ba := pushU32LE ba (UInt32.ofNat kh.dstNet)
  for d in [0:v.nDeadNets] do
    ba := pushU32LE ba (UInt32.ofNat (v.deadFlags.getD d 0))
  return ba

/-! ## 2. Exact 4-Pass Linear Checker (`checkVerilogSpanWire`, Matched 1-to-1 by QBE-IR) -/

/-- Read byte `pos` from `bs` (returning `0` out of bounds). -/
@[expose] def rdByte (bs : List UInt8) (pos : Nat) : Nat :=
  (bs.getD pos 0).toNat

/-- True iff ASCII byte `c` is Verilog whitespace (` `, `\t`, `\n`, `\r`). -/
@[expose] def isVspWs (c : Nat) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 13

/-- Advance past a `// ... \n` line comment starting at `pos` (returning the index after `\n` or
`bs.length`). -/
@[expose] def skipLineCmt (bs : List UInt8) (pos : Nat) : Nat :=
  if pos < bs.length then
    if rdByte bs pos == 10 then pos + 1
    else skipLineCmt bs (pos + 1)
  else bs.length
termination_by bs.length - pos

/-- Advance past a `/* ... */` block comment starting after `/*` at `pos`.
Returns `bs.length + 1` on unterminated block comment (fail-closed!). -/
@[expose] def skipBlockCmt (bs : List UInt8) (pos : Nat) : Nat :=
  if pos + 1 < bs.length then
    if rdByte bs pos == 42 && rdByte bs (pos + 1) == 47 then pos + 2
    else skipBlockCmt bs (pos + 1)
  else bs.length + 1
termination_by bs.length - pos

/-- Advance `pos` across all contiguous whitespace, `//...\n` line comments, and `/*...*/` block
comments in `bs`. Returns `bs.length + 1` on an unterminated block comment. -/
@[expose] def skipWsAndCmts (bs : List UInt8) (pos : Nat) : Nat :=
  if hLt : pos < bs.length then
    let c := rdByte bs pos
    if isVspWs c then
      skipWsAndCmts bs (pos + 1)
    else if c == 47 && pos + 1 < bs.length then
      let c1 := rdByte bs (pos + 1)
      if c1 == 47 then
        let nxt := skipLineCmt bs (pos + 2)
        if _hG : pos < nxt then skipWsAndCmts bs nxt else pos
      else if c1 == 42 then
        let nxt := skipBlockCmt bs (pos + 2)
        if _hT : nxt ≤ bs.length ∧ pos < nxt then skipWsAndCmts bs nxt else bs.length + 1
      else pos
    else pos
  else pos
termination_by bs.length - pos

/-- Inductive characterization of a valid whitespace / comment gap `[p, q)` in `nlBs`. -/
inductive WsCmtGap (nlBs : List UInt8) : Nat → Nat → Prop where
  | refl (p : Nat) : WsCmtGap nlBs p p
  | ws {p q : Nat} (hLt : p < nlBs.length) (hWs : isVspWs (rdByte nlBs p) = true)
      (hRest : WsCmtGap nlBs (p + 1) q) : WsCmtGap nlBs p q
  | lineCmt {p q : Nat} (hLt : p + 1 < nlBs.length)
      (hS0 : rdByte nlBs p = 47) (hS1 : rdByte nlBs (p + 1) = 47)
      (hRest : WsCmtGap nlBs (skipLineCmt nlBs (p + 2)) q) : WsCmtGap nlBs p q
  | blockCmt {p q : Nat} (hLt : p + 1 < nlBs.length)
      (hS0 : rdByte nlBs p = 47) (hS1 : rdByte nlBs (p + 1) = 42)
      (hTerm : skipBlockCmt nlBs (p + 2) ≤ nlBs.length)
      (hRest : WsCmtGap nlBs (skipBlockCmt nlBs (p + 2)) q) : WsCmtGap nlBs p q

/-- Pass 1 loop over spans `0 .. k - 1`: returns the final byte cursor (`≤ nlBs.length`) or
`nlBs.length + 1` on any gap/ordering/bounds error. -/
@[expose] def checkVspSpansFrom (nlBs witBs : List UInt8) (nSpans idx pos : Nat) : Nat :=
  if idx < nSpans then
    let p1 := skipWsAndCmts nlBs pos
    if p1 > nlBs.length then nlBs.length + 1
    else
      let sStart := rdWord witBs (offVspSpan + 3 * idx)
      let sEnd   := rdWord witBs (offVspSpan + 3 * idx + 1)
      let sKind  := rdWord witBs (offVspSpan + 3 * idx + 2)
      if p1 == sStart && sStart < sEnd && sEnd ≤ nlBs.length && sKind ≤ 4 then
        checkVspSpansFrom nlBs witBs nSpans (idx + 1) sEnd
      else nlBs.length + 1
  else
    skipWsAndCmts nlBs pos
termination_by nSpans - idx

/-- Pass 1: contiguous byte coverage of `nlBs[0..nlBs.length)` by `nSpans` spans. -/
@[expose] def checkVspPass1 (nlBs witBs : List UInt8) (nSpans : Nat) : Bool :=
  checkVspSpansFrom nlBs witBs nSpans 0 0 == nlBs.length

/-- Pass 2a: verify every instance `i < nInsts` anchors a non-empty module name inside its Verilog
span and has an acyclic `parentInst` (`vspRootParent` or `< i`). -/
@[expose] def checkVspInstsSection (witBs : List UInt8) (nSpans oInst nInsts : Nat) : Bool :=
  allRange nInsts fun i =>
    let spIdx  := rdWord witBs (oInst + 4 * i)
    let nmOff  := rdWord witBs (oInst + 4 * i + 1)
    let nmLen  := rdWord witBs (oInst + 4 * i + 2)
    let parent := rdWord witBs (oInst + 4 * i + 3)
    if spIdx >= nSpans then false
    else
      let spStart := rdWord witBs (offVspSpan + 3 * spIdx)
      let spEnd   := rdWord witBs (offVspSpan + 3 * spIdx + 1)
      nmLen ≥ 1 && spStart ≤ nmOff && nmOff + nmLen ≤ spEnd &&
      (parent == vspRootParent || parent < i)

/-- Pass 2b: verify every port binding `p < nPorts` has valid `instIdx < nInsts`,
`childNet, parentNet < numNets`, and identical `ELAG` literals
`netToLit[childNet] == netToLit[parentNet]`. -/
@[expose] def checkVspPortsSection (elagBs witBs : List UInt8)
    (nInsts oPort nPorts oElagNet numNets : Nat) : Bool :=
  allRange nPorts fun p =>
    let instIdx   := rdWord witBs (oPort + 3 * p)
    let childNet  := rdWord witBs (oPort + 3 * p + 1)
    let parentNet := rdWord witBs (oPort + 3 * p + 2)
    instIdx < nInsts && childNet < numNets && parentNet < numNets &&
    rdWord elagBs (oElagNet + childNet) == rdWord elagBs (oElagNet + parentNet)

/-- Pass 3: verify every leaf cell / `assign` / DFF / ICG / blackbox record `c < nCells` matches
its `ELAG` op, flop, or cut-blackbox PI/PO entry. -/
@[expose] def checkVspCellsSection (elagBs witBs : List UInt8)
    (nInsts oCell nCells numNets nPi nFlop nPo nOp oElagPi oElagFlop oElagPo oElagOp : Nat) :
    Bool :=
  allRange nCells fun c =>
    let instIdx  := rdWord witBs (oCell + 6 * c)
    let cellKind := rdWord witBs (oCell + 6 * c + 1)
    let elagIdx  := rdWord witBs (oCell + 6 * c + 2)
    let aNet     := rdWord witBs (oCell + 6 * c + 3)
    let bNet     := rdWord witBs (oCell + 6 * c + 4)
    let outNet   := rdWord witBs (oCell + 6 * c + 5)
    if instIdx >= nInsts || outNet >= numNets then false
    else if cellKind == 0 then
      -- ASSIGN_COPY: ELAG.ops[elagIdx] is COPY/NOT(outNet, aNet, bNet)
      elagIdx < nOp && aNet < numNets && bNet ≤ 1 &&
      rdWord elagBs (oElagOp + 4 * elagIdx) == outNet &&
      rdWord elagBs (oElagOp + 4 * elagIdx + 1) == 1 &&
      rdWord elagBs (oElagOp + 4 * elagIdx + 2) == aNet &&
      rdWord elagBs (oElagOp + 4 * elagIdx + 3) == bNet
    else if cellKind == 1 then
      -- COMB_OP: ELAG.ops[elagIdx] has outId=outNet, aId=aNet, bId=bNet
      elagIdx < nOp &&
      rdWord elagBs (oElagOp + 4 * elagIdx) == outNet &&
      rdWord elagBs (oElagOp + 4 * elagIdx + 2) == aNet &&
      rdWord elagBs (oElagOp + 4 * elagIdx + 3) == bNet
    else if cellKind == 2 then
      -- DFF_FLOP: ELAG.flops[elagIdx] has qId=outNet, nextId=aNet
      elagIdx < nFlop && aNet < numNets && bNet < numNets &&
      rdWord elagBs (oElagFlop + 3 * elagIdx) == outNet &&
      rdWord elagBs (oElagFlop + 3 * elagIdx + 1) == aNet
    else if cellKind == 3 then
      -- ICG (CKLNQD): ELAG.ops[elagIdx] is AND(outNet, aNet, bNet)
      elagIdx < nOp && aNet < numNets && bNet < numNets &&
      rdWord elagBs (oElagOp + 4 * elagIdx) == outNet &&
      rdWord elagBs (oElagOp + 4 * elagIdx + 1) == 2 &&
      rdWord elagBs (oElagOp + 4 * elagIdx + 2) == aNet &&
      rdWord elagBs (oElagOp + 4 * elagIdx + 3) == bNet
    else if cellKind == 4 then
      -- BLACKBOX_CUT: elagIdx=0 -> PI, elagIdx=1 -> PO
      if elagIdx == 0 then aNet < nPi && rdWord elagBs (oElagPi + aNet) == outNet
      else if elagIdx == 1 then aNet < nPo && rdWord elagBs (oElagPo + 2 * aNet) == outNet
      else false
    else false

/-- Pass 4a: verify every clock/reset trace hop `h < nClkHops` (`0=BUF`, `1=INV`, `2=ICG_GATE`). -/
@[expose] def checkVspClkHopsSection (elagBs witBs : List UInt8)
    (nInsts oClk nClkHops numNets nOp oElagNet oElagOp : Nat) : Bool :=
  allRange nClkHops fun h =>
    let instIdx := rdWord witBs (oClk + 4 * h)
    let hopKind := rdWord witBs (oClk + 4 * h + 1)
    let srcNet  := rdWord witBs (oClk + 4 * h + 2)
    let dstNet  := rdWord witBs (oClk + 4 * h + 3)
    if srcNet >= numNets || dstNet >= numNets then false
    else if hopKind == 0 then
      instIdx < nInsts &&
      rdWord elagBs (oElagNet + dstNet) == rdWord elagBs (oElagNet + srcNet)
    else if hopKind == 1 then
      instIdx < nInsts &&
      rdWord elagBs (oElagNet + dstNet) == (rdWord elagBs (oElagNet + srcNet) ^^^ 1)
    else if hopKind == 2 then
      instIdx < nOp &&
      rdWord elagBs (oElagOp + 4 * instIdx) == dstNet &&
      rdWord elagBs (oElagOp + 4 * instIdx + 1) == 2 &&
      rdWord elagBs (oElagOp + 4 * instIdx + 2) == srcNet
    else false

/-- Pass 4b: verify `deadFlags[0..numNets)` are `{0, 1}` and NO live `ELAG` op, flop, or PO reads
a dead net (`deadFlags[id] != 0`). -/
@[expose] def checkVspDeadSection (elagBs witBs : List UInt8)
    (oDead numNets nFlop nPo nOp oElagFlop oElagPo oElagOp : Nat) : Bool :=
  allRange numNets (fun id => rdWord witBs (oDead + id) ≤ 1) &&
  allRange nOp (fun k =>
    let outId := rdWord elagBs (oElagOp + 4 * k)
    let tag   := rdWord elagBs (oElagOp + 4 * k + 1)
    let aId   := rdWord elagBs (oElagOp + 4 * k + 2)
    let bId   := rdWord elagBs (oElagOp + 4 * k + 3)
    if outId >= numNets then false
    else if rdWord witBs (oDead + outId) != 0 then true
    else if tag == 0 then true
    else if tag == 1 then aId < numNets && rdWord witBs (oDead + aId) == 0
    else if tag == 2 || tag == 3 then
      aId < numNets && bId < numNets &&
      rdWord witBs (oDead + aId) == 0 && rdWord witBs (oDead + bId) == 0
    else false) &&
  allRange nFlop (fun u =>
    let qId    := rdWord elagBs (oElagFlop + 3 * u)
    let nextId := rdWord elagBs (oElagFlop + 3 * u + 1)
    qId < numNets && nextId < numNets &&
    rdWord witBs (oDead + qId) == 0 && rdWord witBs (oDead + nextId) == 0) &&
  allRange nPo (fun p =>
    let poId := rdWord elagBs (oElagPo + 2 * p)
    poId < numNets && rdWord witBs (oDead + poId) == 0)

/-- Complete `O(N)` 4-pass `VSP1` v1 validator (matched 1-to-1 by QBE-IR `verilog_span_check`). -/
@[expose] def checkVerilogSpanWire (nlBs elagBs witBs : List UInt8) : Bool :=
  if elagBs.length < 32 || witBs.length < 40 then false
  else if rdWord elagBs 0 != elabAigMagic || rdWord elagBs 1 != elabAigVersion then false
  else if rdWord witBs 0 != vspMagic || rdWord witBs 1 != vspVersion then false
  else
    let numNets  := rdWord elagBs 2
    let nPi      := rdWord elagBs 3
    let nFlop    := rdWord elagBs 4
    let nPo      := rdWord elagBs 5
    let nAnd     := rdWord elagBs 6
    let nOp      := rdWord elagBs 7
    let nSpans   := rdWord witBs 2
    let nInsts   := rdWord witBs 3
    let nPorts   := rdWord witBs 4
    let nCells   := rdWord witBs 5
    let nClkHops := rdWord witBs 6
    let nDead    := rdWord witBs 7
    let wNumNets := rdWord witBs 8
    let wNOp     := rdWord witBs 9
    let elagTotW := elabAigTotalWords numNets nPi nFlop nPo nAnd nOp
    let witTotW  := vspTotalWords nSpans nInsts nPorts nCells nClkHops nDead
    if elagBs.length != 4 * elagTotW || nPi + nFlop + 1 + nAnd > elabAigMaxVar then false
    else if witBs.length != 4 * witTotW ||
        nDead != numNets || wNumNets != numNets || wNOp != nOp then false
    else
      let oElagNet  := offNet nAnd
      let oElagPi   := offPi nAnd numNets
      let oElagFlop := offFlop nAnd numNets nPi
      let oElagPo   := offPo nAnd numNets nPi nFlop
      let oElagOp   := offOp nAnd numNets nPi nFlop nPo
      let oInst     := offVspInst nSpans
      let oPort     := offVspPort nSpans nInsts
      let oCell     := offVspCell nSpans nInsts nPorts
      let oClk      := offVspClk nSpans nInsts nPorts nCells
      let oDead     := offVspDead nSpans nInsts nPorts nCells nClkHops
      checkVspPass1 nlBs witBs nSpans &&
      checkVspInstsSection witBs nSpans oInst nInsts &&
      checkVspPortsSection elagBs witBs nInsts oPort nPorts oElagNet numNets &&
      checkVspCellsSection elagBs witBs nInsts oCell nCells numNets nPi nFlop nPo nOp
        oElagPi oElagFlop oElagPo oElagOp &&
      checkVspClkHopsSection elagBs witBs nInsts oClk nClkHops numNets nOp oElagNet oElagOp &&
      checkVspDeadSection elagBs witBs oDead numNets nFlop nPo nOp oElagFlop oElagPo oElagOp

/-! ## 3. Byte-Span & Structural Witness Predicate (`ByteSpanNetlistSat`) & Soundness (`<= std3`) -/

/-- Byte-span and `ELAG` structural consistency predicate over raw bytes `nlBs`, parsed `VSP1`
witness `v`, parsed `ELAG` witness `w`, and any `ELAG` reactive net valuation `env : Nat → Bool`
(`env id = w.toAig.evalLit ρ (w.netToLit[id])`):
1. **Contiguous byte coverage (`spans_contiguous`):** `nlBs[0..nlBs.length)` is partitioned into
   `WsCmtGap` gaps and non-empty `v.spans[0..nSpans)` byte ranges (`kind ≤ 4`).
2. **Instance bounds & port equalities (`insts_valid`, `ports_eq`):** Every record in `v.insts`
   points to an in-bounds non-empty slice of `v.spans` with acyclic `parentInst < i`, and every
   record in `v.ports` satisfies `env childNet = env parentNet`.
3. **Listed cell & clock-hop consistency (`cells_sat`, `clkHops_sat`):** Every listed `VspCellRec`
   and `VspClkHop` has in-bounds indices and agrees with the corresponding `ELAG` op/flop/PI/PO
   under `env`.
4. **Dead-net isolation (`dead_isolated`):** No live `ELAG` op, flop, or PO reads any net with
   `deadFlags[id] ≠ 0`.

**TCB note:** `ByteSpanNetlistSat` does **not** parse Verilog syntax, check cell-type truth tables
or port-to-net connectivity against `nlBs`, or require every statement in `nlBs` to appear in
`v.insts`/`v.cells` (e.g., an empty-table witness with `nInsts = nPorts = nCells = nClkHops = 0`
and one covering span satisfies this predicate). Translating `nlBs → w` therefore remains in the
TCB of the Lean netlist elaborator (`Parser`, `Hier`, `ClockTrace`, `Elab`, composite sequential
wrappers, `tieUndrivenModOutputs`, and `emitElabAigWitness`). -/
structure ByteSpanNetlistSat (nlBs : List UInt8) (w : ElabAigWire) (v : VerilogSpanWire)
    (env : Nat → Bool) : Prop where
  spans_contiguous :
    (∀ s : Fin v.nSpans,
      let sp := v.spans.getD s.val default
      sp.startByte < sp.endByte ∧ sp.endByte ≤ nlBs.length ∧ sp.kind ≤ 4 ∧
      WsCmtGap nlBs
        (if s.val = 0 then 0 else (v.spans.getD (s.val - 1) default).endByte)
        sp.startByte) ∧
    WsCmtGap nlBs
      (if v.nSpans = 0 then 0 else (v.spans.getD (v.nSpans - 1) default).endByte)
      nlBs.length
  insts_valid : ∀ i : Fin v.nInsts,
    let ins := v.insts.getD i.val default
    ins.spanIdx < v.nSpans ∧
    let sp := v.spans.getD ins.spanIdx default
    ins.modNameLen ≥ 1 ∧ sp.startByte ≤ ins.modNameOff ∧
    ins.modNameOff + ins.modNameLen ≤ sp.endByte ∧
    (ins.parentInst = vspRootParent ∨ ins.parentInst < i.val)
  ports_eq : ∀ p : Fin v.nPorts,
    let pr := v.ports.getD p.val default
    pr.instIdx < v.nInsts ∧ pr.childNet < w.numNets ∧ pr.parentNet < w.numNets ∧
    env pr.childNet = env pr.parentNet
  cells_sat : ∀ c : Fin v.nCells,
    let ce := v.cells.getD c.val default
    ce.instIdx < v.nInsts ∧ ce.outNet < w.numNets ∧
    match ce.cellKind with
    | 0 => ce.elagIdx < w.nOp ∧ ce.aNet < w.numNets ∧ ce.bNet ≤ 1 ∧
        env ce.outNet = (env ce.aNet ^^ (ce.bNet != 0))
    | 1 => ce.elagIdx < w.nOp ∧
        let op := w.ops.getD ce.elagIdx default
        op.outId = ce.outNet ∧ op.aId = ce.aNet ∧ op.bId = ce.bNet ∧
        env ce.outNet = op.eval env
    | 2 => ce.elagIdx < w.nFlop ∧ ce.aNet < w.numNets ∧ ce.bNet < w.numNets ∧
        w.flopQIds.getD ce.elagIdx 0 = ce.outNet ∧
        w.flopNextIds.getD ce.elagIdx 0 = ce.aNet
    | 3 => ce.elagIdx < w.nOp ∧ ce.aNet < w.numNets ∧ ce.bNet < w.numNets ∧
        env ce.outNet = (env ce.aNet && env ce.bNet)
    | 4 => (ce.elagIdx = 0 ∧ ce.aNet < w.nPi ∧ w.piIds.getD ce.aNet 0 = ce.outNet) ∨
           (ce.elagIdx = 1 ∧ ce.aNet < w.nPo ∧ w.poIds.getD ce.aNet 0 = ce.outNet)
    | _ => False
  clkHops_sat : ∀ h : Fin v.nClkHops,
    let kh := v.clkHops.getD h.val default
    kh.srcNet < w.numNets ∧ kh.dstNet < w.numNets ∧
    match kh.hopKind with
    | 0 => kh.instIdx < v.nInsts ∧ env kh.dstNet = env kh.srcNet
    | 1 => kh.instIdx < v.nInsts ∧ env kh.dstNet = !(env kh.srcNet)
    | 2 => kh.instIdx < w.nOp ∧
        let op := w.ops.getD kh.instIdx default
        op.outId = kh.dstNet ∧ op.tag = 2 ∧ op.aId = kh.srcNet ∧
        env kh.dstNet = (env kh.srcNet && env op.bId)
    | _ => False
  dead_isolated :
    (∀ k : Fin w.nOp,
      let op := w.ops.getD k.val default
      v.deadFlags.getD op.outId 0 = 0 →
      (op.tag = 1 → v.deadFlags.getD op.aId 0 = 0) ∧
      ((op.tag = 2 ∨ op.tag = 3) →
        v.deadFlags.getD op.aId 0 = 0 ∧ v.deadFlags.getD op.bId 0 = 0)) ∧
    (∀ u : Fin w.nFlop,
      v.deadFlags.getD (w.flopQIds.getD u.val 0) 0 = 0 ∧
      v.deadFlags.getD (w.flopNextIds.getD u.val 0) 0 = 0) ∧
    (∀ p : Fin w.nPo, v.deadFlags.getD (w.poIds.getD p.val 0) 0 = 0)

end

private theorem skipLineCmt_gt (bs : List UInt8) (pos : Nat) (hLt : pos < bs.length) :
    pos < skipLineCmt bs pos ∧ skipLineCmt bs pos ≤ bs.length := by
  unfold skipLineCmt
  rw [ite_eq_left hLt]
  by_cases hnl : (rdByte bs pos == 10) = true
  · rw [ite_eq_left hnl]; omega
  · rw [ite_eq_right hnl]
    by_cases h1 : pos + 1 < bs.length
    · have ih := skipLineCmt_gt bs (pos + 1) h1; omega
    · unfold skipLineCmt; rw [ite_eq_right h1]; omega
termination_by bs.length - pos

private theorem skipWsAndCmts_gap (bs : List UInt8) (pos : Nat)
    (hOk : skipWsAndCmts bs pos ≤ bs.length) :
    WsCmtGap bs pos (skipWsAndCmts bs pos) := by
  unfold skipWsAndCmts at hOk ⊢
  by_cases hLt : pos < bs.length
  · simp only [hLt, ↓reduceDIte] at hOk ⊢
    by_cases hWs : isVspWs (rdByte bs pos) = true
    · simp only [hWs, ↓reduceIte] at hOk ⊢
      exact WsCmtGap.ws hLt hWs (skipWsAndCmts_gap bs (pos + 1) hOk)
    · simp only [Bool.eq_false_iff.mpr hWs, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      by_cases hSl : (rdByte bs pos == 47 && decide (pos + 1 < bs.length)) = true
      · simp only [hSl, ↓reduceIte] at hOk ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSl
        by_cases hS1 : (rdByte bs (pos + 1) == 47) = true
        · simp only [hS1, ↓reduceIte] at hOk ⊢
          have hG : pos < skipLineCmt bs (pos + 2) := by
            by_cases h2 : pos + 2 < bs.length
            · have := skipLineCmt_gt bs (pos + 2) h2; omega
            · unfold skipLineCmt; rw [ite_eq_right h2]; omega
          simp only [hG, ↓reduceDIte] at hOk ⊢
          exact WsCmtGap.lineCmt hSl.2 hSl.1 (beq_iff_eq.mp hS1)
            (skipWsAndCmts_gap bs (skipLineCmt bs (pos + 2)) hOk)
        · simp only [Bool.eq_false_iff.mpr hS1, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          by_cases hB1 : (rdByte bs (pos + 1) == 42) = true
          · simp only [hB1, ↓reduceIte] at hOk ⊢
            by_cases hTerm :
                skipBlockCmt bs (pos + 2) ≤ bs.length ∧ pos < skipBlockCmt bs (pos + 2)
            · simp only [hTerm] at hOk ⊢
              exact WsCmtGap.blockCmt hSl.2 hSl.1 (beq_iff_eq.mp hB1) hTerm.1
                (skipWsAndCmts_gap bs (skipBlockCmt bs (pos + 2)) hOk)
            · simp only [hTerm, ↓reduceDIte] at hOk; omega
          · simp only [Bool.eq_false_iff.mpr hB1, Bool.false_eq_true, ↓reduceIte]
            exact WsCmtGap.refl pos
      · simp only [Bool.eq_false_iff.mpr hSl, Bool.false_eq_true, ↓reduceIte]
        exact WsCmtGap.refl pos
  · simp only [hLt, ↓reduceDIte]; exact WsCmtGap.refl pos
termination_by bs.length - pos

private theorem checkVspSpansFrom_sound (nlBs witBs : List UInt8) (nSpans idx pos : Nat)
    (_hPosLe : pos ≤ nlBs.length) (hIdxLe : idx ≤ nSpans)
    (hEq : checkVspSpansFrom nlBs witBs nSpans idx pos = nlBs.length) :
    (∀ s, idx ≤ s → s < nSpans →
      let sStart := rdWord witBs (offVspSpan + 3 * s)
      let sEnd   := rdWord witBs (offVspSpan + 3 * s + 1)
      let sKind  := rdWord witBs (offVspSpan + 3 * s + 2)
      sStart < sEnd ∧ sEnd ≤ nlBs.length ∧ sKind ≤ 4 ∧
      WsCmtGap nlBs (if s = idx then pos else rdWord witBs (offVspSpan + 3 * (s - 1) + 1))
        sStart) ∧
    WsCmtGap nlBs
      (if idx = nSpans then pos else rdWord witBs (offVspSpan + 3 * (nSpans - 1) + 1))
      nlBs.length := by
  unfold checkVspSpansFrom at hEq
  by_cases hLt : idx < nSpans
  · rw [ite_eq_left hLt] at hEq
    by_cases hBad : skipWsAndCmts nlBs pos > nlBs.length
    · rw [ite_eq_left hBad] at hEq; omega
    · rw [ite_eq_right hBad] at hEq
      have hP1Le : skipWsAndCmts nlBs pos ≤ nlBs.length := by omega
      have hGap := skipWsAndCmts_gap nlBs pos hP1Le
      let sStart := rdWord witBs (offVspSpan + 3 * idx)
      let sEnd   := rdWord witBs (offVspSpan + 3 * idx + 1)
      let sKind  := rdWord witBs (offVspSpan + 3 * idx + 2)
      by_cases hC :
          (skipWsAndCmts nlBs pos == sStart && decide (sStart < sEnd) &&
           decide (sEnd ≤ nlBs.length) && decide (sKind ≤ 4)) = true
      · rw [ite_eq_left hC] at hEq
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        obtain ⟨⟨⟨hP1Eq, hSLt⟩, hEndLe⟩, hKLe⟩ := hC
        have hRec := checkVspSpansFrom_sound nlBs witBs nSpans (idx + 1) sEnd hEndLe (by omega) hEq
        refine ⟨fun s hGe hSLtN => ?_, ?_⟩
        · by_cases he : s = idx
          · subst he
            simp only [↓reduceIte]
            have hP1Eq' : skipWsAndCmts nlBs pos = rdWord witBs (offVspSpan + 3 * s) := hP1Eq
            refine ⟨hSLt, hEndLe, hKLe, ?_⟩; rwa [← hP1Eq']
          · have hGt : idx + 1 ≤ s := by omega
            have hs := hRec.1 s hGt hSLtN
            simp only [he, ↓reduceIte]
            by_cases he1 : s = idx + 1
            · subst he1
              simp only [↓reduceIte, Nat.add_sub_cancel] at hs ⊢
              exact hs
            · simp only [he1, ↓reduceIte] at hs; exact hs
        · have hNe : idx ≠ nSpans := by omega
          simp only [hNe, ↓reduceIte]
          by_cases hLast : idx + 1 = nSpans
          · have hRecT := hRec.2
            simp only [hLast, ↓reduceIte] at hRecT
            rw [show nSpans - 1 = idx by omega]; exact hRecT
          · have hRecT := hRec.2
            simp only [hLast, ↓reduceIte] at hRecT; exact hRecT
      · rw [ite_eq_right hC] at hEq; omega
  · rw [ite_eq_right hLt] at hEq
    have hEqIdx : idx = nSpans := by omega
    refine ⟨fun s h1 h2 => by omega, ?_⟩
    simp only [hEqIdx, ↓reduceIte]
    have hGap := skipWsAndCmts_gap nlBs pos (by omega)
    rwa [hEq] at hGap
termination_by nSpans - idx

private theorem u32_ext {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem vsp_pass3_cell_sound
    {elagBs witBs : List UInt8} {w : ElabAigWire} {v : VerilogSpanWire}
    {oC oElagPi oElagFlop oElagPo oElagOp : Nat} (env : Nat → Bool)
    (hCeGet : ∀ c, c < v.nCells → v.cells.getD c default =
      { instIdx  := rdWord witBs (oC + 6 * c)
      , cellKind := rdWord witBs (oC + 6 * c + 1)
      , elagIdx  := rdWord witBs (oC + 6 * c + 2)
      , aNet     := rdWord witBs (oC + 6 * c + 3)
      , bNet     := rdWord witBs (oC + 6 * c + 4)
      , outNet   := rdWord witBs (oC + 6 * c + 5) })
    (hOpGet : ∀ k, k < w.nOp → w.ops.getD k default =
      { outId := rdWord elagBs (oElagOp + 4 * k), tag := rdWord elagBs (oElagOp + 4 * k + 1)
      , aId := rdWord elagBs (oElagOp + 4 * k + 2), bId := rdWord elagBs (oElagOp + 4 * k + 3) })
    (hPiGet : ∀ i, i < w.nPi → w.piIds.getD i 0 = rdWord elagBs (oElagPi + i))
    (hPoGet : ∀ p, p < w.nPo → w.poIds.getD p 0 = rdWord elagBs (oElagPo + 2 * p))
    (hFlQGet : ∀ u, u < w.nFlop → w.flopQIds.getD u 0 = rdWord elagBs (oElagFlop + 3 * u))
    (hFlNGet : ∀ u, u < w.nFlop → w.flopNextIds.getD u 0 = rdWord elagBs (oElagFlop + 3 * u + 1))
    (hOpEval : ∀ k : Fin w.nOp,
      env (w.ops.getD k.val default).outId = (w.ops.getD k.val default).eval env)
    (hP3 : checkVspCellsSection elagBs witBs v.nInsts oC v.nCells
      w.numNets w.nPi w.nFlop w.nPo w.nOp oElagPi oElagFlop oElagPo oElagOp = true)
    (c : Fin v.nCells) :
    let ce := v.cells.getD c.val default
    ce.instIdx < v.nInsts ∧ ce.outNet < w.numNets ∧
    match ce.cellKind with
    | 0 => ce.elagIdx < w.nOp ∧ ce.aNet < w.numNets ∧ ce.bNet ≤ 1 ∧
        env ce.outNet = (env ce.aNet ^^ (ce.bNet != 0))
    | 1 => ce.elagIdx < w.nOp ∧
        let op := w.ops.getD ce.elagIdx default
        op.outId = ce.outNet ∧ op.aId = ce.aNet ∧ op.bId = ce.bNet ∧
        env ce.outNet = op.eval env
    | 2 => ce.elagIdx < w.nFlop ∧ ce.aNet < w.numNets ∧ ce.bNet < w.numNets ∧
        w.flopQIds.getD ce.elagIdx 0 = ce.outNet ∧
        w.flopNextIds.getD ce.elagIdx 0 = ce.aNet
    | 3 => ce.elagIdx < w.nOp ∧ ce.aNet < w.numNets ∧ ce.bNet < w.numNets ∧
        env ce.outNet = (env ce.aNet && env ce.bNet)
    | 4 => (ce.elagIdx = 0 ∧ ce.aNet < w.nPi ∧ w.piIds.getD ce.aNet 0 = ce.outNet) ∨
           (ce.elagIdx = 1 ∧ ce.aNet < w.nPo ∧ w.poIds.getD ce.aNet 0 = ce.outNet)
    | _ => False := by
  have hC := allRange_iff.mp hP3 c.val c.isLt
  dsimp only; rw [hCeGet c.val c.isLt]; dsimp only
  generalize rdWord witBs (oC + 6 * c.val) = inst at hC ⊢
  generalize rdWord witBs (oC + 6 * c.val + 1) = kind at hC ⊢
  generalize rdWord witBs (oC + 6 * c.val + 2) = eIdx at hC ⊢
  generalize rdWord witBs (oC + 6 * c.val + 3) = aNet at hC ⊢
  generalize rdWord witBs (oC + 6 * c.val + 4) = bNet at hC ⊢
  generalize rdWord witBs (oC + 6 * c.val + 5) = outNet at hC ⊢
  have hInB : ¬ (decide (inst ≥ v.nInsts) || decide (outNet ≥ w.numNets)) = true := by
    intro hBad; rw [ite_eq_left hBad] at hC; cases hC
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hInB
  have hInstLt : inst < v.nInsts :=
    Classical.byContradiction fun hge => hInB (Or.inl (by omega))
  have hOutLt : outNet < w.numNets :=
    Classical.byContradiction fun hge => hInB (Or.inr (by omega))
  refine ⟨hInstLt, hOutLt, ?_⟩
  rw [ite_eq_right (by simp [Nat.not_le.mpr hInstLt, Nat.not_le.mpr hOutLt])] at hC
  match kind with
  | 0 =>
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
    obtain ⟨⟨⟨⟨⟨⟨hIdxLt, hALt⟩, hBLe⟩, hOutEq⟩, hTagEq⟩, hAEq⟩, hBEq⟩ := hC
    have hEv := hOpEval ⟨eIdx, hIdxLt⟩
    rw [hOpGet eIdx hIdxLt] at hEv
    simp only [ElabPrimOp.eval, hOutEq, hTagEq, hAEq, hBEq] at hEv
    exact ⟨hIdxLt, hALt, hBLe, hEv⟩
  | 1 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hC
    obtain ⟨⟨⟨hIdxLt, hOutEq⟩, hAEq⟩, hBEq⟩ := hC
    have hEv := hOpEval ⟨eIdx, hIdxLt⟩
    rw [hOpGet eIdx hIdxLt] at hEv ⊢
    exact ⟨hIdxLt, hOutEq, hAEq, hBEq, hOutEq ▸ hEv⟩
  | 2 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hC
    obtain ⟨⟨⟨⟨hIdxLt, hALt⟩, hBLt⟩, hQEq⟩, hNEq⟩ := hC
    exact ⟨hIdxLt, hALt, hBLt, (hFlQGet eIdx hIdxLt).trans hQEq, (hFlNGet eIdx hIdxLt).trans hNEq⟩
  | 3 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hC
    obtain ⟨⟨⟨⟨⟨⟨hIdxLt, hALt⟩, hBLt⟩, hOutEq⟩, hTagEq⟩, hAEq⟩, hBEq⟩ := hC
    have hEv := hOpEval ⟨eIdx, hIdxLt⟩
    rw [hOpGet eIdx hIdxLt] at hEv
    simp only [ElabPrimOp.eval, hOutEq, hTagEq, hAEq, hBEq] at hEv
    exact ⟨hIdxLt, hALt, hBLt, hEv⟩
  | 4 =>
    simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte] at hC
    by_cases hE0 : eIdx = 0
    · simp only [hE0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
      exact Or.inl ⟨hE0, hC.1, (hPiGet aNet hC.1).trans hC.2⟩
    · simp only [hE0, ↓reduceIte] at hC
      by_cases hE1 : eIdx = 1
      · simp only [hE1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
        exact Or.inr ⟨hE1, hC.1, (hPoGet aNet hC.1).trans hC.2⟩
      · simp [hE1] at hC
  | k + 5 => simp at hC

private theorem vsp_pass4_clk_sound
    {elagBs witBs : List UInt8} {w : ElabAigWire} {v : VerilogSpanWire}
    {oK oElagNet oElagOp : Nat} (ρ : Nat → Bool)
    (hNetGet : ∀ id, id < w.numNets →
      w.netToLit.getD id 0 = rd32At elagBs (4 * (oElagNet + id)))
    (hKhGet : ∀ h, h < v.nClkHops → v.clkHops.getD h default =
      { instIdx := rdWord witBs (oK + 4 * h)
      , hopKind := rdWord witBs (oK + 4 * h + 1)
      , srcNet  := rdWord witBs (oK + 4 * h + 2)
      , dstNet  := rdWord witBs (oK + 4 * h + 3) })
    (hOpGet : ∀ k, k < w.nOp → w.ops.getD k default =
      { outId := rdWord elagBs (oElagOp + 4 * k), tag := rdWord elagBs (oElagOp + 4 * k + 1)
      , aId := rdWord elagBs (oElagOp + 4 * k + 2), bId := rdWord elagBs (oElagOp + 4 * k + 3) })
    (hOpEval : ∀ k : Fin w.nOp,
      let env : Nat → Bool := fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)
      env (w.ops.getD k.val default).outId = (w.ops.getD k.val default).eval env)
    (hP4a : checkVspClkHopsSection elagBs witBs v.nInsts oK v.nClkHops
      w.numNets w.nOp oElagNet oElagOp = true)
    (h : Fin v.nClkHops) :
    let env : Nat → Bool := fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)
    let kh := v.clkHops.getD h.val default
    kh.srcNet < w.numNets ∧ kh.dstNet < w.numNets ∧
    match kh.hopKind with
    | 0 => kh.instIdx < v.nInsts ∧ env kh.dstNet = env kh.srcNet
    | 1 => kh.instIdx < v.nInsts ∧ env kh.dstNet = !(env kh.srcNet)
    | 2 => kh.instIdx < w.nOp ∧
        let op := w.ops.getD kh.instIdx default
        op.outId = kh.dstNet ∧ op.tag = 2 ∧ op.aId = kh.srcNet ∧
        env kh.dstNet = (env kh.srcNet && env op.bId)
    | _ => False := by
  have hK := allRange_iff.mp hP4a h.val h.isLt
  dsimp only; rw [hKhGet h.val h.isLt]; dsimp only
  generalize rdWord witBs (oK + 4 * h.val) = inst at hK ⊢
  generalize rdWord witBs (oK + 4 * h.val + 1) = hKind at hK ⊢
  generalize rdWord witBs (oK + 4 * h.val + 2) = src at hK ⊢
  generalize rdWord witBs (oK + 4 * h.val + 3) = dst at hK ⊢
  have hInB : ¬ (decide (src ≥ w.numNets) || decide (dst ≥ w.numNets)) = true := by
    intro hBad; rw [ite_eq_left hBad] at hK; cases hK
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hInB
  have hSrcLt : src < w.numNets :=
    Classical.byContradiction fun hge => hInB (Or.inl (by omega))
  have hDstLt : dst < w.numNets :=
    Classical.byContradiction fun hge => hInB (Or.inr (by omega))
  refine ⟨hSrcLt, hDstLt, ?_⟩
  rw [ite_eq_right (by simp [Nat.not_le.mpr hSrcLt, Nat.not_le.mpr hDstLt])] at hK
  match hKind with
  | 0 =>
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hK
    refine ⟨hK.1, ?_⟩
    rw [hNetGet dst hDstLt, hNetGet src hSrcLt]; congr 1; exact u32_ext hK.2
  | 1 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hK
    refine ⟨hK.1, ?_⟩
    rw [hNetGet dst hDstLt, hNetGet src hSrcLt]
    have hXorU : rd32At elagBs (4 * (oElagNet + dst)) =
        rd32At elagBs (4 * (oElagNet + src)) ^^^ 1 := by
      apply u32_ext; rw [UInt32.toNat_xor]; exact hK.2
    rw [hXorU, Aig.evalLit_xor_one]
  | 2 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hK
    obtain ⟨⟨⟨hIdxLt, hOutEq⟩, hTagEq⟩, hAEq⟩ := hK
    have hEv := hOpEval ⟨inst, hIdxLt⟩
    rw [hOpGet inst hIdxLt] at hEv ⊢
    simp only [ElabPrimOp.eval, hOutEq, hTagEq, hAEq] at hEv
    exact ⟨hIdxLt, hOutEq, hTagEq, hAEq, hEv⟩
  | k + 3 => simp at hK

public section

/-- **End-to-End `VerilogSpanNative` Soundness Theorem (`<= std3`):**
Whenever `checkElabAigWire elagBs = true` and `checkVerilogSpanWire nlBs elagBs witBs = true`,
`parseElabAigWire elagBs = some w` and `parseVerilogSpanWire witBs = some v` succeed, and for EVERY
input/state assignment `(inp, st)` the `ELAG` reactive net valuation `env` satisfies the byte-span
and `ELAG` structural consistency predicate `ByteSpanNetlistSat nlBs w v env` (see the TCB note on
`ByteSpanNetlistSat`). -/
theorem checkVerilogSpanWire_sound {nlBs elagBs witBs : List UInt8}
    (hElab : checkElabAigWire elagBs = true)
    (hVsp : checkVerilogSpanWire nlBs elagBs witBs = true) :
    ∃ (w : ElabAigWire) (v : VerilogSpanWire),
      parseElabAigWire elagBs = some w ∧
      parseVerilogSpanWire witBs = some v ∧
      w.toAig.Wf ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        let env : Nat → Bool := fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)
        ByteSpanNetlistSat nlBs w v env := by
  obtain ⟨w, hElabParse, hAigWf, hElabSem⟩ := checkElabAigWire_sound hElab
  unfold checkVerilogSpanWire at hVsp
  by_cases hc0 : (decide (elagBs.length < 32) || decide (witBs.length < 40)) = true
  · rw [ite_eq_left hc0] at hVsp; cases hVsp
  rw [ite_eq_right hc0] at hVsp
  by_cases hc1 : (rdWord elagBs 0 != elabAigMagic || rdWord elagBs 1 != elabAigVersion) = true
  · rw [ite_eq_left hc1] at hVsp; cases hVsp
  rw [ite_eq_right hc1] at hVsp
  by_cases hc2 : (rdWord witBs 0 != vspMagic || rdWord witBs 1 != vspVersion) = true
  · rw [ite_eq_left hc2] at hVsp; cases hVsp
  rw [ite_eq_right hc2] at hVsp; dsimp only at hVsp
  by_cases hc3 :
      (elagBs.length != 4 * elabAigTotalWords (rdWord elagBs 2) (rdWord elagBs 3)
          (rdWord elagBs 4) (rdWord elagBs 5) (rdWord elagBs 6) (rdWord elagBs 7) ||
       decide (rdWord elagBs 3 + rdWord elagBs 4 + 1 + rdWord elagBs 6 > elabAigMaxVar)) = true
  · rw [ite_eq_left hc3] at hVsp; cases hVsp
  rw [ite_eq_right hc3] at hVsp
  by_cases hc4 :
      (witBs.length != 4 * vspTotalWords (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
          (rdWord witBs 5) (rdWord witBs 6) (rdWord witBs 7) ||
       rdWord witBs 7 != rdWord elagBs 2 ||
       rdWord witBs 8 != rdWord elagBs 2 ||
       rdWord witBs 9 != rdWord elagBs 7) = true
  · rw [ite_eq_left hc4] at hVsp; cases hVsp
  rw [ite_eq_right hc4] at hVsp
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hc0 hc4
  have hWitGe40 : ¬ (witBs.length < 40) := fun h => hc0 (Or.inr h)
  have hWitLenEq : witBs.length = 4 * vspTotalWords (rdWord witBs 2) (rdWord witBs 3)
      (rdWord witBs 4) (rdWord witBs 5) (rdWord witBs 6) (rdWord witBs 7) :=
    Classical.byContradiction fun hne => hc4 (Or.inl (Or.inl (Or.inl hne)))
  have hDeadEq : rdWord witBs 7 = rdWord elagBs 2 :=
    Classical.byContradiction fun hne => hc4 (Or.inl (Or.inl (Or.inr hne)))
  have hParseV : ∃ v, parseVerilogSpanWire witBs = some v := by
    unfold parseVerilogSpanWire
    rw [ite_eq_right hWitGe40, ite_eq_right hc2]; dsimp only
    rw [ite_eq_right (by simp [hWitLenEq])]; exact ⟨_, rfl⟩
  obtain ⟨v, hVParse⟩ := hParseV
  have hWDef : w =
      { numNets := rdWord elagBs 2, nPi := rdWord elagBs 3, nFlop := rdWord elagBs 4
      , nPo := rdWord elagBs 5, nAnd := rdWord elagBs 6, nOp := rdWord elagBs 7
      , ands := Array.ofFn (n := rdWord elagBs 6) fun k =>
          (rd32At elagBs (4 * (offAnds + 2 * k.val)),
           rd32At elagBs (4 * (offAnds + 2 * k.val + 1)))
      , netToLit := Array.ofFn (n := rdWord elagBs 2) fun id =>
          rd32At elagBs (4 * (offNet (rdWord elagBs 6) + id.val))
      , piIds := Array.ofFn (n := rdWord elagBs 3) fun i =>
          rdWord elagBs (offPi (rdWord elagBs 6) (rdWord elagBs 2) + i.val)
      , flopQIds := Array.ofFn (n := rdWord elagBs 4) fun j =>
          rdWord elagBs (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) + 3 * j.val)
      , flopNextIds := Array.ofFn (n := rdWord elagBs 4) fun j =>
          rdWord elagBs
            (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) + 3 * j.val + 1)
      , flopNextLits := Array.ofFn (n := rdWord elagBs 4) fun j =>
          rd32At elagBs
            (4 * (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) + 3 * j.val + 2))
      , poIds := Array.ofFn (n := rdWord elagBs 5) fun k =>
          rdWord elagBs
            (offPo (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4) +
              2 * k.val)
      , poLits := Array.ofFn (n := rdWord elagBs 5) fun k =>
          rd32At elagBs
            (4 * (offPo (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4) +
              2 * k.val + 1))
      , ops := Array.ofFn (n := rdWord elagBs 7) fun k =>
          let oOp := offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3)
            (rdWord elagBs 4) (rdWord elagBs 5)
          { outId := rdWord elagBs (oOp + 4 * k.val)
          , tag := rdWord elagBs (oOp + 4 * k.val + 1)
          , aId := rdWord elagBs (oOp + 4 * k.val + 2)
          , bId := rdWord elagBs (oOp + 4 * k.val + 3) } } := by
    unfold parseElabAigWire at hElabParse
    rw [ite_eq_right (fun h => hc0 (Or.inl h)), ite_eq_right hc1] at hElabParse
    dsimp only at hElabParse; rw [ite_eq_right hc3] at hElabParse
    exact (Option.some.inj hElabParse).symm
  have hVDef : v =
      { nSpans := rdWord witBs 2, nInsts := rdWord witBs 3, nPorts := rdWord witBs 4
      , nCells := rdWord witBs 5, nClkHops := rdWord witBs 6, nDeadNets := rdWord witBs 7
      , elagNumNets := rdWord witBs 8, elagNOp := rdWord witBs 9
      , spans := Array.ofFn (n := rdWord witBs 2) fun s =>
          { startByte := rdWord witBs (offVspSpan + 3 * s.val)
          , endByte := rdWord witBs (offVspSpan + 3 * s.val + 1)
          , kind := rdWord witBs (offVspSpan + 3 * s.val + 2) }
      , insts := Array.ofFn (n := rdWord witBs 3) fun i =>
          let oI := offVspInst (rdWord witBs 2)
          { spanIdx := rdWord witBs (oI + 4 * i.val)
          , modNameOff := rdWord witBs (oI + 4 * i.val + 1)
          , modNameLen := rdWord witBs (oI + 4 * i.val + 2)
          , parentInst := rdWord witBs (oI + 4 * i.val + 3) }
      , ports := Array.ofFn (n := rdWord witBs 4) fun p =>
          let oP := offVspPort (rdWord witBs 2) (rdWord witBs 3)
          { instIdx := rdWord witBs (oP + 3 * p.val)
          , childNet := rdWord witBs (oP + 3 * p.val + 1)
          , parentNet := rdWord witBs (oP + 3 * p.val + 2) }
      , cells := Array.ofFn (n := rdWord witBs 5) fun c =>
          let oC := offVspCell (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
          { instIdx := rdWord witBs (oC + 6 * c.val)
          , cellKind := rdWord witBs (oC + 6 * c.val + 1)
          , elagIdx := rdWord witBs (oC + 6 * c.val + 2)
          , aNet := rdWord witBs (oC + 6 * c.val + 3)
          , bNet := rdWord witBs (oC + 6 * c.val + 4)
          , outNet := rdWord witBs (oC + 6 * c.val + 5) }
      , clkHops := Array.ofFn (n := rdWord witBs 6) fun h =>
          let oK := offVspClk (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) (rdWord witBs 5)
          { instIdx := rdWord witBs (oK + 4 * h.val)
          , hopKind := rdWord witBs (oK + 4 * h.val + 1)
          , srcNet := rdWord witBs (oK + 4 * h.val + 2)
          , dstNet := rdWord witBs (oK + 4 * h.val + 3) }
      , deadFlags := Array.ofFn (n := rdWord witBs 7) fun d =>
          rdWord witBs (offVspDead (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
            (rdWord witBs 5) (rdWord witBs 6) + d.val) } := by
    unfold parseVerilogSpanWire at hVParse
    rw [ite_eq_right hWitGe40, ite_eq_right hc2] at hVParse; dsimp only at hVParse
    rw [ite_eq_right (by simp [hWitLenEq])] at hVParse
    exact (Option.some.inj hVParse).symm
  refine ⟨w, v, hElabParse, hVParse, hAigWf, fun inp st => ?_⟩
  simp only [Bool.and_eq_true] at hVsp
  obtain ⟨⟨⟨⟨⟨hP1, hP2a⟩, hP2b⟩, hP3⟩, hP4a⟩, hP4b⟩ := hVsp
  obtain ⟨_, _, hOpsSat, _, _⟩ := hElabSem inp st
  have hWNets : w.numNets = rdWord elagBs 2 := by rw [hWDef]
  have hWPi   : w.nPi     = rdWord elagBs 3 := by rw [hWDef]
  have hWFlop : w.nFlop   = rdWord elagBs 4 := by rw [hWDef]
  have hWPo   : w.nPo     = rdWord elagBs 5 := by rw [hWDef]
  have hWAnd  : w.nAnd    = rdWord elagBs 6 := by rw [hWDef]
  have hWOp   : w.nOp     = rdWord elagBs 7 := by rw [hWDef]
  have hVSpans : v.nSpans   = rdWord witBs 2 := by rw [hVDef]
  have hVInsts : v.nInsts   = rdWord witBs 3 := by rw [hVDef]
  have hVPorts : v.nPorts   = rdWord witBs 4 := by rw [hVDef]
  have hVCells : v.nCells   = rdWord witBs 5 := by rw [hVDef]
  have hVClk   : v.nClkHops = rdWord witBs 6 := by rw [hVDef]
  have hNetGet : ∀ id, id < w.numNets →
      w.netToLit.getD id 0 = rd32At elagBs (4 * (offNet (rdWord elagBs 6) + id)) := by
    intro id hid; rw [hWNets] at hid; rw [hWDef]; simp [Array.getD, hid]
  have hDeadGet : ∀ id, id < w.numNets → v.deadFlags.getD id 0 =
      rdWord witBs (offVspDead (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
        (rdWord witBs 5) (rdWord witBs 6) + id) := by
    intro id hid; have h1 : id < rdWord witBs 7 := by rw [hDeadEq, ← hWNets]; exact hid
    rw [hVDef]; simp [Array.getD, h1]
  have hSpanGet : ∀ s, s < v.nSpans → v.spans.getD s default =
      { startByte := rdWord witBs (offVspSpan + 3 * s)
      , endByte := rdWord witBs (offVspSpan + 3 * s + 1)
      , kind := rdWord witBs (offVspSpan + 3 * s + 2) } := by
    intro s hs; rw [hVSpans] at hs; rw [hVDef]; simp [Array.getD, hs]
  have hInstGet : ∀ i, i < v.nInsts → v.insts.getD i default =
      let oI := offVspInst (rdWord witBs 2)
      { spanIdx := rdWord witBs (oI + 4 * i), modNameOff := rdWord witBs (oI + 4 * i + 1)
      , modNameLen := rdWord witBs (oI + 4 * i + 2)
      , parentInst := rdWord witBs (oI + 4 * i + 3) } := by
    intro i hi; rw [hVInsts] at hi; rw [hVDef]; simp [Array.getD, hi]
  have hPortGet : ∀ p, p < v.nPorts → v.ports.getD p default =
      let oP := offVspPort (rdWord witBs 2) (rdWord witBs 3)
      { instIdx := rdWord witBs (oP + 3 * p)
      , childNet := rdWord witBs (oP + 3 * p + 1)
      , parentNet := rdWord witBs (oP + 3 * p + 2) } := by
    intro p hp; rw [hVPorts] at hp; rw [hVDef]; simp [Array.getD, hp]
  have hCellGet : ∀ c, c < v.nCells → v.cells.getD c default =
      let oC := offVspCell (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
      { instIdx := rdWord witBs (oC + 6 * c), cellKind := rdWord witBs (oC + 6 * c + 1)
      , elagIdx := rdWord witBs (oC + 6 * c + 2), aNet := rdWord witBs (oC + 6 * c + 3)
      , bNet := rdWord witBs (oC + 6 * c + 4), outNet := rdWord witBs (oC + 6 * c + 5) } := by
    intro c hc; rw [hVCells] at hc; rw [hVDef]; simp [Array.getD, hc]
  have hClkGet : ∀ h, h < v.nClkHops → v.clkHops.getD h default =
      let oK := offVspClk (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) (rdWord witBs 5)
      { instIdx := rdWord witBs (oK + 4 * h), hopKind := rdWord witBs (oK + 4 * h + 1)
      , srcNet := rdWord witBs (oK + 4 * h + 2), dstNet := rdWord witBs (oK + 4 * h + 3) } := by
    intro h hh; rw [hVClk] at hh; rw [hVDef]; simp [Array.getD, hh]
  have hOpGet : ∀ k, k < w.nOp → w.ops.getD k default =
      let oOp := offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3)
        (rdWord elagBs 4) (rdWord elagBs 5)
      { outId := rdWord elagBs (oOp + 4 * k), tag := rdWord elagBs (oOp + 4 * k + 1)
      , aId := rdWord elagBs (oOp + 4 * k + 2), bId := rdWord elagBs (oOp + 4 * k + 3) } := by
    intro k hk; rw [hWOp] at hk; rw [hWDef]; simp [Array.getD, hk]
  have hPiGet : ∀ i, i < w.nPi → w.piIds.getD i 0 =
      rdWord elagBs (offPi (rdWord elagBs 6) (rdWord elagBs 2) + i) := by
    intro i hi; rw [hWPi] at hi; rw [hWDef]; simp [Array.getD, hi]
  have hPoGet : ∀ p, p < w.nPo → w.poIds.getD p 0 =
      rdWord elagBs (offPo (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3)
        (rdWord elagBs 4) + 2 * p) := by
    intro p hp; rw [hWPo] at hp; rw [hWDef]; simp [Array.getD, hp]
  have hFlQGet : ∀ u, u < w.nFlop → w.flopQIds.getD u 0 =
      rdWord elagBs (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) + 3 * u) := by
    intro u hu; rw [hWFlop] at hu; rw [hWDef]; simp [Array.getD, hu]
  have hFlNGet : ∀ u, u < w.nFlop → w.flopNextIds.getD u 0 =
      rdWord elagBs (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3)
        + 3 * u + 1) := by
    intro u hu; rw [hWFlop] at hu; rw [hWDef]; simp [Array.getD, hu]
  have hOpsSz : w.ops.size = w.nOp := by rw [hWDef]; simp
  have hOpEval : ∀ k : Fin w.nOp,
      let env : Nat → Bool := fun id =>
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.netToLit.getD id 0)
      env (w.ops.getD k.val default).outId = (w.ops.getD k.val default).eval env := by
    intro k
    have hSz : k.val < w.ops.size := by rw [hOpsSz]; exact k.isLt
    have hMem : w.ops.getD k.val default ∈ w.ops.toList := by
      simp only [Array.getD, hSz, ↓reduceDIte]; exact Array.getElem_mem_toList hSz
    exact hOpsSat _ hMem
  have hSpansOk := checkVspSpansFrom_sound nlBs witBs (rdWord witBs 2) 0 0
    (Nat.zero_le _) (Nat.zero_le _) (beq_iff_eq.mp hP1)
  unfold checkVspDeadSection at hP4b; simp only [Bool.and_eq_true] at hP4b
  have hP3' : checkVspCellsSection elagBs witBs v.nInsts
      (offVspCell (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)) v.nCells
      w.numNets w.nPi w.nFlop w.nPo w.nOp
      (offPi (rdWord elagBs 6) (rdWord elagBs 2))
      (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3))
      (offPo (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4))
      (offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4)
        (rdWord elagBs 5)) = true := by
    rwa [hVInsts, hVCells, hWNets, hWPi, hWFlop, hWPo, hWOp]
  have hP4a' : checkVspClkHopsSection elagBs witBs v.nInsts
      (offVspClk (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) (rdWord witBs 5)) v.nClkHops
      w.numNets w.nOp (offNet (rdWord elagBs 6))
      (offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4)
        (rdWord elagBs 5)) = true := by
    rwa [hVInsts, hVClk, hWNets, hWOp]
  refine
    { spans_contiguous := ⟨fun s => ?_, ?_⟩
    , insts_valid := fun i => ?_
    , ports_eq := fun p => ?_
    , cells_sat := vsp_pass3_cell_sound
        (fun id => w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.netToLit.getD id 0))
        hCellGet hOpGet hPiGet hPoGet hFlQGet hFlNGet hOpEval hP3'
    , clkHops_sat := vsp_pass4_clk_sound (encodeEnvRaw w.nPi w.nFlop inp st)
        hNetGet hClkGet hOpGet hOpEval hP4a'
    , dead_isolated := ⟨fun k => ?_, fun u => ?_, fun p => ?_⟩ }
  · have hS := hSpansOk.1 s.val (Nat.zero_le _) (hVSpans ▸ s.isLt)
    dsimp only; rw [hSpanGet s.val s.isLt]
    refine ⟨hS.1, hS.2.1, hS.2.2.1, ?_⟩
    by_cases h0 : s.val = 0
    · simp only [h0, ↓reduceIte] at hS ⊢; exact hS.2.2.2
    · simp only [h0, ↓reduceIte] at hS ⊢
      rw [hSpanGet (s.val - 1) (by omega)]; exact hS.2.2.2
  · have hT := hSpansOk.2
    by_cases h0 : v.nSpans = 0
    · have h0' : 0 = rdWord witBs 2 := by omega
      simp only [h0, ↓reduceIte]; simpa [h0'] using hT
    · have h0' : 0 ≠ rdWord witBs 2 := by omega
      simp only [h0, ↓reduceIte]
      rw [hSpanGet (v.nSpans - 1) (by omega), hVSpans]; simpa [h0'] using hT
  · have hI := allRange_iff.mp hP2a i.val (hVInsts ▸ i.isLt)
    dsimp only; rw [hInstGet i.val i.isLt]
    by_cases hSpGe : rdWord witBs (offVspInst (rdWord witBs 2) + 4 * i.val) ≥ rdWord witBs 2
    · simp [hSpGe] at hI
    · simp only [hSpGe, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hI
      have hSpLt : rdWord witBs (offVspInst (rdWord witBs 2) + 4 * i.val) < v.nSpans := by omega
      rw [hSpanGet _ hSpLt]
      exact ⟨hSpLt, hI.1.1.1, hI.1.1.2, hI.1.2, hI.2⟩
  · have hP := allRange_iff.mp hP2b p.val (hVPorts ▸ p.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
    dsimp only; rw [hPortGet p.val p.isLt]
    refine ⟨hVInsts ▸ hP.1.1.1, hWNets ▸ hP.1.1.2, hWNets ▸ hP.1.2, ?_⟩
    rw [hNetGet _ (hWNets ▸ hP.1.1.2), hNetGet _ (hWNets ▸ hP.1.2)]
    congr 1; exact u32_ext hP.2
  · have hOpD := allRange_iff.mp hP4b.1.1.2 k.val (hWOp ▸ k.isLt)
    dsimp only; rw [hOpGet k.val k.isLt]; dsimp only; intro hLive
    generalize offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3)
      (rdWord elagBs 4) (rdWord elagBs 5) = oOp at hOpD hLive ⊢
    by_cases hOGe : rdWord elagBs (oOp + 4 * k.val) ≥ rdWord elagBs 2
    · simp [hOGe] at hOpD
    · have hOutLt : rdWord elagBs (oOp + 4 * k.val) < w.numNets := by omega
      rw [hDeadGet _ hOutLt] at hLive
      simp only [hOGe, ↓reduceIte, hLive, bne_self_eq_false, Bool.false_eq_true] at hOpD
      refine ⟨fun hT1 => ?_, fun hT23 => ?_⟩
      · simp only [hT1, Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hOpD
        rw [hDeadGet _ (hWNets ▸ hOpD.1)]; exact hOpD.2
      · rcases hT23 with hT2 | hT3
        · simp only [hT2, Nat.reduceEqDiff, beq_self_eq_true, ↓reduceIte, Bool.true_or,
            Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOpD
          rw [hDeadGet _ (hWNets ▸ hOpD.1.1.1), hDeadGet _ (hWNets ▸ hOpD.1.1.2)]
          exact ⟨hOpD.1.2, hOpD.2⟩
        · simp only [hT3, Nat.reduceEqDiff, beq_self_eq_true, ↓reduceIte, Bool.or_true,
            Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOpD
          rw [hDeadGet _ (hWNets ▸ hOpD.1.1.1), hDeadGet _ (hWNets ▸ hOpD.1.1.2)]
          exact ⟨hOpD.1.2, hOpD.2⟩
  · have hFlD := allRange_iff.mp hP4b.1.2 u.val (hWFlop ▸ u.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hFlD
    rw [hFlQGet u.val u.isLt, hFlNGet u.val u.isLt,
        hDeadGet _ (hWNets ▸ hFlD.1.1.1), hDeadGet _ (hWNets ▸ hFlD.1.1.2)]
    exact ⟨hFlD.1.2, hFlD.2⟩
  · have hPoD := allRange_iff.mp hP4b.2 p.val (hWPo ▸ p.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPoD
    rw [hPoGet p.val p.isLt, hDeadGet _ (hWNets ▸ hPoD.1)]; exact hPoD.2

#assert_std3 checkVerilogSpanWire_sound

end

end LeanQbe.T.Examples.Cec.VerilogSpanNative
