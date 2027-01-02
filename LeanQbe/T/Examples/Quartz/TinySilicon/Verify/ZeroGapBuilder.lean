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
public import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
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
open LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit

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

/-- Collect one `(qNetString, isQnOnly)` pair per DFF lane in `m` in exact `elaborateModule`
iteration order. Tracks `isQnOnly = true` if `.Q` is unconnected and state is driven solely on
`.Q_N` (`R38-L1`). -/
def collectDffQNetStrings (m : NetlistModule) (lib : CellLib) : Array (String × Bool) := Id.run do
  let mut out : Array (String × Bool) := #[]
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | some (.dff spec) =>
      for lane in spec.lanes do
        let qEntry : String × Bool :=
          match inst.conns.find? (fun c => c.port == lane.qPin) with
          | some { expr := some (.ident nm), .. } => (nm, false)
          | some { expr := some (.bitSelect nm idx), .. } => (s!"{nm}[{idx}]", false)
          | _ =>
            match lane.qnPin with
            | some qnp =>
              match inst.conns.find? (fun c => c.port == qnp) with
              | some { expr := some (.ident nm), .. } => (nm, true)
              | some { expr := some (.bitSelect nm idx), .. } => (s!"{nm}[{idx}]", true)
              | _ => ("", false)
            | none => ("", false)
        out := out.push qEntry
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
    let (qStr, isQnOnly) := qNets[u]!
    if let some (gIdx, isRaw) := parseStateBankBitIdx? stateW bankLayout? regName qStr then
      if gIdx < stateW && !usedGold[gIdx]! then
        if isRaw then anyRaw := true
        let inv := (isRaw && invGoldMask.testBit gIdx) ^^ isQnOnly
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
  vspWire           : VerilogSpanWire
  vspBA             : ByteArray
  piKeysMsb         : Array (String × Nat)
  poKeysMsb         : Array (String × Nat)
  latchReport?      : Option LatchRfAuditReport := none
  latchEnImpPoSpecs : Array (String × Nat × Nat) := #[]
  constZeroPoIdxs   : Array Nat := #[]
  constZeroPoSpecs : Array (String × Nat × Nat) := #[]
  constOnePoSpecs  : Array (String × Nat × Nat) := #[]
  rootClkPoSpecs   : Array (String × Nat × Nat × Nat) := #[]
  structReport?    : Option StructuralAuditReport := none

/-- Evaluate all COI AND nodes of `w` under a concrete 2-valued assignment `atomVals` (`nPi+nFlop`)
and return `true` iff every `l ∈ posLits` evaluates to `true` and every `l ∈ negLits` evaluates to
`false`. Pure, total, kernel-reducible (`<= std3`). -/
def checkAigSatWitness (w : ElabAigWire) (coiAnds : Array Nat) (atomVals : Array Bool)
    (posLits negLits : List UInt32) : Bool := Id.run do
  let base := 1 + w.nPi + w.nFlop
  let total := base + w.ands.size
  let mut vals : Array Bool := Array.replicate total false
  for i in List.range (min atomVals.size (w.nPi + w.nFlop)) do
    vals := vals.setIfInBounds (1 + i) (atomVals.getD i false)
  let ev (vs : Array Bool) (l : UInt32) : Bool :=
    let v := vs.getD (l >>> 1).toNat false
    if (l &&& 1) != 0 then !v else v
  for k in coiAnds do
    let (a, b) := w.ands.getD k (0, 0)
    vals := vals.setIfInBounds (base + k) (ev vals a && ev vals b)
  posLits.all (ev vals ·) && negLits.all (fun l => !(ev vals l))

/-- Collect the Cone-of-Influence `(coiAtoms, coiAnds)` of `roots` in topological order
(pure total backward sweep over `w.ands`, `O(nAnd)`). -/
def collectCoiAnds (w : ElabAigWire) (roots : List UInt32) : Array Nat × Array Nat := Id.run do
  let base := 1 + w.nPi + w.nFlop
  let total := base + w.ands.size
  let mut mark : Array Bool := Array.replicate total false
  for l in roots do
    let v := (l >>> 1).toNat
    if v > 0 && v < total then mark := mark.setIfInBounds v true
  for idx in List.range w.ands.size do
    let k := w.ands.size - 1 - idx
    if mark.getD (base + k) false then
      let (a, b) := w.ands.getD k (0, 0)
      let va := (a >>> 1).toNat
      let vb := (b >>> 1).toNat
      if va > 0 && va < total then mark := mark.setIfInBounds va true
      if vb > 0 && vb < total then mark := mark.setIfInBounds vb true
  let mut coiAtoms : Array Nat := #[]
  let mut coiAnds : Array Nat := #[]
  for i in List.range (w.nPi + w.nFlop) do
    let v := 1 + i
    if mark.getD v false then coiAtoms := coiAtoms.push v
  for k in List.range w.ands.size do
    if mark.getD (base + k) false then coiAnds := coiAnds.push k
  (coiAtoms, coiAnds)

def not3Val (v : UInt8) : UInt8 :=
  if v == 0 then 1 else if v == 1 then 0 else 2

def eval3Lit (vs : Array UInt8) (l : UInt32) : UInt8 :=
  let v := vs.getD (l >>> 1).toNat 2
  if (l &&& 1) != 0 then not3Val v else v

def litWant3 (l : UInt32) (want : UInt8) : UInt8 :=
  if (l &&& 1) != 0 then not3Val want else want

def set3LitAt (vs : Array UInt8) (vr : Nat) (vw : UInt8) : Option (Array UInt8 × Bool) :=
  if vr == 0 then if vw == 0 then some (vs, false) else none
  else if h : vr < vs.size then
    let cur := vs[vr]
    if cur == 2 then some (vs.set vr vw h, true)
    else if cur == vw then some (vs, false)
    else none
  else none

def set3Lit (vs : Array UInt8) (l : UInt32) (want : UInt8) : Option (Array UInt8 × Bool) :=
  set3LitAt vs (l >>> 1).toNat (litWant3 l want)

def and3Val (ea eb : UInt8) : UInt8 :=
  if ea == 0 || eb == 0 then 0 else if ea == 1 && eb == 1 then 1 else 2

def propagateAig3BwdOne1 (vals : Array UInt8) (a b : UInt32) (chg : Bool) :
    Option (Array UInt8 × Bool) :=
  match set3Lit vals a 1 with
  | none => none
  | some (v1, c1) =>
    match set3Lit v1 b 1 with
    | none => none
    | some (v2, c2) => some (v2, chg || c1 || c2)

def propagateAig3BwdOne0 (vals : Array UInt8) (a b : UInt32) (chg : Bool) :
    Option (Array UInt8 × Bool) :=
  let ea := eval3Lit vals a
  let eb := eval3Lit vals b
  if ea == 1 && eb == 1 then none
  else if ea == 1 && eb == 2 then
    match set3Lit vals b 0 with
    | none => none
    | some (v1, c1) => some (v1, chg || c1)
  else if eb == 1 && ea == 2 then
    match set3Lit vals a 0 with
    | none => none
    | some (v1, c1) => some (v1, chg || c1)
  else some (vals, chg)

def propagateAig3BwdOne (w : ElabAigWire) (base k : Nat) (vals : Array UInt8)
    (chg : Bool) : Option (Array UInt8 × Bool) :=
  match w.ands[k]? with
  | none => some (vals, chg)
  | some ab =>
    let cur := vals.getD (base + k) 2
    if cur == 1 then propagateAig3BwdOne1 vals ab.1 ab.2 chg
    else if cur == 0 then propagateAig3BwdOne0 vals ab.1 ab.2 chg
    else some (vals, chg)

def propagateAig3Bwd (w : ElabAigWire) (coiAnds : Array Nat) (base : Nat) :
    Nat → Array UInt8 → Bool → Option (Array UInt8 × Bool)
  | 0, vals, chg => some (vals, chg)
  | rem + 1, vals, chg =>
    let k := coiAnds.getD rem 0
    match propagateAig3BwdOne w base k vals chg with
    | none => none
    | some (vals', chg') => propagateAig3Bwd w coiAnds base rem vals' chg'

def propagateAig3FwdOne (w : ElabAigWire) (base k : Nat) (vals : Array UInt8)
    (chg : Bool) : Option (Array UInt8 × Bool) :=
  match w.ands[k]? with
  | none => some (vals, chg)
  | some ab =>
    let fwd := and3Val (eval3Lit vals ab.1) (eval3Lit vals ab.2)
    if fwd == 2 then some (vals, chg)
    else
      let cur := vals.getD (base + k) 2
      if cur == 2 then some (vals.setIfInBounds (base + k) fwd, true)
      else if cur == fwd then some (vals, chg)
      else none

def propagateAig3Fwd (w : ElabAigWire) (coiAnds : Array Nat) (base : Nat) :
    Nat → Nat → Array UInt8 → Bool → Option (Array UInt8 × Bool)
  | 0, _, vals, chg => some (vals, chg)
  | rem + 1, idx, vals, chg =>
    let k := coiAnds.getD idx 0
    match propagateAig3FwdOne w base k vals chg with
    | none => none
    | some (vals', chg') => propagateAig3Fwd w coiAnds base rem (idx + 1) vals' chg'

def propagateAig3Rounds (w : ElabAigWire) (coiAnds : Array Nat) (base : Nat) :
    Nat → Array UInt8 → Option (Array UInt8)
  | 0, vals => some vals
  | rem + 1, vals =>
    match propagateAig3Bwd w coiAnds base coiAnds.size vals false with
    | none => none
    | some (vals1, chg1) =>
      match propagateAig3Fwd w coiAnds base coiAnds.size 0 vals1 chg1 with
      | none => none
      | some (vals2, chg2) =>
        if chg2 then propagateAig3Rounds w coiAnds base rem vals2 else some vals2

/-- Bidirectional 3-valued (`0=F, 1=T, 2=X`) unit propagation over `coiAnds`:
- Backward: `v = 1 ⇒ a = 1 ∧ b = 1`; `v = 0 ∧ a = 1 ⇒ b = 0`; `v = 0 ∧ b = 1 ⇒ a = 0`
- Forward: `a = 0 ∨ b = 0 ⇒ v = 0`; `a = 1 ∧ b = 1 ⇒ v = 1`
Returns `none` immediately upon any Boolean contradiction (`UNSAT`). -/
def propagateAig3 (w : ElabAigWire) (coiAnds : Array Nat) (vals0 : Array UInt8)
    (rounds : Nat := 16) : Option (Array UInt8) :=
  propagateAig3Rounds w coiAnds (1 + w.nPi + w.nFlop) rounds vals0

def assign3Lits (want : UInt8) : List UInt32 → Array UInt8 → Option (Array UInt8)
  | [], vs => some vs
  | l :: ls, vs =>
    match set3Lit vs l want with
    | none => none
    | some (vs', _) => assign3Lits want ls vs'

def probeAtomBit (p0 : Array UInt8) (trial i : Nat) (rng : UInt64) : Bool × UInt64 :=
  let cur := p0.getD (1 + i) 2
  if cur == 1 then (true, rng)
  else if cur == 0 then (false, rng)
  else if trial == 0 then (false, rng)
  else if trial == 1 then (true, rng)
  else
    let r := rng * 6364136223846793005 + 1442695040888963407
    (((r >>> 33) &&& 1) != 0, r)

def buildProbeAtoms (p0 : Array UInt8) (trial : Nat) :
    Nat → Nat → UInt64 → Array Bool → Array Bool
  | 0, _, _, atoms => atoms
  | rem + 1, i, rng, atoms =>
    let res := probeAtomBit p0 trial i rng
    let atoms' := if res.1 then atoms.setIfInBounds i true else atoms
    buildProbeAtoms p0 trial rem (i + 1) res.2 atoms'

def runSatProbes (w : ElabAigWire) (coiAnds : Array Nat) (p0 : Array UInt8)
    (posLits negLits : List UInt32) (nAtoms : Nat) : Nat → Nat → Option (Array Bool)
  | 0, _ => none
  | rem + 1, trial =>
    let rng0 : UInt64 := UInt64.ofNat (0x9E3779B97F4A7C15 + trial * 0x517CC1B727220A95)
    let atoms := buildProbeAtoms p0 trial nAtoms 0 rng0 (Array.replicate nAtoms false)
    if checkAigSatWitness w coiAnds atoms posLits negLits then some atoms
    else runSatProbes w coiAnds p0 posLits negLits nAtoms rem (trial + 1)

def pickAndOpenVar (cur : Array UInt8) (ab : UInt32 × UInt32) : Option Nat :=
  let va := (ab.1 >>> 1).toNat
  if va > 0 && cur.getD va 2 == 2 then some va
  else
    let vb := (ab.2 >>> 1).toNat
    if vb > 0 && cur.getD vb 2 == 2 then some vb else none

def pickZeroAndAtom (w : ElabAigWire) (coiAnds : Array Nat) (base : Nat)
    (cur : Array UInt8) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    let k := coiAnds.getD rem 0
    if cur.getD (base + k) 2 == 0 then
      match w.ands[k]? with
      | none => pickZeroAndAtom w coiAnds base cur rem
      | some ab =>
        match pickAndOpenVar cur ab with
        | some v => some v
        | none => pickZeroAndAtom w coiAnds base cur rem
    else pickZeroAndAtom w coiAnds base cur rem

def pickOpenCoiAtom (coiAtoms : Array Nat) (cur : Array UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, idx =>
    match coiAtoms[idx]? with
    | none => none
    | some a =>
      if cur.getD a 2 == 2 then some a
      else pickOpenCoiAtom coiAtoms cur rem (idx + 1)

def extractAssignedAtoms (cur : Array UInt8) : Nat → Nat → Array Bool → Array Bool
  | 0, _, atoms => atoms
  | rem + 1, i, atoms =>
    let atoms' := if cur.getD (1 + i) 2 == 1 then atoms.setIfInBounds i true else atoms
    extractAssignedAtoms cur rem (i + 1) atoms'

def pushDpllBranch (w : ElabAigWire) (coiAnds : Array Nat) (cur : Array UInt8)
    (v : Nat) (val : UInt8) (st : List (Array UInt8)) : List (Array UInt8) :=
  match propagateAig3 w coiAnds (cur.setIfInBounds v val) with
  | some p => p :: st
  | none => st

def runCoiDpll (w : ElabAigWire) (coiAtoms coiAnds : Array Nat) (base nAtoms : Nat)
    (posLits negLits : List UInt32) : Nat → List (Array UInt8) → Option (Array Bool)
  | 0, _ => none
  | _, [] => none
  | rem + 1, cur :: rest =>
    match (pickZeroAndAtom w coiAnds base cur coiAnds.size).orElse
        (fun _ => pickOpenCoiAtom coiAtoms cur coiAtoms.size 0) with
    | none =>
      let atoms := extractAssignedAtoms cur nAtoms 0 (Array.replicate nAtoms false)
      if checkAigSatWitness w coiAnds atoms posLits negLits then some atoms
      else runCoiDpll w coiAtoms coiAnds base nAtoms posLits negLits rem rest
    | some v =>
      let st1 := pushDpllBranch w coiAnds cur v 1 rest
      let st2 := pushDpllBranch w coiAnds cur v 0 st1
      runCoiDpll w coiAtoms coiAnds base nAtoms posLits negLits rem st2

/-- **Exact Constructive 2-Valued SAT Witness Finder (`R36-H1`):**
Searches for a concrete 2-valued `(PI, Flop)` assignment `ρ` simultaneously satisfying ALL
`posLits = true` AND ALL `negLits = false` (e.g. `aonLit = 1 ∧ ∀ g ∈ gatedEnLits, g = 0`).
Combines bidirectional 3-valued unit propagation (`propagateAig3`), fast guided 2-valued probes,
and fuel-bounded COI-DPLL backtracking, returning `some ρ` ONLY after verifying exact 2-valued
`checkAigSatWitness` (`0` false negatives across MUX/XOR reconvergence, OR-wakeup backward
implication, and simultaneous multi-ICG gating!). -/
def findAigSatWitness (w : ElabAigWire) (posLits negLits : List UInt32)
    (budget : Nat := 256) : Option (Array Bool) :=
  let nAtoms := w.nPi + w.nFlop
  let base := 1 + nAtoms
  let total := base + w.ands.size
  let (coiAtoms, coiAnds) := collectCoiAnds w (posLits ++ negLits)
  let init0 := Array.replicate total 2
  let init1 := if total > 0 then init0.setIfInBounds 0 0 else init0
  match assign3Lits 1 posLits init1 with
  | none => none
  | some init2 =>
    match assign3Lits 0 negLits init2 with
    | none => none
    | some init3 =>
      match propagateAig3 w coiAnds init3 with
      | none => none
      | some p0 =>
        match runSatProbes w coiAnds p0 posLits negLits nAtoms 16 0 with
        | some atoms => some atoms
        | none => runCoiDpll w coiAtoms coiAnds base nAtoms posLits negLits budget [p0]

/-- Build the complete Zero-Gap witness bundle directly from raw post-P&R Verilog bytes
(`nlBytes`), a `CellLib` (`sg13g2Lib`, `sg13cmos5lLib`, `ihpSg13AllLib`, or `gf180Lib`), a
flattened `ModWordPkg`, and named `inSlices` / `outSlices` matching `QType.pack`.
When `cutBb = true`, fails closed if ANY `bb_in__*` blackbox input bit is neither CEC-mitered
(`outSlices`, `< connOutW`) nor explicitly validated via `bbPinConstraints`, or if any
`bb_out__*` output bit is unmapped in `inSlices`! When `structAudit?` is provided (or
`bbPinConstraints` is non-empty / `cutBb = true`), runs `auditPostPnrNetlist` directly on raw
pre-cut `topMod0` to verify `u_sram.A_CLK`, BIST tie-offs, async `RESET_B`, and 1-level ICGs. -/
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
    (bbPinConstraints : List BbPinConstraint := [])
    (structAudit? : Option StructuralAuditCfg := none)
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
  let mut piKeyToIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:piKeysMsb.size] do
    let k := piKeysMsb[i]!
    piKeyToIdx := piKeyToIdx.insert k i
    if cutBb && k.1.startsWith "bb_out__" && !inMap.contains k then
      .error s!"buildPostPnrZeroGapBundle: unmapped blackbox output `{k.1}[{k.2}]`"
    implPiToGoldPi := implPiToGoldPi.push (inMap.get? k)
  let mut bbStaticMap : Std.HashMap String BbStaticPinExpect := {}
  for c in bbPinConstraints do
    bbStaticMap := bbStaticMap.insert c.exposedPort c.expect
  let mut implPoMap : Std.HashMap (String × Nat) Nat := {}
  let mut latchEnImpPoSpecs : Array (String × Nat × Nat) := #[]
  let mut constZeroPoIdxs : Array Nat := #[]
  let mut constZeroPoSpecs : Array (String × Nat × Nat) := #[]
  let mut constOnePoSpecs : Array (String × Nat × Nat) := #[]
  let mut rootClkPoSpecs : Array (String × Nat × Nat × Nat) := #[]
  for j in [0:poKeysMsb.size] do
    let key := poKeysMsb[j]!
    implPoMap := implPoMap.insert key j
    if latchImpPortSet.contains key.1 then
      latchEnImpPoSpecs := latchEnImpPoSpecs.push (key.1, key.2, j)
    if cutBb && key.1.startsWith "bb_in__" then
      match bbStaticMap.get? key.1 with
      | some (.constBit false) =>
        constZeroPoIdxs := constZeroPoIdxs.push j
        constZeroPoSpecs := constZeroPoSpecs.push (key.1, key.2, j)
      | some (.constBit true) =>
        constOnePoSpecs := constOnePoSpecs.push (key.1, key.2, j)
      | some (.rootPort pName) =>
        let some piIdx := piKeyToIdx.get? (pName, 0)
          | .error s!"buildPostPnrZeroGapBundle: rootPort `{pName}` not found in top PI keys"
        rootClkPoSpecs := rootClkPoSpecs.push (key.1, key.2, j, piIdx)
      | none =>
        match outMap.get? key with
        | some gIdx =>
          if gIdx ≥ connOutW then
            .error (s!"buildPostPnrZeroGapBundle: blackbox input `{key.1}[{key.2}]` maps to " ++
              s!"dropped Gold bit {gIdx} >= connOutW {connOutW}")
        | none =>
          .error (s!"buildPostPnrZeroGapBundle: unaccounted blackbox input `{key.1}[{key.2}]` " ++
            "(neither in outSlices nor in bbPinConstraints!)")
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
  let structReport? ←
    if cutBb || !bbPinConstraints.isEmpty || structAudit?.isSome then
      let rpt ← auditPostPnrNetlist topMod0 lib inMap outMap connOutW
        bbPinConstraints structAudit? (some rm)
      .ok (some rpt)
    else
      .ok none
  let poIdx := Array.range connOutW
  let (gGoldFull, mww1BA) ← buildBaochipModWordToMiterWitnessBA pkg inW stateW outW {} rm poIdx
  let gGold : AigerSeq :=
    if connOutW == outW then gGoldFull
    else { gGoldFull with O := connOutW, outs := poIdx.map fun idx => gGoldFull.outs.getD idx 0 }
  let (gImplRaw, elabWire) ← emitElabAigWitness nlElab
  for (pNm, _, poIdx) in latchEnImpPoSpecs do
    if elabWire.poLits.getD poIdx 0 == 0 then
      .error s!"buildPostPnrZeroGapBundle: latch imp PO `{pNm}` folded to constant 0!"
  if let some cfg := structAudit? then
    let mut gatedEnLits : Std.HashSet UInt32 := {}
    let mut aonEnLits : Std.HashSet UInt32 := {}
    for u in [0:nlElab.flops.size] do
      let fl := nlElab.flops[u]!
      let isGated : Bool :=
        match cfg.bankLayout? with
        | some (loAonW, gatedW) =>
          match rm.entries[u]? with
          | some (.goldBit gIdx _) => loAonW ≤ gIdx && gIdx < loAonW + gatedW
          | _ => false
        | none => false
      for ec in fl.enConds do
        match ec.enSig with
        | .const _ =>
          if cfg.forbidConstIcgGate then
            .error s!"buildPostPnrZeroGapBundle: flop `{fl.instName}` has constant ICG enable"
        | .net nid =>
          let lit := elabWire.netToLit.getD nid 0
          if cfg.forbidConstIcgGate && (lit == 0 || lit == 1) then
            .error (s!"buildPostPnrZeroGapBundle: flop `{fl.instName}` ICG enable " ++
              s!"semantically folds to constant AIG lit {lit}")
          if cfg.bankLayout?.isSome then
            if isGated then gatedEnLits := gatedEnLits.insert lit
            else aonEnLits := aonEnLits.insert lit
    if cfg.bankLayout?.isSome && cfg.allowAonSubIcg then
      let aonList := aonEnLits.toList
      let gatedList := gatedEnLits.toList
      -- Constrain active-mode PIs (`rst_n = 1`, `ena = 1`) when present so a reset-override
      -- AON sub-ICG (`!wfe_sleep || !rst_n`) cannot pass via an inactive-reset witness (`R38-M1`).
      let mut activePosLits : List UInt32 := []
      if let some i := piKeyToIdx.get? ("rst_n", 0) then
        activePosLits := UInt32.ofNat (2 * (i + 1)) :: activePosLits
      if let some i := piKeyToIdx.get? ("ena", 0) then
        activePosLits := UInt32.ofNat (2 * (i + 1)) :: activePosLits
      for lit in aonList do
        if gatedEnLits.contains lit then
          .error (s!"buildPostPnrZeroGapBundle: AON sub-ICG enable shares strashed AIG lit " ++
            s!"{lit} with a gated-bank / main WFE ICG!")
        if !gatedList.isEmpty then
          if (findAigSatWitness elabWire (lit :: activePosLits) gatedList).isNone then
            .error (s!"buildPostPnrZeroGapBundle: AON sub-ICG enable lit {lit} has NO " ++
              s!"active-mode 2-valued SAT witness while all {gatedList.length} gated ICGs = 0!")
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
    , latchReport?, latchEnImpPoSpecs, constZeroPoIdxs, constZeroPoSpecs, constOnePoSpecs
    , rootClkPoSpecs, structReport? }

/-- **Kernel-Checked Adversarial Bypass Rejection (`R36-H1` + `R38-M1`, `<= std3`):**
Proves `findAigSatWitness` rejects ALL 4 adversarial AON sub-ICG bypasses (XOR reconvergence
`y ^^ (y || x)`, OR-wakeup composite `g = !wfe || irq`, simultaneous split `g1 = !wfe & m,
g2 = !wfe & !m`, and active-mode reset-override `!wfe || !rst_n` under `rst_n = 1`) while
accepting a genuinely sleep-independent active-mode AON enable! -/
theorem findAigSatWitness_r36_bypasses_rejected :
    let mkW (nPi : Nat) (ands : Array (UInt32 × UInt32)) : ElabAigWire :=
      { numNets := 0, nPi := nPi, nFlop := 0, nPo := 0, nAnd := ands.size, nOp := 0
      , ands := ands, netToLit := #[], piIds := #[], flopQIds := #[], flopNextIds := #[]
      , flopNextLits := #[], poIds := #[], poLits := #[], ops := #[] }
    let wBypass1 := mkW 2 #[(5, 3), (4, 6), (5, 7), (9, 11)]
    let wBypass2 := mkW 3 #[(2, 5), (3, 6)]
    let wBypass3 := mkW 3 #[(3, 4), (3, 5), (3, 6)]
    -- Bypass 4 (`R38-M1`): wfe=PI0(2), rst_n=PI1(4); g=!wfe(3), aon=!wfe||!rst_n = lit 7
    let wBypass4 := mkW 2 #[(2, 4)]
    let wGood    := mkW 3 #[(2, 4), (6, 4)]
    (findAigSatWitness wBypass1 [13] [2]).isNone = true ∧
    (findAigSatWitness wBypass2 [10] [9]).isNone = true ∧
    (findAigSatWitness wBypass3 [12] [8, 10]).isNone = true ∧
    (findAigSatWitness wBypass4 [7, 4] [3]).isNone = true ∧
    (findAigSatWitness wGood [10] [8]).isSome = true := by
  decide

/-! ## 3. Pure Tier-0 Sanity Check (`<= std3`) -/

#assert_std3 buildPortSliceBitMap
#assert_std3 parseBracketBitIdx?
#assert_std3 parseStateBankBitIdx?
#assert_std3 inferStateRegRMap
#assert_std3 findAigSatWitness_r36_bypasses_rejected

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Verify.ZeroGapBuilder
