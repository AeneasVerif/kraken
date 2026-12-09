/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import LeanQbe.T.Examples.Cec.ElabAigNative.Spec
public import LeanQbe.T.Examples.Cec.ElabAigNative.MiterLinkSpec
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Linear-Time `ElabNetlist → AigerSeq` + `ELAG` v1 Witness Emitter (`Cec.ElabAigNative.Emit`)

Given any well-formed `nl : ElabNetlist`, lowers `nl` to an `AigerSeq` matching
`SeqBridge.fastElabToAigerSeq nl` while simultaneously recording the flat primitive witness
operations (`CONST`, `COPY/NOT`, `AND`, `OR`) and encoding the canonical little-endian `ELAG` v1
wire buffer accepted by `elabAigCheckProc` (`LeanQbe.T.Amd64.Examples.NativeElabAig.elabAigReal`).

Exports (`<= std3`, `0` `sorry`, `0` Kissat/Quartz imports):
- `emitElabAigWitness : ElabNetlist → Except String (AigerSeq × ElabAigWire)`
- `emitElabAigWitnessBA : ElabNetlist → Except String (AigerSeq × ByteArray)`
- `emitElabAigWitness_matches`: proves `ElabWireMatchesNetlist nl w ∧ g = w.toAigerSeq` for every
  `.ok (g, w)` output of `emitElabAigWitness nl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. Linear-Time `ELAG` v1 Witness Lowering State & Primitive Emitters -/

/-- Mutable linear-pass lowering state threading the AIG, `netToLit` table, primitive op log,
and pre-allocated constant-`0` / constant-`1` net IDs. -/
structure EmitSt where
  g        : Aig
  netToLit : Array UInt32
  ops      : Array ElabPrimOp
  const0Id : NetId
  const1Id : NetId

/-- Normalize an AIG AND-gate input pair `(a, b)` into canonical ascending order `(min, max)`
(`l ≤ r`), matching `Lower.normalizeAndPair` and `SeqBridge.fastElabToAigerSeq`. -/
def normAndPair (p : UInt32 × UInt32) : UInt32 × UInt32 :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Write `lit` into `target` if provided (`set`), otherwise allocate a fresh net ID (`push`). -/
def emitBindNet (st : EmitSt) (target : Option NetId) (lit : UInt32) : EmitSt × NetId :=
  match target with
  | some outId =>
    let ntl := if h : outId < st.netToLit.size then st.netToLit.set outId lit h else st.netToLit
    ({ st with netToLit := ntl }, outId)
  | none =>
    let outId := st.netToLit.size
    ({ st with netToLit := st.netToLit.push lit }, outId)

/-- Emit a `CONST` (`tag = 0`) primitive op (`outId := b`). -/
def emitConstOp (st : EmitSt) (target : Option NetId) (b : Bool) : EmitSt × NetId :=
  let lit : UInt32 := if b then 1 else 0
  let (st1, outId) := emitBindNet st target lit
  ({ st1 with ops := st1.ops.push ⟨outId, 0, lit.toNat, 0⟩ }, outId)

/-- Emit a `COPY/NOT` (`tag = 1`) primitive op (`outId := aId ^^ inv`). -/
def emitCopyNotOp (st : EmitSt) (target : Option NetId) (aId : NetId) (inv : Bool) :
    EmitSt × NetId :=
  let la := st.netToLit.getD aId 0
  let lit := if inv then la ^^^ 1 else la
  let (st1, outId) := emitBindNet st target lit
  ({ st1 with ops := st1.ops.push ⟨outId, 1, aId, if inv then 1 else 0⟩ }, outId)

/-- Emit an `AND` (`tag = 2`) primitive op mirroring `AigLowerCore.emitAnd` identically. -/
def emitAndOp (st : EmitSt) (target : Option NetId) (aId bId : NetId) :
    Except String (EmitSt × NetId) := do
  let la := st.netToLit.getD aId 0
  let lb := st.netToLit.getD bId 0
  let (g1, lit) ← emitAnd st.g la lb
  let (st1, outId) := emitBindNet { st with g := g1 } target lit
  .ok ({ st1 with ops := st1.ops.push ⟨outId, 2, aId, bId⟩ }, outId)

/-- Emit an `OR` (`tag = 3`) primitive op mirroring `AigLowerCore.emitOr` identically. -/
def emitOrOp (st : EmitSt) (target : Option NetId) (aId bId : NetId) :
    Except String (EmitSt × NetId) := do
  let la := st.netToLit.getD aId 0
  let lb := st.netToLit.getD bId 0
  let (g1, lit) ← emitOr st.g la lb
  let (st1, outId) := emitBindNet { st with g := g1 } target lit
  .ok ({ st1 with ops := st1.ops.push ⟨outId, 3, aId, bId⟩ }, outId)

/-- Emit an `XOR` sequence mirroring `AigLowerCore.emitXor` identically (`3` ANDs). -/
def emitXorOp (st : EmitSt) (target : Option NetId) (aId bId : NetId) :
    Except String (EmitSt × NetId) := do
  let (st1, idAb) ← emitAndOp st none aId bId
  let (st2, idNa) := emitCopyNotOp st1 none aId true
  let (st3, idNb) := emitCopyNotOp st2 none bId true
  let (st4, idNanb) ← emitAndOp st3 none idNa idNb
  let (st5, idNab) := emitCopyNotOp st4 none idAb true
  let (st6, idNnanb) := emitCopyNotOp st5 none idNanb true
  emitAndOp st6 target idNab idNnanb

/-- Emit an `ITE` (`if c then t else f`) sequence mirroring `AigLowerCore.emitIte` identically. -/
def emitIteOp (st : EmitSt) (target : Option NetId) (cId tId fId : NetId) :
    Except String (EmitSt × NetId) := do
  let (st1, idCt) ← emitAndOp st none cId tId
  let (st2, idNc) := emitCopyNotOp st1 none cId true
  let (st3, idNcf) ← emitAndOp st2 none idNc fId
  emitOrOp st3 target idCt idNcf

/-- Return a net ID representing `s : NetSig` (zero new nets or ops). -/
def emitNetSigId (st : EmitSt) : NetSig → NetId
  | .const false => st.const0Id
  | .const true  => st.const1Id
  | .net id      => id

/-- Lower a `CombNetExpr` into `st`, binding the result to `target` when `some outId`. -/
def emitCombExpr (st : EmitSt) (target : Option NetId) :
    CombNetExpr → Except String (EmitSt × NetId)
  | .const b =>
    match target with
    | some outId => .ok (emitConstOp st (some outId) b)
    | none => .ok (st, if b then st.const1Id else st.const0Id)
  | .net id =>
    match target with
    | some outId => .ok (emitCopyNotOp st (some outId) id false)
    | none => .ok (st, id)
  | .not e => do
    let (st1, aId) ← emitCombExpr st none e
    .ok (emitCopyNotOp st1 target aId true)
  | .and a b => do
    let (st1, aId) ← emitCombExpr st none a
    let (st2, bId) ← emitCombExpr st1 none b
    emitAndOp st2 target aId bId
  | .or a b => do
    let (st1, aId) ← emitCombExpr st none a
    let (st2, bId) ← emitCombExpr st1 none b
    emitOrOp st2 target aId bId
  | .xor a b => do
    let (st1, aId) ← emitCombExpr st none a
    let (st2, bId) ← emitCombExpr st1 none b
    emitXorOp st2 target aId bId
  | .ite c t f => do
    let (st1, cId) ← emitCombExpr st none c
    let (st2, tId) ← emitCombExpr st1 none t
    let (st3, fId) ← emitCombExpr st2 none f
    emitIteOp st3 target cId tId fId

/-- Lower all combinational drivers in topological order. -/
def emitDrivers (st : EmitSt) : List CombNetDriver → Except String EmitSt
  | [] => .ok st
  | d :: ds => do
    let (st1, _) ← emitCombExpr st (some d.outId) d.expr
    emitDrivers st1 ds

/-- Lower one `ElabEnable` condition `(en == active) || te?` mirroring `lowerEnable`. -/
def emitEnable (st : EmitSt) (e : ElabEnable) : Except String (EmitSt × NetId) := do
  let enId := emitNetSigId st e.enSig
  let (st1, mainId) := if e.enActive then (st, enId) else emitCopyNotOp st none enId true
  match e.teSig? with
  | none => .ok (st1, mainId)
  | some ts => emitOrOp st1 none mainId (emitNetSigId st1 ts)

/-- Conjoin a list of enables mirroring `AigLowerCore.lowerEnableList` identically. -/
def emitEnableList (st : EmitSt) : List ElabEnable → Except String (EmitSt × NetId)
  | [] => .ok (st, st.const1Id)
  | e :: es => do
    let (st1, leId) ← emitEnable st e
    let (st2, lesId) ← emitEnableList st1 es
    emitAndOp st2 none leId lesId

/-- Lower an optional active-high/low `NetSig` into its active-condition net ID. -/
def emitSigActive (st : EmitSt) (sig? : Option NetSig) (active : Bool) : EmitSt × NetId :=
  match sig? with
  | none => (st, st.const0Id)
  | some s =>
    let sId := emitNetSigId st s
    if active then (st, sId) else emitCopyNotOp st none sId true

/-- Conditionally emit an override ITE when `kind == target` mirroring `emitOptOverride`. -/
def emitOptOverrideOp (kind target : ResetKind) (st : EmitSt)
    (condId valId fallId : NetId) : Except String (EmitSt × NetId) :=
  if kind == target then emitIteOp st none condId valId fallId else .ok (st, fallId)

/-- Lower one flip-flop's next-state function mirroring `AigLowerCore.lowerFlopNext`. -/
def emitFlopNext (st : EmitSt) (f : ElabFlop) : Except String (EmitSt × NetId) := do
  let curId := f.qId
  let dId := emitNetSigId st f.dSig
  let (st1, effEnId) ← emitEnableList st f.enConds
  let (st2, rstActId) := emitSigActive st1 f.rst.sig? f.rst.active
  let (st3, setActId) := emitSigActive st2 f.rst.setSig? f.rst.setActive
  let rstValId := if f.rst.resetVal then st3.const1Id else st3.const0Id
  let setValId := if f.rst.setVal then st3.const1Id else st3.const0Id
  let (st4, d1Id) ← emitOptOverrideOp f.rst.setKind .sync st3 setActId setValId dId
  let (st5, syncId) ← emitOptOverrideOp f.rst.kind .sync st4 rstActId rstValId d1Id
  let (st6, clkId) ← emitIteOp st5 none effEnId syncId curId
  let (st7, afterAsyncSetId) ←
    emitOptOverrideOp f.rst.setKind .async st6 setActId setValId clkId
  emitOptOverrideOp f.rst.kind .async st7 rstActId rstValId afterAsyncSetId

/-- Tail-recursive array-indexed flop emitter recording `(qId, nextId, nextLit)`. -/
def emitFlopsAux (st : EmitSt) (flops : Array ElabFlop) (idx : Nat)
    (qIds nextIds : Array Nat) (nextLits : Array UInt32) :
    Except String (EmitSt × Array Nat × Array Nat × Array UInt32) :=
  if h : idx < flops.size then do
    let f := flops[idx]
    let (st1, nextId) ← emitFlopNext st f
    let nextLit := st1.netToLit.getD nextId 0
    emitFlopsAux st1 flops (idx + 1)
      (qIds.push f.qId) (nextIds.push nextId) (nextLits.push nextLit)
  else
    .ok (st, qIds, nextIds, nextLits)
termination_by flops.size - idx

/-- Tail-recursive array-indexed PO emitter recording `(poId, poLit)`. -/
def emitPosAux (st : EmitSt) (poSigs : Array NetSig) (idx : Nat)
    (poIds : Array Nat) (poLits : Array UInt32) : Array Nat × Array UInt32 :=
  if h : idx < poSigs.size then
    let poId := emitNetSigId st poSigs[idx]
    let poLit := st.netToLit.getD poId 0
    emitPosAux st poSigs (idx + 1) (poIds.push poId) (poLits.push poLit)
  else
    (poIds, poLits)
termination_by poSigs.size - idx

/-- Initial lowering state with `initLitMapFast nl` plus cached `const0Id` and `const1Id`. -/
def initEmitSt (nl : ElabNetlist) : EmitSt :=
  let g0 : Aig := { A := nl.piIds.size + nl.flops.size, nodes := #[] }
  let lm0 := initLitMapFast nl
  let c0 := lm0.size
  let lm1 := lm0.push 0
  let c1 := lm1.size
  let lm2 := lm1.push 1
  { g := g0
  , netToLit := lm2
  , ops := #[⟨c0, 0, 0, 0⟩, ⟨c1, 0, 1, 0⟩]
  , const0Id := c0
  , const1Id := c1 }

/-- Lower `nl : ElabNetlist` to `(AigerSeq, ElabAigWire)` in one linear pass (`O(N)`). -/
def emitElabAigWitness (nl : ElabNetlist) : Except String (AigerSeq × ElabAigWire) := do
  let nPi := nl.piIds.size
  let nFlop := nl.flops.size
  let nPo := nl.poSigs.size
  if !(nl.numNets < 4294967296) then
    .error "emitElabAigWitness: nl.numNets exceeds u32"
  if !(2 * (nPi + nFlop + 1) < 4294967296) then
    .error "emitElabAigWitness: AIG atom capacity exceeded"
  let st0 := initEmitSt nl
  let st1 ← emitDrivers st0 nl.drivers
  let (st2, flopQIds, flopNextIds, flopNextLits) ←
    emitFlopsAux st1 nl.flops 0
      (Array.mkEmpty nFlop) (Array.mkEmpty nFlop) (Array.mkEmpty nFlop)
  let (poIds, poLits) :=
    emitPosAux st2 nl.poSigs 0 (Array.mkEmpty nPo) (Array.mkEmpty nPo)
  let nAnd := st2.g.nodes.size
  let numNets := st2.netToLit.size
  let nOp := st2.ops.size
  if !(nPi + nFlop + 1 + nAnd ≤ elabAigMaxVar) then
    .error "emitElabAigWitness: total AIG variables exceed elabAigMaxVar"
  if !(numNets < 4294967296 && nOp < 4294967296) then
    .error "emitElabAigWitness: numNets or nOp exceeds u32"
  let totBytes := 4 * elabAigTotalWords numNets nPi nFlop nPo nAnd nOp
  if !(totBytes ≤ maxNativeArenaBytes) then
    .error "emitElabAigWitness: ELAG buffer exceeds maxNativeArenaBytes"
  let andsNorm := st2.g.nodes.map normAndPair
  let w : ElabAigWire :=
    { numNets := numNets
    , nPi := nPi
    , nFlop := nFlop
    , nPo := nPo
    , nAnd := nAnd
    , nOp := nOp
    , ands := andsNorm
    , netToLit := st2.netToLit
    , piIds := nl.piIds
    , flopQIds := flopQIds
    , flopNextIds := flopNextIds
    , flopNextLits := flopNextLits
    , poIds := poIds
    , poLits := poLits
    , ops := st2.ops }
  .ok (w.toAigerSeq, w)

/-- Lower `nl : ElabNetlist` to `(AigerSeq, ByteArray)` ready for `elabAigCheckProc`. -/
def emitElabAigWitnessBA (nl : ElabNetlist) : Except String (AigerSeq × ByteArray) := do
  let (g, w) ← emitElabAigWitness nl
  .ok (g, fastEncodeElabAigWireBA w)

/-! ## 1b. Linear-Time `EMAP` v1 Witness Emitters (`emitElabToMiterWitnessBA`) -/

/-- Mark the cone-of-influence (COI) active `w.ands` gate indices reachable from `poMap` connected
POs and `w.flopNextLits`. Dead gates are marked `false` and encoded as `0xFFFFFFFF` (`emapDead`). -/
def markElabWireActiveGates (w : ElabAigWire) (poMap : Array Nat) : Array Bool := Id.run do
  let baseV := w.nPi + w.nFlop + 1
  let mut active : Array Bool := Array.replicate w.nAnd false
  let mut stack : Array Nat := Array.mkEmpty (poMap.size + w.nFlop)
  for j in [0:poMap.size] do
    let v := (w.poLits.getD (poMap[j]!) 0 >>> 1).toNat
    if v ≥ baseV && v - baseV < w.nAnd then
      let k := v - baseV
      if !active[k]! then active := active.set! k true; stack := stack.push k
  for u in [0:w.nFlop] do
    let v := (w.flopNextLits.getD u 0 >>> 1).toNat
    if v ≥ baseV && v - baseV < w.nAnd then
      let k := v - baseV
      if !active[k]! then active := active.set! k true; stack := stack.push k
  while !stack.isEmpty do
    let k := stack.back!; stack := stack.pop
    let (a, b) := w.ands.getD k (0, 0)
    for l in [a, b] do
      let v := (l >>> 1).toNat
      if v ≥ baseV && v - baseV < w.nAnd then
        let c := v - baseV
        if !active[c]! then active := active.set! c true; stack := stack.push c
  return active

/-- Emit an `EMAP` v1 `(ElabToMiterMap, ByteArray)` directly by hashing `origProb.orig.nodes`
starting at `implGateStart` (for callers without post-`piConsts` duplicate `(a, b)` gates). -/
def emitElabToMiterWitnessBA (w : ElabAigWire) (origProb : CecProb)
    (piMap flopMap : Array UInt32) (poMap : Array Nat) (implGateStart : Nat := 0) :
    Except String (ElabToMiterMap × ByteArray) := do
  if piMap.size != w.nPi then
    .error s!"emitElabToMiterWitnessBA: piMap size {piMap.size} != w.nPi {w.nPi}"
  if flopMap.size != w.nFlop then
    .error s!"emitElabToMiterWitnessBA: flopMap size {flopMap.size} != w.nFlop {w.nFlop}"
  if poMap.size + w.nFlop != origProb.outs.length then
    .error s!"emitElabToMiterWitnessBA: poMap+nFlop != origProb.outs.length"
  let active := markElabWireActiveGates w poMap
  let origBase := 2 * (origProb.orig.A + 1)
  let mut origGateMap : Std.HashMap (UInt32 × UInt32) UInt32 :=
    Std.HashMap.emptyWithCapacity (origProb.orig.nodes.size - implGateStart + 16)
  for gIdx in [implGateStart:origProb.orig.nodes.size] do
    let (ga, gb) := origProb.orig.nodes[gIdx]!
    origGateMap := origGateMap.insert (normAndPair (ga, gb)) (UInt32.ofNat (origBase + 2 * gIdx))
  let deadU : UInt32 := 0xFFFFFFFF
  let mut gateMap : Array UInt32 := Array.mkEmpty w.nAnd
  let remapLit (gMap : Array UInt32) (l : UInt32) : UInt32 :=
    if l < 2 then l
    else
      let v := (l >>> 1).toNat
      let pol := l &&& 1
      let base :=
        if v ≤ w.nPi then piMap.getD (v - 1) deadU
        else if v ≤ w.nPi + w.nFlop then flopMap.getD (v - w.nPi - 1) deadU
        else gMap.getD (v - (w.nPi + w.nFlop + 1)) deadU
      if base == deadU then deadU else base ^^^ pol
  for k in [0:w.nAnd] do
    if !active[k]! then
      gateMap := gateMap.push deadU
    else
      let (a, b) := w.ands.getD k (0, 0)
      let la := remapLit gateMap a
      let lb := remapLit gateMap b
      if la == deadU || lb == deadU then
        .error s!"emitElabToMiterWitnessBA: active gate {k} reads dead input ({la}, {lb})"
      match origGateMap.get? (normAndPair (la, lb)) with
      | some outLit => gateMap := gateMap.push outLit
      | none =>
        let resLit : UInt32 :=
          if la == 0 || lb == 0 || la == (lb ^^^ 1) then 0
          else if la == 1 then lb
          else if lb == 1 || la == lb then la
          else deadU
        if resLit == deadU then
          .error s!"emitElabToMiterWitnessBA: missing origProb gate for w.ands[{k}] ({la}, {lb})"
        gateMap := gateMap.push resLit
  let m : ElabToMiterMap :=
    { nPi := w.nPi, nFlop := w.nFlop, nConnPo := poMap.size, nAnd := w.nAnd
    , piMap := piMap, flopMap := flopMap, poMap := poMap, gateMap := gateMap }
  .ok (m, fastEncodeElabToMiterMapBA m)

/-- Collision-free `EMAP` v1 emitter for `remapImplAigerToGoldIo` + `fastBuildStepMiterProb`:
tracks each active `w.ands[k]` through the pre-`piConsts` strashed `gImpl` (`gImpl.ands` maps
1-to-1 to `origProb.orig.nodes[implGateStart .. implGateStart + gImpl.A)`), then applies
`fastBuildStepMiterProb`'s exact literal map (`piConsts` + `rm : RMap`) so even duplicate
post-`piConsts` `(0, x)` gates resolve unambiguously! -/
def emitElabToMiterWitnessFromRemapBA (w : ElabAigWire) (gImpl : AigerSeq)
    (origProb : CecProb) (goldI : Nat) (implPiToGoldPi : Array (Option Nat))
    (rm : RMap) (poMap : Array Nat) (implGateStart : Nat) :
    Except String (ElabToMiterMap × ByteArray) := do
  if implPiToGoldPi.size != w.nPi then
    .error s!"emitElabToMiterWitnessFromRemapBA: pi size {implPiToGoldPi.size} != {w.nPi}"
  if rm.entries.size != w.nFlop || gImpl.L != w.nFlop then
    .error s!"emitElabToMiterWitnessFromRemapBA: flop size mismatch"
  if poMap.size + w.nFlop != origProb.outs.length then
    .error s!"emitElabToMiterWitnessFromRemapBA: poMap+nFlop != origProb.outs.length"
  let deadU : UInt32 := 0xFFFFFFFF
  -- Build `piConstArr` matching `fastBuildStepMiterProb` identically
  let mut piConstArr : Array (Option Bool) := Array.replicate goldI none
  for (k, b) in rm.piConsts do
    if k < goldI && (piConstArr[k]!).isNone then
      piConstArr := piConstArr.set! k (some b)
  let mut piMap : Array UInt32 := Array.mkEmpty w.nPi
  for p in [0:w.nPi] do
    match implPiToGoldPi[p]! with
    | none => piMap := piMap.push deadU
    | some gp =>
      let lit : UInt32 := match piConstArr.getD gp none with
        | some true => 1
        | some false => 0
        | none => UInt32.ofNat (2 * (gp + 1))
      piMap := piMap.push lit
  let mut flopMap : Array UInt32 := Array.mkEmpty w.nFlop
  let mut freeCnt : Nat := 0
  for u in [0:w.nFlop] do
    match rm.entries.getD u .free with
    | .goldBit idx inv =>
      flopMap := flopMap.push (UInt32.ofNat (2 * (goldI + 1 + idx)) ^^^ (if inv then 1 else 0))
    | .constVal val => flopMap := flopMap.push (if val then 1 else 0)
    | .free =>
      flopMap := flopMap.push (UInt32.ofNat (2 * (goldI + w.nFlop + 1 + freeCnt)))
      freeCnt := freeCnt + 1
  -- Index `gImpl.ands` by pre-`piConsts` normalized pair `(min a b, max a b) ↦ gImpl gate idx`
  let gImplBase := 2 * (goldI + w.nFlop + 1)
  let mut gImplStrash : Std.HashMap (UInt32 × UInt32) Nat :=
    Std.HashMap.emptyWithCapacity (gImpl.ands.size + 16)
  for idx in [0:gImpl.ands.size] do
    let (a, b) := gImpl.ands[idx]!
    gImplStrash := gImplStrash.insert (normAndPair (a, b)) idx
  let origBase := 2 * (origProb.orig.A + 1)
  let mapGImplLitToOrig (l : UInt32) : UInt32 :=
    let nd := (l >>> 1).toNat
    let base : UInt32 :=
      if nd == 0 then 0
      else if nd ≤ goldI then
        match piConstArr.getD (nd - 1) none with
        | some true => 1
        | some false => 0
        | none => UInt32.ofNat (2 * nd)
      else if nd ≤ goldI + w.nFlop then
        flopMap.getD (nd - (goldI + 1)) 0
      else
        let idx := nd - (goldI + w.nFlop + 1)
        UInt32.ofNat (origBase + 2 * (implGateStart + idx))
    base ^^^ (l &&& 1)
  let active := markElabWireActiveGates w poMap
  let mut wToGImpl : Array UInt32 := Array.mkEmpty w.nAnd
  let mut gateMap : Array UInt32 := Array.mkEmpty w.nAnd
  let evalPre (wMap : Array UInt32) (l : UInt32) : UInt32 :=
    if l < 2 then l
    else
      let v := (l >>> 1).toNat
      let pol := l &&& 1
      let base :=
        if v ≤ w.nPi then
          match implPiToGoldPi.getD (v - 1) none with
          | some gp => UInt32.ofNat (2 * (gp + 1))
          | none => deadU
        else if v ≤ w.nPi + w.nFlop then
          UInt32.ofNat (2 * (goldI + 1 + (v - w.nPi - 1)))
        else wMap.getD (v - (w.nPi + w.nFlop + 1)) deadU
      if base == deadU then deadU else base ^^^ pol
  for k in [0:w.nAnd] do
    if !active[k]! then
      wToGImpl := wToGImpl.push deadU
      gateMap := gateMap.push deadU
    else
      let (a, b) := w.ands.getD k (0, 0)
      let la := evalPre wToGImpl a
      let lb := evalPre wToGImpl b
      if la == deadU || lb == deadU then
        .error s!"emitElabToMiterWitnessFromRemapBA: active gate {k} reads dead input"
      let gLit : UInt32 :=
        if la == 0 || lb == 0 || la == (lb ^^^ 1) then 0
        else if la == 1 then lb
        else if lb == 1 || la == lb then la
        else
          match gImplStrash.get? (normAndPair (la, lb)) with
          | some idx => UInt32.ofNat (gImplBase + 2 * idx)
          | none => deadU
      if gLit == deadU then
        .error s!"emitElabToMiterWitnessFromRemapBA: missing gImpl gate for w.ands[{k}]"
      wToGImpl := wToGImpl.push gLit
      gateMap := gateMap.push (mapGImplLitToOrig gLit)
  let m : ElabToMiterMap :=
    { nPi := w.nPi, nFlop := w.nFlop, nConnPo := poMap.size, nAnd := w.nAnd
    , piMap := piMap, flopMap := flopMap, poMap := poMap, gateMap := gateMap }
  .ok (m, fastEncodeElabToMiterMapBA m)

end

/-! ## 2. Structural Correspondence Proof (`emitElabAigWitness_matches`, `<= std3`) -/

private def OpsSat (ops : Array ElabPrimOp) (env : NetId → Bool) : Prop :=
  ∀ op ∈ ops.toList, env op.outId = op.eval env

private def OpsExt (st1 st2 : EmitSt) : Prop :=
  st2.const0Id = st1.const0Id ∧ st2.const1Id = st1.const1Id ∧
  ∀ op ∈ st1.ops.toList, op ∈ st2.ops.toList

private theorem opsExt_refl (st : EmitSt) : OpsExt st st :=
  ⟨rfl, rfl, fun _ h => h⟩

private theorem opsExt_trans {a b c : EmitSt} (h1 : OpsExt a b) (h2 : OpsExt b c) : OpsExt a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun op hop => h2.2.2 op (h1.2.2 op hop)⟩

private theorem opsSat_of_ext {st1 st2 : EmitSt} {env : NetId → Bool}
    (hext : OpsExt st1 st2) (hsat : OpsSat st2.ops env) : OpsSat st1.ops env :=
  fun op hop => hsat op (hext.2.2 op hop)

private theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem array_getD_push_eq {α : Type} (xs : Array α) (x d : α) (idx : Nat)
    (h : xs.size = idx) : (xs.push x).getD idx d = x := by
  subst h; simp [Array.getD]

private theorem array_getD_push_lt {α : Type} (xs : Array α) (x d : α) (j : Nat)
    (h : j < xs.size) : (xs.push x).getD j d = xs.getD j d := by
  simp [Array.getD, h, Array.getElem_push_lt]
  intro hge; omega

private theorem mem_toList_push {α : Type} (xs : Array α) (x : α) :
    x ∈ (xs.push x).toList ∧ ∀ y ∈ xs.toList, y ∈ (xs.push x).toList :=
  ⟨by simp [Array.toList_push], fun y hy => by simp [Array.toList_push, hy]⟩

private theorem emitBindNet_ops (st : EmitSt) (target : Option NetId) (lit : UInt32) :
    (emitBindNet st target lit).1.ops = st.ops ∧
    (emitBindNet st target lit).1.const0Id = st.const0Id ∧
    (emitBindNet st target lit).1.const1Id = st.const1Id ∧
    (∀ outId, target = some outId → (emitBindNet st target lit).2 = outId) := by
  cases target with
  | none => exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
  | some outId => exact ⟨rfl, rfl, rfl, fun _ h => by cases h; rfl⟩

private theorem emitConstOp_spec (st : EmitSt) (target : Option NetId) (b : Bool) :
    let r := emitConstOp st target b
    OpsExt st r.1 ∧
    (∀ outId, target = some outId → r.2 = outId) ∧
    ∀ env, OpsSat r.1.ops env → env r.2 = b := by
  dsimp only [emitConstOp]
  have hb := emitBindNet_ops st target (if b then 1 else 0)
  have hp := mem_toList_push (emitBindNet st target (if b then 1 else 0)).1.ops
    ⟨(emitBindNet st target (if b then 1 else 0)).2, 0,
      (if b then (1 : UInt32) else 0).toNat, 0⟩
  refine ⟨⟨hb.2.1, hb.2.2.1, fun op hop => hp.2 op (hb.1.symm ▸ hop)⟩, hb.2.2.2, fun env hsat => ?_⟩
  have h := hsat _ hp.1
  cases b <;> simpa [ElabPrimOp.eval] using h

private theorem emitCopyNotOp_spec (st : EmitSt) (target : Option NetId) (aId : NetId)
    (inv : Bool) :
    let r := emitCopyNotOp st target aId inv
    OpsExt st r.1 ∧
    (∀ outId, target = some outId → r.2 = outId) ∧
    ∀ env, OpsSat r.1.ops env → env r.2 = (env aId ^^ inv) := by
  dsimp only [emitCopyNotOp]
  let lit := if inv then st.netToLit.getD aId 0 ^^^ 1 else st.netToLit.getD aId 0
  have hb := emitBindNet_ops st target lit
  have hp := mem_toList_push (emitBindNet st target lit).1.ops
    ⟨(emitBindNet st target lit).2, 1, aId, if inv then 1 else 0⟩
  refine ⟨⟨hb.2.1, hb.2.2.1, fun op hop => hp.2 op (hb.1.symm ▸ hop)⟩, hb.2.2.2, fun env hsat => ?_⟩
  have h := hsat _ hp.1
  dsimp only [lit] at h
  cases inv <;> simpa [ElabPrimOp.eval] using h

private theorem emitAndOp_spec {st st' : EmitSt} {target : Option NetId} {aId bId outId : NetId}
    (h : emitAndOp st target aId bId = .ok (st', outId)) :
    OpsExt st st' ∧
    (∀ t, target = some t → outId = t) ∧
    ∀ env, OpsSat st'.ops env → env outId = (env aId && env bId) := by
  unfold emitAndOp at h
  obtain ⟨⟨g1, lit⟩, _, h⟩ := except_bind_ok h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have hb := emitBindNet_ops { st with g := g1 } target lit
  have hp := mem_toList_push (emitBindNet { st with g := g1 } target lit).1.ops
    ⟨(emitBindNet { st with g := g1 } target lit).2, 2, aId, bId⟩
  refine ⟨⟨hb.2.1, hb.2.2.1, fun op hop => hp.2 op (hb.1.symm ▸ hop)⟩, hb.2.2.2,
    fun env hsat => ?_⟩
  simpa [ElabPrimOp.eval] using hsat _ hp.1

private theorem emitOrOp_spec {st st' : EmitSt} {target : Option NetId} {aId bId outId : NetId}
    (h : emitOrOp st target aId bId = .ok (st', outId)) :
    OpsExt st st' ∧
    (∀ t, target = some t → outId = t) ∧
    ∀ env, OpsSat st'.ops env → env outId = (env aId || env bId) := by
  unfold emitOrOp at h
  obtain ⟨⟨g1, lit⟩, _, h⟩ := except_bind_ok h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have hb := emitBindNet_ops { st with g := g1 } target lit
  have hp := mem_toList_push (emitBindNet { st with g := g1 } target lit).1.ops
    ⟨(emitBindNet { st with g := g1 } target lit).2, 3, aId, bId⟩
  refine ⟨⟨hb.2.1, hb.2.2.1, fun op hop => hp.2 op (hb.1.symm ▸ hop)⟩, hb.2.2.2,
    fun env hsat => ?_⟩
  simpa [ElabPrimOp.eval] using hsat _ hp.1

private theorem emitXorOp_spec {st st' : EmitSt} {target : Option NetId} {aId bId outId : NetId}
    (h : emitXorOp st target aId bId = .ok (st', outId)) :
    OpsExt st st' ∧
    (∀ t, target = some t → outId = t) ∧
    ∀ env, OpsSat st'.ops env → env outId = (env aId ^^ env bId) := by
  unfold emitXorOp at h
  obtain ⟨⟨st1, idAb⟩, h1, h⟩ := except_bind_ok h
  have s1 := emitAndOp_spec h1
  rcases h2 : emitCopyNotOp st1 none aId true with ⟨st2, idNa⟩
  have s2 := emitCopyNotOp_spec st1 none aId true; rw [h2] at s2
  rcases h3 : emitCopyNotOp st2 none bId true with ⟨st3, idNb⟩
  have s3 := emitCopyNotOp_spec st2 none bId true; rw [h3] at s3
  dsimp only at h; rw [h2, h3] at h; dsimp only at h
  obtain ⟨⟨st4, idNanb⟩, h4, h⟩ := except_bind_ok h
  have s4 := emitAndOp_spec h4
  rcases h5 : emitCopyNotOp st4 none idAb true with ⟨st5, idNab⟩
  have s5 := emitCopyNotOp_spec st4 none idAb true; rw [h5] at s5
  rcases h6 : emitCopyNotOp st5 none idNanb true with ⟨st6, idNnanb⟩
  have s6 := emitCopyNotOp_spec st5 none idNanb true; rw [h6] at s6
  dsimp only at h; rw [h5, h6] at h; dsimp only at h
  have s7 := emitAndOp_spec h
  have e67 := opsExt_trans s6.1 s7.1
  have e57 := opsExt_trans s5.1 e67
  have e47 := opsExt_trans s4.1 e57
  have e37 := opsExt_trans s3.1 e47
  have e27 := opsExt_trans s2.1 e37
  refine ⟨opsExt_trans s1.1 e27, s7.2.1, fun env hsat => ?_⟩
  have v7 := s7.2.2 env hsat
  have v6 := s6.2.2 env (opsSat_of_ext s7.1 hsat)
  have v5 := s5.2.2 env (opsSat_of_ext e67 hsat)
  have v4 := s4.2.2 env (opsSat_of_ext e57 hsat)
  have v3 := s3.2.2 env (opsSat_of_ext e47 hsat)
  have v2 := s2.2.2 env (opsSat_of_ext e37 hsat)
  have v1 := s1.2.2 env (opsSat_of_ext e27 hsat)
  rw [v7, v5, v6, v1, v4, v2, v3]
  cases env aId <;> cases env bId <;> rfl

private theorem emitIteOp_spec {st st' : EmitSt} {target : Option NetId}
    {cId tId fId outId : NetId}
    (h : emitIteOp st target cId tId fId = .ok (st', outId)) :
    OpsExt st st' ∧
    (∀ t, target = some t → outId = t) ∧
    ∀ env, OpsSat st'.ops env → env outId = (if env cId then env tId else env fId) := by
  unfold emitIteOp at h
  obtain ⟨⟨st1, idCt⟩, h1, h⟩ := except_bind_ok h
  have s1 := emitAndOp_spec h1
  rcases h2 : emitCopyNotOp st1 none cId true with ⟨st2, idNc⟩
  have s2 := emitCopyNotOp_spec st1 none cId true; rw [h2] at s2
  dsimp only at h; rw [h2] at h; dsimp only at h
  obtain ⟨⟨st3, idNcf⟩, h3, h⟩ := except_bind_ok h
  have s3 := emitAndOp_spec h3
  have s4 := emitOrOp_spec h
  have e34 := opsExt_trans s3.1 s4.1
  have e24 := opsExt_trans s2.1 e34
  refine ⟨opsExt_trans s1.1 e24, s4.2.1, fun env hsat => ?_⟩
  have v4 := s4.2.2 env hsat
  have v3 := s3.2.2 env (opsSat_of_ext s4.1 hsat)
  have v2 := s2.2.2 env (opsSat_of_ext e34 hsat)
  have v1 := s1.2.2 env (opsSat_of_ext e24 hsat)
  rw [v4, v1, v3, v2]
  cases env cId <;> cases env tId <;> cases env fId <;> rfl

private theorem emitNetSigId_eval (st : EmitSt) (s : NetSig) (env : NetId → Bool)
    (h0 : env st.const0Id = false) (h1 : env st.const1Id = true) :
    env (emitNetSigId st s) = s.eval env := by
  cases s with
  | const b => cases b <;> simp [emitNetSigId, NetSig.eval, h0, h1]
  | net id => rfl

private theorem emitCombExpr_spec (e : CombNetExpr) {st st' : EmitSt}
    {target : Option NetId} {outId : NetId}
    (h : emitCombExpr st target e = .ok (st', outId)) :
    OpsExt st st' ∧
    (∀ t, target = some t → outId = t) ∧
    ∀ env, env st.const0Id = false → env st.const1Id = true →
      OpsSat st'.ops env → env outId = e.eval env := by
  induction e generalizing st st' target outId with
  | const b =>
    unfold emitCombExpr at h
    cases target with
    | some t =>
      dsimp only at h
      rcases hc : emitConstOp st (some t) b with ⟨stC, idC⟩
      have s := emitConstOp_spec st (some t) b; rw [hc] at s h
      cases h
      exact ⟨s.1, s.2.1, fun env _ _ hsat => s.2.2 env hsat⟩
    | none =>
      dsimp only at h; cases h
      refine ⟨opsExt_refl st, (fun _ ht => by cases ht), fun env h0 h1 _ => ?_⟩
      cases b <;> simp [CombNetExpr.eval, h0, h1]
  | net id =>
    unfold emitCombExpr at h
    cases target with
    | some t =>
      dsimp only at h
      rcases hc : emitCopyNotOp st (some t) id false with ⟨stC, idC⟩
      have s := emitCopyNotOp_spec st (some t) id false; rw [hc] at s h
      cases h
      exact ⟨s.1, s.2.1, fun env _ _ hsat => by simpa [CombNetExpr.eval] using s.2.2 env hsat⟩
    | none =>
      dsimp only at h; cases h
      exact ⟨opsExt_refl st, (fun _ ht => by cases ht), fun _ _ _ _ => rfl⟩
  | not e ih =>
    unfold emitCombExpr at h
    obtain ⟨⟨st1, aId⟩, h1, h⟩ := except_bind_ok h
    dsimp only at h
    rcases h2 : emitCopyNotOp st1 target aId true with ⟨st2, rId⟩
    have s1 := ih h1
    have s2 := emitCopyNotOp_spec st1 target aId true; rw [h2] at s2 h
    cases h
    refine ⟨opsExt_trans s1.1 s2.1, s2.2.1, fun env h0 h1' hsat => ?_⟩
    rw [s2.2.2 env hsat, s1.2.2 env h0 h1' (opsSat_of_ext s2.1 hsat)]
    simp [CombNetExpr.eval]
  | and a b iha ihb =>
    unfold emitCombExpr at h
    obtain ⟨⟨st1, aId⟩, h1, h⟩ := except_bind_ok h
    obtain ⟨⟨st2, bId⟩, h2, h⟩ := except_bind_ok h
    have s1 := iha h1; have s2 := ihb h2; have s3 := emitAndOp_spec h
    refine ⟨opsExt_trans s1.1 (opsExt_trans s2.1 s3.1), s3.2.1, fun env h0 h1' hsat => ?_⟩
    rw [s3.2.2 env hsat,
        s1.2.2 env h0 h1' (opsSat_of_ext (opsExt_trans s2.1 s3.1) hsat),
        s2.2.2 env (s1.1.1.symm ▸ h0) (s1.1.2.1.symm ▸ h1') (opsSat_of_ext s3.1 hsat)]
    rfl
  | or a b iha ihb =>
    unfold emitCombExpr at h
    obtain ⟨⟨st1, aId⟩, h1, h⟩ := except_bind_ok h
    obtain ⟨⟨st2, bId⟩, h2, h⟩ := except_bind_ok h
    have s1 := iha h1; have s2 := ihb h2; have s3 := emitOrOp_spec h
    refine ⟨opsExt_trans s1.1 (opsExt_trans s2.1 s3.1), s3.2.1, fun env h0 h1' hsat => ?_⟩
    rw [s3.2.2 env hsat,
        s1.2.2 env h0 h1' (opsSat_of_ext (opsExt_trans s2.1 s3.1) hsat),
        s2.2.2 env (s1.1.1.symm ▸ h0) (s1.1.2.1.symm ▸ h1') (opsSat_of_ext s3.1 hsat)]
    rfl
  | xor a b iha ihb =>
    unfold emitCombExpr at h
    obtain ⟨⟨st1, aId⟩, h1, h⟩ := except_bind_ok h
    obtain ⟨⟨st2, bId⟩, h2, h⟩ := except_bind_ok h
    have s1 := iha h1; have s2 := ihb h2; have s3 := emitXorOp_spec h
    refine ⟨opsExt_trans s1.1 (opsExt_trans s2.1 s3.1), s3.2.1, fun env h0 h1' hsat => ?_⟩
    rw [s3.2.2 env hsat,
        s1.2.2 env h0 h1' (opsSat_of_ext (opsExt_trans s2.1 s3.1) hsat),
        s2.2.2 env (s1.1.1.symm ▸ h0) (s1.1.2.1.symm ▸ h1') (opsSat_of_ext s3.1 hsat)]
    rfl
  | ite c t f ihc iht ihf =>
    unfold emitCombExpr at h
    obtain ⟨⟨st1, cId⟩, h1, h⟩ := except_bind_ok h
    obtain ⟨⟨st2, tId⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨⟨st3, fId⟩, h3, h⟩ := except_bind_ok h
    have s1 := ihc h1; have s2 := iht h2; have s3 := ihf h3; have s4 := emitIteOp_spec h
    have e12 := opsExt_trans s1.1 s2.1
    have e24 := opsExt_trans s2.1 (opsExt_trans s3.1 s4.1)
    refine ⟨opsExt_trans s1.1 e24, s4.2.1, fun env h0 h1' hsat => ?_⟩
    rw [s4.2.2 env hsat,
        s1.2.2 env h0 h1' (opsSat_of_ext e24 hsat),
        s2.2.2 env (s1.1.1.symm ▸ h0) (s1.1.2.1.symm ▸ h1')
          (opsSat_of_ext (opsExt_trans s3.1 s4.1) hsat),
        s3.2.2 env (e12.1.symm ▸ h0) (e12.2.1.symm ▸ h1') (opsSat_of_ext s4.1 hsat)]
    rfl

private theorem emitDrivers_spec (ds : List CombNetDriver) {st st' : EmitSt}
    (h : emitDrivers st ds = .ok st') :
    OpsExt st st' ∧
    ∀ env, env st.const0Id = false → env st.const1Id = true →
      OpsSat st'.ops env → ∀ d ∈ ds, env d.outId = d.expr.eval env := by
  induction ds generalizing st with
  | nil =>
    simp only [emitDrivers, Except.ok.injEq] at h; subst h
    exact ⟨opsExt_refl _, fun _ _ _ _ _ hm => by cases hm⟩
  | cons d ds ih =>
    unfold emitDrivers at h
    obtain ⟨⟨st1, outId⟩, h1, h⟩ := except_bind_ok h
    have s1 := emitCombExpr_spec d.expr h1
    have s2 := ih h
    refine ⟨opsExt_trans s1.1 s2.1, fun env h0 h1' hsat x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hEq := s1.2.1 x.outId rfl
      rw [← hEq]; exact s1.2.2 env h0 h1' (opsSat_of_ext s2.1 hsat)
    · exact s2.2 env (s1.1.1.symm ▸ h0) (s1.1.2.1.symm ▸ h1') hsat x hmem

private theorem emitEnable_spec {st st' : EmitSt} {e : ElabEnable} {outId : NetId}
    (h : emitEnable st e = .ok (st', outId)) :
    OpsExt st st' ∧
    ∀ env, env st.const0Id = false → env st.const1Id = true →
      OpsSat st'.ops env → env outId = e.eval env := by
  unfold emitEnable at h
  let p1 := if e.enActive then (st, emitNetSigId st e.enSig)
            else emitCopyNotOp st none (emitNetSigId st e.enSig) true
  have s1 : OpsExt st p1.1 ∧ ∀ env, env st.const0Id = false → env st.const1Id = true →
      OpsSat p1.1.ops env → env p1.2 = (e.enSig.eval env == e.enActive) := by
    dsimp only [p1]
    cases hAct : e.enActive
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have s := emitCopyNotOp_spec st none (emitNetSigId st e.enSig) true
      refine ⟨s.1, fun env h0 h1 hsat => ?_⟩
      rw [s.2.2 env hsat, emitNetSigId_eval st e.enSig env h0 h1]
      cases e.enSig.eval env <;> rfl
    · simp only [↓reduceIte]
      refine ⟨opsExt_refl st, fun env h0 h1 _ => ?_⟩
      rw [emitNetSigId_eval st e.enSig env h0 h1]
      cases e.enSig.eval env <;> rfl
  change (match e.teSig? with
    | none => Except.ok (p1.1, p1.2)
    | some ts => emitOrOp p1.1 none p1.2 (emitNetSigId p1.1 ts)) = .ok (st', outId) at h
  cases hte : e.teSig? with
  | none =>
    simp only [hte, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨s1.1, fun env h0 h1 hsat => ?_⟩
    simpa [ElabEnable.eval, hte] using s1.2 env h0 h1 hsat
  | some ts =>
    simp only [hte] at h
    have s2 := emitOrOp_spec h
    refine ⟨opsExt_trans s1.1 s2.1, fun env h0 h1 hsat => ?_⟩
    rw [s2.2.2 env hsat, s1.2 env h0 h1 (opsSat_of_ext s2.1 hsat),
        emitNetSigId_eval p1.1 ts env (s1.1.1.symm ▸ h0) (s1.1.2.1.symm ▸ h1)]
    simp [ElabEnable.eval, hte]

private theorem emitEnableList_spec (es : List ElabEnable) {st st' : EmitSt} {outId : NetId}
    (h : emitEnableList st es = .ok (st', outId)) :
    OpsExt st st' ∧
    ∀ env, env st.const0Id = false → env st.const1Id = true →
      OpsSat st'.ops env → env outId = es.all (ElabEnable.eval env) := by
  induction es generalizing st st' outId with
  | nil =>
    simp only [emitEnableList, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨opsExt_refl _, fun _ _ h1 _ => h1⟩
  | cons e es ih =>
    unfold emitEnableList at h
    obtain ⟨⟨st1, leId⟩, h1, h⟩ := except_bind_ok h
    obtain ⟨⟨st2, lesId⟩, h2, h⟩ := except_bind_ok h
    have s1 := emitEnable_spec h1; have s2 := ih h2; have s3 := emitAndOp_spec h
    refine ⟨opsExt_trans s1.1 (opsExt_trans s2.1 s3.1), fun env h0 h1' hsat => ?_⟩
    rw [s3.2.2 env hsat,
        s1.2 env h0 h1' (opsSat_of_ext (opsExt_trans s2.1 s3.1) hsat),
        s2.2 env (s1.1.1.symm ▸ h0) (s1.1.2.1.symm ▸ h1') (opsSat_of_ext s3.1 hsat)]
    rfl

private theorem emitSigActive_spec (st : EmitSt) (sig? : Option NetSig) (active : Bool) :
    let r := emitSigActive st sig? active
    OpsExt st r.1 ∧
    ∀ env, env st.const0Id = false → env st.const1Id = true →
      OpsSat r.1.ops env →
      env r.2 = match sig? with | none => false | some s => s.eval env == active := by
  cases sig? with
  | none => exact ⟨opsExt_refl st, fun _ h0 _ _ => h0⟩
  | some s =>
    cases active
    · have s1 := emitCopyNotOp_spec st none (emitNetSigId st s) true
      refine ⟨s1.1, fun env h0 h1 hsat => ?_⟩
      have hv := s1.2.2 env hsat
      rw [emitNetSigId_eval st s env h0 h1] at hv
      change env (emitCopyNotOp st none (emitNetSigId st s) true).2 = (s.eval env == false)
      rw [hv]; cases s.eval env <;> rfl
    · refine ⟨opsExt_refl st, fun env h0 h1 _ => ?_⟩
      change env (emitNetSigId st s) = (s.eval env == true)
      rw [emitNetSigId_eval st s env h0 h1]
      cases s.eval env <;> rfl

private theorem emitOptOverrideOp_spec (kind target : ResetKind) {st st' : EmitSt}
    {condId valId fallId outId : NetId}
    (h : emitOptOverrideOp kind target st condId valId fallId = .ok (st', outId)) :
    OpsExt st st' ∧
    ∀ env, OpsSat st'.ops env →
      env outId = if kind == target && env condId then env valId else env fallId := by
  unfold emitOptOverrideOp at h
  by_cases hk : (kind == target) = true
  · simp only [hk, ↓reduceIte] at h
    have s := emitIteOp_spec h
    refine ⟨s.1, fun env hsat => by simp [hk, s.2.2 env hsat]⟩
  · have hkf : (kind == target) = false := Bool.eq_false_iff.mpr hk
    simp only [hkf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨opsExt_refl _, fun _ _ => by simp [hkf]⟩

private theorem emitFlopNext_spec {st st' : EmitSt} {f : ElabFlop} {nextId : NetId}
    (h : emitFlopNext st f = .ok (st', nextId)) :
    OpsExt st st' ∧
    ∀ env, env st.const0Id = false → env st.const1Id = true →
      OpsSat st'.ops env → env nextId = evalFlopNext true env f (env f.qId) := by
  unfold emitFlopNext at h
  obtain ⟨⟨st1, effEnId⟩, h1, h⟩ := except_bind_ok h
  have s1 := emitEnableList_spec f.enConds h1
  let p2 := emitSigActive st1 f.rst.sig? f.rst.active
  have s2 := emitSigActive_spec st1 f.rst.sig? f.rst.active
  let p3 := emitSigActive p2.1 f.rst.setSig? f.rst.setActive
  have s3 := emitSigActive_spec p2.1 f.rst.setSig? f.rst.setActive
  let rVal := if f.rst.resetVal then p3.1.const1Id else p3.1.const0Id
  let sVal := if f.rst.setVal then p3.1.const1Id else p3.1.const0Id
  obtain ⟨⟨st4, d1Id⟩, h4, h⟩ := except_bind_ok h
  obtain ⟨⟨st5, syncId⟩, h5, h⟩ := except_bind_ok h
  obtain ⟨⟨st6, clkId⟩, h6, h⟩ := except_bind_ok h
  obtain ⟨⟨st7, afterAsyncSetId⟩, h7, h⟩ := except_bind_ok h
  have s4 := emitOptOverrideOp_spec f.rst.setKind .sync h4
  have s5 := emitOptOverrideOp_spec f.rst.kind .sync h5
  have s6 := emitIteOp_spec h6
  have s7 := emitOptOverrideOp_spec f.rst.setKind .async h7
  have s8 := emitOptOverrideOp_spec f.rst.kind .async h
  have e68 := opsExt_trans s6.1 (opsExt_trans s7.1 s8.1)
  have e48 := opsExt_trans s4.1 (opsExt_trans s5.1 e68)
  have e28 := opsExt_trans s2.1 (opsExt_trans s3.1 e48)
  have e18 := opsExt_trans s1.1 e28
  have e12 := opsExt_trans s1.1 s2.1
  have e13 := opsExt_trans e12 s3.1
  refine ⟨e18, fun env h0 h1' hsat => ?_⟩
  have h0_1 : env st1.const0Id = false := s1.1.1.symm ▸ h0
  have h1_1 : env st1.const1Id = true := s1.1.2.1.symm ▸ h1'
  have h0_2 : env p2.1.const0Id = false := e12.1.symm ▸ h0
  have h1_2 : env p2.1.const1Id = true := e12.2.1.symm ▸ h1'
  have h0_3 : env p3.1.const0Id = false := e13.1.symm ▸ h0
  have h1_3 : env p3.1.const1Id = true := e13.2.1.symm ▸ h1'
  have hrVal : env rVal = f.rst.resetVal := by
    dsimp only [rVal]; cases f.rst.resetVal <;> simp [h0_3, h1_3]
  have hsVal : env sVal = f.rst.setVal := by
    dsimp only [sVal]; cases f.rst.setVal <;> simp [h0_3, h1_3]
  have vEn := s1.2 env h0 h1' (opsSat_of_ext e28 hsat)
  have vRst := s2.2 env h0_1 h1_1 (opsSat_of_ext (opsExt_trans s3.1 e48) hsat)
  have vSet := s3.2 env h0_2 h1_2 (opsSat_of_ext e48 hsat)
  have vD := emitNetSigId_eval st f.dSig env h0 h1'
  have v4 := s4.2 env (opsSat_of_ext (opsExt_trans s5.1 e68) hsat)
  have v5 := s5.2 env (opsSat_of_ext e68 hsat)
  have v6 := s6.2.2 env (opsSat_of_ext (opsExt_trans s7.1 s8.1) hsat)
  have v7 := s7.2 env (opsSat_of_ext s8.1 hsat)
  have v8 := s8.2 env hsat
  change env nextId = _
  rw [v8, v7, v6, v5, v4]
  change (if (f.rst.kind == .async && env p2.2) = true then env rVal else
    if (f.rst.setKind == .async && env p3.2) = true then env sVal else
    if env effEnId = true then
      (if (f.rst.kind == .sync && env p2.2) = true then env rVal else
        if (f.rst.setKind == .sync && env p3.2) = true then env sVal else
          env (emitNetSigId st f.dSig))
    else env f.qId) = _
  rw [hrVal, hsVal, vD, vEn, vRst, vSet]
  unfold evalFlopNext
  cases f.rst.kind <;> cases f.rst.setKind <;>
    cases f.rst.sig? <;> cases f.rst.setSig? <;> simp

private theorem emitFlopsAux_spec (flops : Array ElabFlop) (idx : Nat)
    {st st' : EmitSt} {qIds nextIds qOut nextOut : Array Nat}
    {nextLits nextLitsOut : Array UInt32}
    (hqSz : qIds.size = idx) (hnSz : nextIds.size = idx) (hlSz : nextLits.size = idx)
    (hIdxLe : idx ≤ flops.size)
    (hPrevQ : ∀ j, (hj : j < idx) → qIds.getD j 0 = (flops[j]'(by omega)).qId)
    (hPrevN : ∀ env, env st.const0Id = false → env st.const1Id = true → OpsSat st.ops env →
      ∀ j, (hj : j < idx) →
        env (nextIds.getD j 0) = evalFlopNext true env (flops[j]'(by omega))
          (env (flops[j]'(by omega)).qId))
    (h : emitFlopsAux st flops idx qIds nextIds nextLits = .ok (st', qOut, nextOut, nextLitsOut)) :
    OpsExt st st' ∧
    qOut.size = flops.size ∧ nextOut.size = flops.size ∧ nextLitsOut.size = flops.size ∧
    (∀ j : Fin flops.size, qOut.getD j.val 0 = flops[j].qId) ∧
    (∀ env, env st.const0Id = false → env st.const1Id = true → OpsSat st'.ops env →
      ∀ j : Fin flops.size,
        env (nextOut.getD j.val 0) = evalFlopNext true env flops[j] (env flops[j].qId)) := by
  unfold emitFlopsAux at h
  split at h
  · next hlt =>
    obtain ⟨⟨st1, nextId⟩, hf, h⟩ := except_bind_ok h
    have sf := emitFlopNext_spec hf
    have hRec := emitFlopsAux_spec flops (idx + 1)
      (by simp [hqSz]) (by simp [hnSz]) (by simp [hlSz]) (by omega)
      (fun j hj => by
        by_cases he : j = idx
        · subst j; exact array_getD_push_eq qIds flops[idx].qId 0 idx hqSz
        · have hlt' : j < idx := by omega
          rw [array_getD_push_lt qIds flops[idx].qId 0 j (by omega)]
          exact hPrevQ j hlt')
      (fun env h0 h1 hsat j hj => by
        by_cases he : j = idx
        · subst j
          rw [array_getD_push_eq nextIds nextId 0 idx hnSz]
          exact sf.2 env (sf.1.1 ▸ h0) (sf.1.2.1 ▸ h1) hsat
        · have hlt' : j < idx := by omega
          rw [array_getD_push_lt nextIds nextId 0 j (by omega)]
          exact hPrevN env (sf.1.1 ▸ h0) (sf.1.2.1 ▸ h1) (opsSat_of_ext sf.1 hsat) j hlt')
      h
    refine ⟨opsExt_trans sf.1 hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1,
      fun env h0 h1 hsat => hRec.2.2.2.2.2 env (sf.1.1.symm ▸ h0) (sf.1.2.1.symm ▸ h1) hsat⟩
  · next hge =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨opsExt_refl _, by omega, by omega, by omega,
      fun j => hPrevQ j.val (by omega),
      fun env h0 h1 hsat j => hPrevN env h0 h1 hsat j.val (by omega)⟩
termination_by flops.size - idx

private theorem emitPosAux_spec (st : EmitSt) (poSigs : Array NetSig) (idx : Nat)
    (poIds : Array Nat) (poLits : Array UInt32)
    (hiSz : poIds.size = idx) (hlSz : poLits.size = idx) (hIdxLe : idx ≤ poSigs.size)
    (hPrev : ∀ k, (hk : k < idx) →
      poIds.getD k 0 = emitNetSigId st (poSigs[k]'(by omega))) :
    let r := emitPosAux st poSigs idx poIds poLits
    r.1.size = poSigs.size ∧ r.2.size = poSigs.size ∧
    ∀ k : Fin poSigs.size, r.1.getD k.val 0 = emitNetSigId st poSigs[k] := by
  unfold emitPosAux
  split
  · next hlt =>
    exact emitPosAux_spec st poSigs (idx + 1)
      (poIds.push (emitNetSigId st poSigs[idx]))
      (poLits.push (st.netToLit.getD (emitNetSigId st poSigs[idx]) 0))
      (by simp [hiSz]) (by simp [hlSz]) (by omega)
      (fun k hk => by
        by_cases he : k = idx
        · subst k; exact array_getD_push_eq poIds (emitNetSigId st poSigs[idx]) 0 idx hiSz
        · have hlt' : k < idx := by omega
          rw [array_getD_push_lt poIds (emitNetSigId st poSigs[idx]) 0 k (by omega)]
          exact hPrev k hlt')
  · next hge =>
    dsimp only
    exact ⟨by omega, by omega, fun k => hPrev k.val (by omega)⟩
termination_by poSigs.size - idx

public section

/-- **Structural Correspondence Theorem (`<= std3`):**
Whenever `emitElabAigWitness nl = .ok (g, w)`, the emitted `ELAG` v1 witness `w` structurally
matches `nl` (`ElabWireMatchesNetlist nl w`, feeding `checkElabAigWire_elabNetlist_sound` directly)
and `g = w.toAigerSeq`. -/
theorem emitElabAigWitness_matches {nl : ElabNetlist} {g : AigerSeq} {w : ElabAigWire}
    (h : emitElabAigWitness nl = .ok (g, w)) :
    ElabWireMatchesNetlist nl w ∧ g = w.toAigerSeq := by
  unfold emitElabAigWitness at h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  obtain ⟨st1, hd, h⟩ := except_bind_ok h
  obtain ⟨⟨st2, flopQIds, flopNextIds, flopNextLits⟩, hf, h⟩ := except_bind_ok h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have sd := emitDrivers_spec nl.drivers hd
  have sf := emitFlopsAux_spec nl.flops 0 rfl rfl rfl (Nat.zero_le _)
    (fun _ hj => by omega) (fun _ _ _ _ _ hj => by omega) hf
  have sp := emitPosAux_spec st2 nl.poSigs 0
    (Array.mkEmpty nl.poSigs.size) (Array.mkEmpty nl.poSigs.size)
    rfl rfl (Nat.zero_le _) (fun _ hk => by omega)
  have e02 := opsExt_trans sd.1 sf.1
  have hConsts : ∀ env, OpsSat st2.ops env →
      env (initEmitSt nl).const0Id = false ∧ env (initEmitSt nl).const1Id = true := by
    intro env hsat
    have hsat0 := opsSat_of_ext e02 hsat
    have h0 := hsat0 ⟨(initEmitSt nl).const0Id, 0, 0, 0⟩ (by simp [initEmitSt])
    have h1 := hsat0 ⟨(initEmitSt nl).const1Id, 0, 1, 0⟩ (by simp [initEmitSt])
    exact ⟨by simpa [ElabPrimOp.eval] using h0, by simpa [ElabPrimOp.eval] using h1⟩
  refine ⟨?_, rfl⟩
  exact
    { nPi_eq := rfl
    , nFlop_eq := rfl
    , nPo_eq := rfl
    , pi_eq := fun i => by simp [Array.getD, i.isLt]
    , flopQ_eq := sf.2.2.2.2.1
    , drivers_of_ops := fun env hsat =>
        let ⟨h0, h1⟩ := hConsts env hsat
        sd.2 env h0 h1 (opsSat_of_ext sf.1 hsat)
    , flops_of_ops := fun env hsat =>
        let ⟨h0, h1⟩ := hConsts env hsat
        sf.2.2.2.2.2 env (sd.1.1.symm ▸ h0) (sd.1.2.1.symm ▸ h1) hsat
    , pos_of_ops := fun env hsat k => by
        let ⟨h0, h1⟩ := hConsts env hsat
        have hpk := sp.2.2 k
        dsimp only at hpk ⊢
        rw [hpk]
        exact emitNetSigId_eval st2 nl.poSigs[k] env (e02.1.symm ▸ h0) (e02.2.1.symm ▸ h1) }

#assert_std3 emitElabAigWitness_matches

end

end LeanQbe.T.Examples.Cec.ElabAigNative
