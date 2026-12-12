/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec
public import LeanQbe.T.Examples.Cpc.Ref.Validate
public import LeanQbe.T.Examples.Cpc.Stage1.HashCons
public import LeanQbe.T.Examples.Cpc.Stage1.CpcParse
public import LeanQbe.T.Examples.Cpc.Stage1.Holes
public import LeanQbe.T.Examples.Cpc.Stage1.Lower

/-!
# CPC Stage-1 `CPC1` 16-Byte Binary Emitter (`Cpc.Stage1.Emit`)

Partitions a `LoweredProof` into closed `PROB` (`"CPC1"`) and `CERT` (`"CPCP"`) buffers
and serializes exact 16-byte canonical `Cpc.Wire.Opcodes` records matching Ruling 2:
1. Iterative `O(V + E)` downward closure for `PROB` (`O(1)` C stack depth, preserving
   topological `child < self` ordering via monotone two-bucket index assignment).
2. Canonical `Cpc.Wire.{Format,Opcodes,Codec}` headers, records, and 8-byte alignment.
3. End-to-end entrypoints (`compileCpcBytes`, `compileCpcString`) plus `validateCpc1Bytes`
   delegating directly to `Cpc.Ref.Validate.validateStructuralBytes` (zero duplicate validator).
-/

set_option autoImplicit false
set_option genSizeOf false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- Complete compiled `CPC1` output produced by Stage 1. -/
public structure CompiledCpc1 where
  prob : ByteArray
  in0 : ByteArray
  cert : ByteArray
  nCommands : Nat
  nSortsProb : Nat
  nSortsCert : Nat
  nSymsProb : Nat
  nSymsCert : Nat
  nNodesProb : Nat
  nNodesCert : Nat
  nAsserts : Nat
  nLemmas : Nat
  nSteps : Nat
  stepWords : Nat
  maxDepth : Nat
  endsInFalse : Bool
  stats : HolesStats
  deriving Inhabited

namespace CompiledCpc1

/-- Total unique DAG term nodes (`PROB.n_nodes + CERT.n_nodes_x`). -/
public def totalNodes (c : CompiledCpc1) : Nat :=
  c.nNodesProb + c.nNodesCert

/-- Total unique sorts (`PROB.n_sorts + CERT.n_sorts_x`). -/
private def totalSorts (c : CompiledCpc1) : Nat :=
  c.nSortsProb + c.nSortsCert

/-- Total symbols (`PROB.n_syms + CERT.n_syms_x`). -/
private def totalSyms (c : CompiledCpc1) : Nat :=
  c.nSymsProb + c.nSymsCert

end CompiledCpc1

/-! ## Little-Endian Binary Primitives -/

@[inline] private def pushU32LE (b : ByteArray) (w : UInt32) : ByteArray :=
  let b := b.push (w &&& 0xFF).toUInt8
  let b := b.push ((w >>> 8) &&& 0xFF).toUInt8
  let b := b.push ((w >>> 16) &&& 0xFF).toUInt8
  b.push ((w >>> 24) &&& 0xFF).toUInt8

@[inline] private def pushU64LE (b : ByteArray) (w : UInt64) : ByteArray :=
  let lo := (w &&& 0xFFFFFFFF).toUInt32
  let hi := ((w >>> 32) &&& 0xFFFFFFFF).toUInt32
  pushU32LE (pushU32LE b lo) hi

private def pushU32ArrayAligned8 (b : ByteArray) (ws : Array UInt32) : ByteArray := Id.run do
  let mut out := b
  for w in ws do
    out := pushU32LE out w
  if ws.size % 2 == 1 then
    out := pushU32LE out 0
  return out

/-! ## Iterative `O(V + E)` `PROB` Closure & Monotone Topological Partition -/

private structure ProbClosure where
  inProbSort : Array Bool
  inProbSym : Array Bool
  inProbNode : Array Bool

private def computeProbClosure (lp : LoweredProof) : ProbClosure := Id.run do
  let arena := lp.arena
  let mut inProbSort := Array.replicate arena.sorts.size false
  let mut inProbSym := Array.replicate arena.syms.size false
  let mut inProbNode := Array.replicate arena.nodes.size false

  let mut nodeStack : Array UInt32 := #[]
  let mut sortStack : Array UInt32 := #[]

  -- Seed `PROB` nodes from all `ASSERT` and `LEMMA` formulas
  for tid in lp.asserts do
    let idx := tid.toNat
    if idx < inProbNode.size && !inProbNode[idx]! then
      inProbNode := inProbNode.set! idx true
      nodeStack := nodeStack.push tid
  for tid in lp.lemmas do
    let idx := tid.toNat
    if idx < inProbNode.size && !inProbNode[idx]! then
      inProbNode := inProbNode.set! idx true
      nodeStack := nodeStack.push tid

  -- Iteratively close `PROB` nodes downwards over DAG children, sorts, and symbols
  while !nodeStack.isEmpty do
    let tid := nodeStack[nodeStack.size - 1]!
    nodeStack := nodeStack.pop
    let node := arena.nodes[tid.toNat]!
    let sIdx := node.sortId.toNat
    if sIdx < inProbSort.size && !inProbSort[sIdx]! then
      inProbSort := inProbSort.set! sIdx true
      sortStack := sortStack.push node.sortId
    match node.payload with
    | .symRef symId =>
      if symId.toNat < inProbSym.size then
        inProbSym := inProbSym.set! symId.toNat true
    | .symApp symId _ =>
      if symId.toNat < inProbSym.size then
        inProbSym := inProbSym.set! symId.toNat true
    | _ => pure ()
    for child in node.payload.children do
      let cIdx := child.toNat
      if cIdx < inProbNode.size && !inProbNode[cIdx]! then
        inProbNode := inProbNode.set! cIdx true
        nodeStack := nodeStack.push child

  -- Include all preamble-declared `FUN` symbols and `USORT`s in `PROB`
  for symIdx in [0:arena.syms.size] do
    if arena.syms[symIdx]!.inProbDecl then
      inProbSym := inProbSym.set! symIdx true
  for sid in arena.probDeclSorts do
    if sid.toNat < inProbSort.size && !inProbSort[sid.toNat]! then
      inProbSort := inProbSort.set! sid.toNat true
      sortStack := sortStack.push sid

  -- Push all sorts referenced by `PROB` symbols
  for symIdx in [0:arena.syms.size] do
    if inProbSym[symIdx]! then
      let sym := arena.syms[symIdx]!
      if sym.resSort.toNat < inProbSort.size && !inProbSort[sym.resSort.toNat]! then
        inProbSort := inProbSort.set! sym.resSort.toNat true
        sortStack := sortStack.push sym.resSort
      for asid in sym.argSorts do
        if asid.toNat < inProbSort.size && !inProbSort[asid.toNat]! then
          inProbSort := inProbSort.set! asid.toNat true
          sortStack := sortStack.push asid

  -- Iteratively close `PROB` sorts downwards over composite component sorts
  while !sortStack.isEmpty do
    let sid := sortStack[sortStack.size - 1]!
    sortStack := sortStack.pop
    for csid in arena.sorts[sid.toNat]!.childSorts do
      if csid.toNat < inProbSort.size && !inProbSort[csid.toNat]! then
        inProbSort := inProbSort.set! csid.toNat true
        sortStack := sortStack.push csid

  return { inProbSort, inProbSym, inProbNode }

/-- Assign `[0 .. nProb - 1]` in ascending raw order to `mask[i] == true` and
`[nProb .. nTotal - 1]` in ascending raw order to `mask[i] == false`. -/
private def buildPartitionMap (mask : Array Bool) :
    Array UInt32 × Array Nat × Array Nat := Id.run do
  let mut probOrder : Array Nat := #[]
  let mut certOrder : Array Nat := #[]
  for i in [0:mask.size] do
    if mask[i]! then
      probOrder := probOrder.push i
    else
      certOrder := certOrder.push i
  let mut remap := Array.replicate mask.size (0 : UInt32)
  for i in [0:probOrder.size] do
    remap := remap.set! probOrder[i]! i.toUInt32
  let base := probOrder.size
  for j in [0:certOrder.size] do
    remap := remap.set! certOrder[j]! (base + j).toUInt32
  return (remap, probOrder, certOrder)

private structure EncodedSide where
  sortWords : Array UInt32
  symWords : Array UInt32
  nodeWords : Array UInt32
  pool : Array UInt32
  lits : Array UInt64

private def encodeSideRecords (arena : DagArena)
    (sortRemap symRemap nodeRemap : Array UInt32)
    (sortOrder symOrder nodeOrder : Array Nat) : Except String EncodedSide := do
  let mut sortWords : Array UInt32 := Array.emptyWithCapacity (sortOrder.size * 4)
  for rawSid in sortOrder do
    let selfId := sortRemap[rawSid]!
    let remappedDesc : SortDesc :=
      match arena.sorts[rawSid]! with
      | .array a b => .array sortRemap[a.toNat]! sortRemap[b.toNat]!
      | .seq a => .seq sortRemap[a.toNat]!
      | other => other
    let (kind, a, b) := remappedDesc.toWords
    sortWords := ((sortWords.push selfId).push kind).push a |>.push b

  let mut pool : Array UInt32 := #[]
  let mut lits : Array UInt64 := #[]

  let mut symWords : Array UInt32 := Array.emptyWithCapacity (symOrder.size * 4)
  for rawSymId in symOrder do
    let sym := arena.syms[rawSymId]!
    if sym.argSorts.size ≥ (1 <<< 24) then
      throw s!"symbol '{sym.name}' arity exceeds 24-bit field"
    let selfId := symRemap[rawSymId]!
    let arity := sym.argSorts.size.toUInt32
    let w1 : UInt32 := (sym.kind &&& (0xFF : UInt32)) ||| (arity <<< (8 : UInt32))
    let resSid := sortRemap[sym.resSort.toNat]!
    let poolOff : UInt32 := if arity == 0 then 0 else pool.size.toUInt32
    for asid in sym.argSorts do
      pool := pool.push sortRemap[asid.toNat]!
    symWords := ((symWords.push selfId).push w1).push resSid |>.push poolOff

  let mut nodeWords : Array UInt32 := Array.emptyWithCapacity (nodeOrder.size * 4)
  for rawNid in nodeOrder do
    let node := arena.nodes[rawNid]!
    let isRealNode : Bool :=
      match node.payload.children[0]? with
      | some c0 =>
        match arena.nodeSort? c0 with
        | some csid => arena.sortDesc? csid == some .real
        | none => false
      | none => false
    let opCode := node.op.toWireCode isRealNode
    let ar := node.payload.arityCode
    let w2 : UInt32 := (opCode &&& (0xFFFF : UInt32)) ||| (ar <<< (16 : UInt32))
    let w3 := sortRemap[node.sortId.toNat]!
    let (a0, a1) : UInt32 × UInt32 :=
      match node.payload with
      | .inline0 => (0, 0)
      | .inline1 c0 => (nodeRemap[c0.toNat]!, 0)
      | .inline2 c0 c1 => (nodeRemap[c0.toNat]!, nodeRemap[c1.toNat]!)
      | .pooled cs =>
        let off := pool.size.toUInt32
        (off, cs.size.toUInt32)
      | .literal limbs =>
        let off := lits.size.toUInt32
        (off, limbs.size.toUInt32)
      | .symRef symId =>
        (symRemap[symId.toNat]!, 0)
      | .symApp _ args =>
        let off := pool.size.toUInt32
        (off, (1 + args.size).toUInt32)
    match node.payload with
    | .pooled cs =>
      for c in cs do
        pool := pool.push nodeRemap[c.toNat]!
    | .literal limbs =>
      for limb in limbs do
        lits := lits.push limb
    | .symApp symId args =>
      pool := pool.push symRemap[symId.toNat]!
      for arg in args do
        pool := pool.push nodeRemap[arg.toNat]!
    | _ => pure ()
    nodeWords := ((nodeWords.push a0).push a1).push w2 |>.push w3

  return { sortWords, symWords, nodeWords, pool, lits }

/-- Serialize a `LoweredProof` to exact Ruling 2 `CPC1` (`PROB`, `in0`, `CERT`) binary buffers. -/
private def emitCpc1 (lp : LoweredProof) (nCommands : Nat := 0)
    (rom : ByteArray := ByteArray.empty) : Except String CompiledCpc1 := do
  let closure := computeProbClosure lp
  let (sortRemap, probSorts, certSorts) := buildPartitionMap closure.inProbSort
  let (symRemap, probSyms, certSyms) := buildPartitionMap closure.inProbSym
  let (nodeRemap, probNodes, certNodes) := buildPartitionMap closure.inProbNode

  let probSide ← encodeSideRecords lp.arena sortRemap symRemap nodeRemap
    probSorts probSyms probNodes
  let certSide ← encodeSideRecords lp.arena sortRemap symRemap nodeRemap
    certSorts certSyms certNodes

  let remappedAsserts := lp.asserts.map fun tid => nodeRemap[tid.toNat]!
  let remappedLemmas := lp.lemmas.map fun tid => nodeRemap[tid.toNat]!

  -- Encode `CERT.STEP` flat `u32` word stream
  let mut stepStream : Array UInt32 := Array.emptyWithCapacity (lp.steps.size * 6)
  for st in lp.steps do
    let w0 : UInt32 :=
      (st.opc.toCode &&& (0xFFFF : UInt32)) ||| (st.flags.toUInt32 <<< (16 : UInt32))
    let w1 := nodeRemap[st.concl.toNat]!
    let w2 := st.premises.size.toUInt32
    let w3 := st.args.size.toUInt32
    stepStream := ((stepStream.push w0).push w1).push w2 |>.push w3
    for p in st.premises do
      stepStream := stepStream.push p
    for a in st.args do
      match a with
      | .rawWord w => stepStream := stepStream.push w
      | .termId tid => stepStream := stepStream.push nodeRemap[tid.toNat]!

  let nSortsP := probSorts.size
  let nSymsP := probSyms.size
  let nNodesP := probNodes.size
  let nPoolP := probSide.pool.size
  let nLitP := probSide.lits.size
  let nAsserts := remappedAsserts.size
  let nLemmas := remappedLemmas.size
  let nDt : Nat := 0

  let probBytes :=
    Wire.probHeaderBytes +
    (nSortsP + nSymsP + nNodesP) * Wire.recordBytes +
    Wire.align8 (nPoolP * 4) +
    nLitP * 8 +
    Wire.align8 (nAsserts * 4) +
    Wire.align8 (nLemmas * 4)

  let mut probBuf := ByteArray.emptyWithCapacity probBytes
  probBuf := pushU32LE probBuf Wire.probMagic
  probBuf := pushU32LE probBuf Wire.formatVersion
  probBuf := pushU32LE probBuf nSortsP.toUInt32
  probBuf := pushU32LE probBuf nSymsP.toUInt32
  probBuf := pushU32LE probBuf nNodesP.toUInt32
  probBuf := pushU32LE probBuf nPoolP.toUInt32
  probBuf := pushU32LE probBuf nLitP.toUInt32
  probBuf := pushU32LE probBuf nAsserts.toUInt32
  probBuf := pushU32LE probBuf nLemmas.toUInt32
  probBuf := pushU32LE probBuf nDt.toUInt32
  probBuf := pushU32LE probBuf probBytes.toUInt32
  probBuf := pushU32LE probBuf rom.size.toUInt32
  for _ in [0:4] do
    probBuf := pushU32LE probBuf 0

  for w in probSide.sortWords do
    probBuf := pushU32LE probBuf w
  for w in probSide.symWords do
    probBuf := pushU32LE probBuf w
  for w in probSide.nodeWords do
    probBuf := pushU32LE probBuf w
  probBuf := pushU32ArrayAligned8 probBuf probSide.pool
  for limb in probSide.lits do
    probBuf := pushU64LE probBuf limb
  probBuf := pushU32ArrayAligned8 probBuf remappedAsserts
  probBuf := pushU32ArrayAligned8 probBuf remappedLemmas

  let nSortsX := certSorts.size
  let nSymsX := certSyms.size
  let nNodesX := certNodes.size
  let nPoolX := certSide.pool.size
  let nLitX := certSide.lits.size
  let nSteps := lp.steps.size
  let stepWords := stepStream.size
  let scratchBytes := max 4096 (Wire.align8 ((nNodesP + nNodesX + 1) * 32))
  let auxBytes : Nat := 0

  let certBytes :=
    Wire.certHeaderBytes +
    (nSortsX + nSymsX + nNodesX) * Wire.recordBytes +
    Wire.align8 (nPoolX * 4) +
    nLitX * 8 +
    Wire.align8 (stepWords * 4) +
    Wire.align8 auxBytes

  let mut certBuf := ByteArray.emptyWithCapacity certBytes
  certBuf := pushU32LE certBuf Wire.certMagic
  certBuf := pushU32LE certBuf Wire.formatVersion
  certBuf := pushU32LE certBuf nSortsX.toUInt32
  certBuf := pushU32LE certBuf nSymsX.toUInt32
  certBuf := pushU32LE certBuf nNodesX.toUInt32
  certBuf := pushU32LE certBuf nPoolX.toUInt32
  certBuf := pushU32LE certBuf nLitX.toUInt32
  certBuf := pushU32LE certBuf nSteps.toUInt32
  certBuf := pushU32LE certBuf stepWords.toUInt32
  certBuf := pushU32LE certBuf lp.maxDepth.toUInt32
  certBuf := pushU32LE certBuf scratchBytes.toUInt32
  certBuf := pushU32LE certBuf auxBytes.toUInt32
  for _ in [0:4] do
    certBuf := pushU32LE certBuf 0

  for w in certSide.sortWords do
    certBuf := pushU32LE certBuf w
  for w in certSide.symWords do
    certBuf := pushU32LE certBuf w
  for w in certSide.nodeWords do
    certBuf := pushU32LE certBuf w
  certBuf := pushU32ArrayAligned8 certBuf certSide.pool
  for limb in certSide.lits do
    certBuf := pushU64LE certBuf limb
  certBuf := pushU32ArrayAligned8 certBuf stepStream

  let in0 := if rom.isEmpty then probBuf else probBuf ++ rom
  return {
    prob := probBuf
    in0
    cert := certBuf
    nCommands
    nSortsProb := nSortsP
    nSortsCert := nSortsX
    nSymsProb := nSymsP
    nSymsCert := nSymsX
    nNodesProb := nNodesP
    nNodesCert := nNodesX
    nAsserts
    nLemmas
    nSteps
    stepWords
    maxDepth := lp.maxDepth
    endsInFalse := lp.endsInFalse
    stats := lp.stats
  }

/-- End-to-end Stage-1 compiler from raw `.cpc` proof bytes to `CPC1` binary buffers. -/
public def compileCpcBytes (cpc : ByteArray) (mode : HolesMode := .phase1Holes)
    (rom : ByteArray := ByteArray.empty) : Except String CompiledCpc1 := do
  let parsed ← parseCpcBytes cpc
  let lowered ← lowerScript mode parsed
  emitCpc1 lowered parsed.nCommands rom

/-- End-to-end Stage-1 compiler from a `.cpc` proof `String` to `CPC1` binary buffers. -/
public def compileCpcString (cpc : String) (mode : HolesMode := .phase1Holes)
    (rom : ByteArray := ByteArray.empty) : Except String CompiledCpc1 :=
  compileCpcBytes cpc.toUTF8 mode rom

/-! ## Canonical Pass-1 & Control-Scope Validator (Delegated to `Cpc.Ref.Validate`) -/

/-- Summary returned by `validateCpc1Bytes` after checking `DagWf` and control replay on
raw `in0` and `cert` `ByteArray`s. -/
public structure ValidatedCpc1 where
  nSorts : Nat
  nSortsX : Nat
  nSyms : Nat
  nSymsX : Nat
  nNodes : Nat
  nNodesX : Nat
  nAsserts : Nat
  nLemmas : Nat
  nSteps : Nat
  maxDepth : Nat
  endsInFalse : Bool
  deriving Inhabited

/-- Validate raw `in0 = PROB ‖ ROM` and `cert = CERT` byte arrays directly via canonical
`Cpc.Ref.Validate.validateStructuralBytes` + `Cpc.Wire.Codec` (zero duplicate validator). -/
public def validateCpc1Bytes (in0 cert : ByteArray) : Except String ValidatedCpc1 := do
  let some (p, _) := Wire.splitIn0Bytes in0
    | throw "CPC1 PROB/in0 binary framing decode failed"
  let some c := Wire.decodeCertBytes cert
    | throw "CPCP CERT binary framing decode failed"
  let some sum := Ref.validateStructural p c
    | throw "CPC1/CPCP structural Pass-1 or control-scope validation failed"
  let endsInFalse : Bool :=
    match c.steps.back? with
    | none => false
    | some lastStep =>
      match Ref.structuralNodeRec? p c lastStep.header.concl.toNat with
      | some r =>
        r.op == Wire.NodeOp.boolFalse.toUInt16 &&
        r.ar == .inline0 && r.a0 == 0 && r.a1 == 0
      | none => false
  return {
    nSorts := sum.nSorts
    nSortsX := sum.nSortsX
    nSyms := sum.nSyms
    nSymsX := sum.nSymsX
    nNodes := sum.nNodes
    nNodesX := sum.nNodesX
    nAsserts := sum.nAsserts
    nLemmas := sum.nLemmas
    nSteps := sum.nSteps
    maxDepth := sum.maxDepth
    endsInFalse
  }

end LeanQbe.T.Examples.Cpc.Stage1
