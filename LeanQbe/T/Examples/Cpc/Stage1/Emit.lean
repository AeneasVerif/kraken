/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Stage1.Lexer
public import LeanQbe.T.Examples.Cpc.Stage1.SExpr
public import LeanQbe.T.Examples.Cpc.Stage1.HashCons
public import LeanQbe.T.Examples.Cpc.Stage1.CpcParse
public import LeanQbe.T.Examples.Cpc.Stage1.Holes
public import LeanQbe.T.Examples.Cpc.Stage1.Lower

/-!
# CPC Stage-1 `CPC1` 16-Byte Binary Emitter & Pass-1 Validator (`Cpc.Stage1.Emit`)

Partitions a `LoweredProof` into closed `PROB` (`"CPC1"`) and `CERT` (`"CPCP"`) buffers
and serializes exact 16-byte binary records matching Ruling 2 of the CPC phased plan:
1. Iterative `O(V + E)` downward closure for `PROB` (`O(1)` C stack depth, preserving
   topological `child < self` ordering via monotone two-bucket index assignment).
2. Exact 64-byte headers (`16 × u32`), 16-byte `SORT`/`SYM`/`NODE`/`STEP` records, and
   8-byte aligned `POOL`, `LIT`, `ASSERT`, `LEMMA`, `DT`, `STEP`, and `AUX` sections.
3. End-to-end entrypoints (`compileCpcBytes`, `compileCpcString`) plus a raw-byte `DagWf`
   and scope/fact-liveness validator (`validateCpc1Bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Stage1

namespace Stage1Wire

/-- Ruling 2 `PROB` header magic `"CPC1"` (`0x31435043` little-endian). -/
public def probMagic : UInt32 := 0x31435043

/-- Ruling 2 `CERT` header magic `"CPCP"` (`0x50435043` little-endian). -/
public def certMagic : UInt32 := 0x50435043

/-- Ruling 2 `CPC1` wire format version (`1`). -/
public def wireVersion : UInt32 := 1

/-- Header size in `u32` words (`16`) and bytes (`64`). -/
public def headerWords : Nat := 16
public def headerBytes : Nat := 64

/-- Fixed record size in bytes (`16`). -/
public def recordBytes : Nat := 16

/-- Round a byte count up to the next 8-byte boundary. -/
@[inline] public def align8 (n : Nat) : Nat :=
  ((n + 7) / 8) * 8

/-- Sentinel `u32` value `NONE` (`0xFFFFFFFF`). -/
public def noneId : UInt32 := 0xFFFFFFFF

end Stage1Wire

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
public def totalSorts (c : CompiledCpc1) : Nat :=
  c.nSortsProb + c.nSortsCert

/-- Total symbols (`PROB.n_syms + CERT.n_syms_x`). -/
public def totalSyms (c : CompiledCpc1) : Nat :=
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

@[inline] private def readU32LE (b : ByteArray) (off : Nat) : UInt32 :=
  b[off]!.toUInt32 |||
  (b[off + 1]!.toUInt32 <<< 8) |||
  (b[off + 2]!.toUInt32 <<< 16) |||
  (b[off + 3]!.toUInt32 <<< 24)

@[inline] private def readU64LE (b : ByteArray) (off : Nat) : UInt64 :=
  (readU32LE b off).toUInt64 ||| ((readU32LE b (off + 4)).toUInt64 <<< 32)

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
    let opCode := node.op.toCode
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
public def emitCpc1 (lp : LoweredProof) (nCommands : Nat := 0)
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
    Stage1Wire.headerBytes +
    (nSortsP + nSymsP + nNodesP) * Stage1Wire.recordBytes +
    Stage1Wire.align8 (nPoolP * 4) +
    nLitP * 8 +
    Stage1Wire.align8 (nAsserts * 4) +
    Stage1Wire.align8 (nLemmas * 4)

  let mut probBuf := ByteArray.emptyWithCapacity probBytes
  probBuf := pushU32LE probBuf Stage1Wire.probMagic
  probBuf := pushU32LE probBuf Stage1Wire.wireVersion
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
  let scratchBytes := max 4096 (Stage1Wire.align8 ((nNodesP + nNodesX + 1) * 32))
  let auxBytes : Nat := 0

  let certBytes :=
    Stage1Wire.headerBytes +
    (nSortsX + nSymsX + nNodesX) * Stage1Wire.recordBytes +
    Stage1Wire.align8 (nPoolX * 4) +
    nLitX * 8 +
    Stage1Wire.align8 (stepWords * 4) +
    Stage1Wire.align8 auxBytes

  let mut certBuf := ByteArray.emptyWithCapacity certBytes
  certBuf := pushU32LE certBuf Stage1Wire.certMagic
  certBuf := pushU32LE certBuf Stage1Wire.wireVersion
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

/-! ## Independent Raw-Byte `CPC1` Pass-1 (`DagWf`) & Control-Scope Validator -/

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
  deriving BEq, Repr, Inhabited

private def decodeU32Slice (bs : ByteArray) (off count : Nat) (label : String) :
    Except String (Array UInt32 × Nat) := do
  let alignedBytes := Stage1Wire.align8 (count * 4)
  if off + alignedBytes > bs.size then
    throw s!"{label}: section out of bounds"
  let mut out : Array UInt32 := Array.emptyWithCapacity count
  for i in [0:count] do
    out := out.push (readU32LE bs (off + i * 4))
  if count % 2 == 1 then
    if readU32LE bs (off + count * 4) != 0 then
      throw s!"{label}: alignment padding word is non-zero"
  return (out, off + alignedBytes)

private def decodeU64Slice (bs : ByteArray) (off count : Nat) (label : String) :
    Except String (Array UInt64 × Nat) := do
  let byteLen := count * 8
  if off + byteLen > bs.size then
    throw s!"{label}: literal limb section out of bounds"
  let mut out : Array UInt64 := Array.emptyWithCapacity count
  for i in [0:count] do
    out := out.push (readU64LE bs (off + i * 8))
  return (out, off + byteLen)

private def validateSortTable (bs : ByteArray) (off count baseId limitId : Nat)
    (arena : DagArena) (label : String) : Except String (DagArena × Nat) := do
  if off + count * 16 > bs.size then
    throw s!"{label}: sort section out of bounds"
  let mut cur := arena
  for i in [0:count] do
    let recOff := off + i * 16
    let selfId := readU32LE bs recOff
    let kind := readU32LE bs (recOff + 4)
    let a := readU32LE bs (recOff + 8)
    let b := readU32LE bs (recOff + 12)
    let wantSelf := baseId + i
    if selfId.toNat != wantSelf then
      throw s!"{label}[{i}]: self id {selfId} != expected {wantSelf}"
    let some sd := SortDesc.ofWords? kind a b
      | throw s!"{label}[{i}]: invalid sort record (kind={kind}, a={a}, b={b})"
    for csid in sd.childSorts do
      if csid.toNat ≥ wantSelf || csid.toNat ≥ limitId then
        throw s!"{label}[{i}]: non-topological component sort id {csid} >= {wantSelf}"
    cur := { cur with sorts := cur.sorts.push sd, sortMap := cur.sortMap.insert sd selfId }
  return (cur, off + count * 16)

private def validateSymTable (bs : ByteArray) (off count baseId sortBound : Nat)
    (localPool : Array UInt32) (arena : DagArena) (label : String) :
    Except String (DagArena × Nat) := do
  if off + count * 16 > bs.size then
    throw s!"{label}: symbol section out of bounds"
  let mut cur := arena
  for i in [0:count] do
    let recOff := off + i * 16
    let selfId := readU32LE bs recOff
    let w1 := readU32LE bs (recOff + 4)
    let resSid := readU32LE bs (recOff + 8)
    let poolOff := (readU32LE bs (recOff + 12)).toNat
    let wantSelf := baseId + i
    if selfId.toNat != wantSelf then
      throw s!"{label}[{i}]: self id {selfId} != expected {wantSelf}"
    let kind : UInt32 := w1 &&& (0xFF : UInt32)
    let arity := (w1 >>> (8 : UInt32)).toNat
    if kind > Stage1Wire.symKindSel then
      throw s!"{label}[{i}]: invalid symbol kind {kind}"
    if resSid.toNat ≥ sortBound then
      throw s!"{label}[{i}]: result SortId {resSid} >= {sortBound}"
    if arity > 0 && poolOff + arity > localPool.size then
      throw s!"{label}[{i}]: symbol pool slice [{poolOff}, {poolOff + arity}) out of bounds"
    let mut argSorts : Array UInt32 := Array.emptyWithCapacity arity
    for j in [0:arity] do
      let asid := localPool[poolOff + j]!
      if asid.toNat ≥ sortBound then
        throw s!"{label}[{i}]: arg SortId {asid} >= {sortBound}"
      argSorts := argSorts.push asid
    let newSym : RawSymRec :=
      { name := s!"sym_{wantSelf}", kind, argSorts, resSort := resSid }
    cur := { cur with syms := cur.syms.push newSym }
  return (cur, off + count * 16)

private def checkLiteralCanonical (arena : DagArena) (op : NodeOp) (sortId : UInt32)
    (limbs : Array UInt64) (label : String) : Except String Unit := do
  let some sd := arena.sortDesc? sortId | throw s!"{label}: invalid literal sort"
  match op with
  | .intPos =>
    if sd != .int then throw s!"{label}: INT_POS must have Int sort"
    if !limbs.isEmpty && limbs[limbs.size - 1]! == 0 then
      throw s!"{label}: INT_POS has zero top limb"
  | .intNeg =>
    if sd != .int then throw s!"{label}: INT_NEG must have Int sort"
    if limbs.isEmpty || limbs[limbs.size - 1]! == 0 then
      throw s!"{label}: INT_NEG must be non-empty with nonzero top limb"
  | .ratPos | .ratNeg =>
    if sd != .real then throw s!"{label}: RAT literal must have Real sort"
    if op == .ratNeg && limbs.isEmpty then
      throw s!"{label}: RAT_NEG cannot represent 0"
    if !limbs.isEmpty then
      let pLen := limbs[0]!.toNat
      if pLen == 0 || 1 + pLen ≥ limbs.size then
        throw s!"{label}: malformed RAT limb framing"
  | .bvLit =>
    match sd with
    | .bv w =>
      let wantLimbs := (w.toNat + 63) / 64
      if limbs.size != wantLimbs then
        throw s!"{label}: BV_LIT limb count {limbs.size} != ceil({w}/64)"
      let remBits := w.toNat % 64
      if remBits != 0 then
        let top := limbs[limbs.size - 1]!
        if (top >>> remBits.toUInt64) != 0 then
          throw s!"{label}: BV_LIT top limb has uncleared high bits above width {w}"
    | _ => throw s!"{label}: BV_LIT must have BV sort"
  | .strLit =>
    match sd with
    | .seq elemSid =>
      if arena.sortDesc? elemSid != some .char then
        throw s!"{label}: STR_LIT must have Seq(Char) sort"
      for cp in limbs do
        if cp.toNat ≥ 0x30000 then
          throw s!"{label}: STR_LIT code point >= 0x30000"
    | _ => throw s!"{label}: STR_LIT must have Seq(Char) sort"
  | .charLit =>
    if sd != .char || limbs.size != 1 || limbs[0]!.toNat ≥ 0x30000 then
      throw s!"{label}: invalid CHAR_LIT"
  | _ => throw s!"{label}: invalid literal opcode {repr op}"

private def validateNodeTable (bs : ByteArray) (off count baseId sortBound symBound : Nat)
    (localPool : Array UInt32) (localLits : Array UInt64) (arena : DagArena) (label : String) :
    Except String DagArena := do
  if off + count * 16 > bs.size then
    throw s!"{label}: node section out of bounds"
  let mut cur := arena
  for i in [0:count] do
    let selfId := baseId + i
    let recOff := off + i * 16
    let a0 := readU32LE bs recOff
    let a1 := readU32LE bs (recOff + 4)
    let w2 := readU32LE bs (recOff + 8)
    let sortId := readU32LE bs (recOff + 12)
    if sortId.toNat ≥ sortBound then
      throw s!"{label}[{i}]: node SortId {sortId} >= {sortBound}"
    let opCode : UInt32 := w2 &&& (0xFFFF : UInt32)
    let ar : UInt32 := w2 >>> (16 : UInt32)
    let some op := NodeOp.ofCode? opCode
      | throw s!"{label}[{i}]: unknown node opcode {opCode}"
    let payload : NodePayload ←
      if ar == Stage1Wire.arInline0 then
        if a0 != 0 || a1 != 0 then throw s!"{label}[{i}]: ar=0 nonzero a0/a1"
        pure .inline0
      else if ar == Stage1Wire.arInline1 then
        if a0.toNat ≥ selfId || a1 != 0 then
          throw s!"{label}[{i}]: ar=1 non-topological child {a0} >= {selfId}"
        pure (.inline1 a0)
      else if ar == Stage1Wire.arInline2 then
        if a0.toNat ≥ selfId || a1.toNat ≥ selfId then
          throw s!"{label}[{i}]: ar=2 non-topological children ({a0}, {a1}) >= {selfId}"
        pure (.inline2 a0 a1)
      else if ar == Stage1Wire.arPooled then
        let pOff := a0.toNat
        let pCnt := a1.toNat
        if pOff + pCnt > localPool.size then
          throw s!"{label}[{i}]: ar=3 pool slice out of bounds"
        let mut cs : Array UInt32 := Array.emptyWithCapacity pCnt
        for j in [0:pCnt] do
          let c := localPool[pOff + j]!
          if c.toNat ≥ selfId then
            throw s!"{label}[{i}]: ar=3 non-topological child {c} >= {selfId}"
          cs := cs.push c
        pure (.pooled cs)
      else if ar == Stage1Wire.arLiteral then
        let lOff := a0.toNat
        let lCnt := a1.toNat
        if lOff + lCnt > localLits.size then
          throw s!"{label}[{i}]: ar=4 literal slice out of bounds"
        let limbs := localLits.extract lOff (lOff + lCnt)
        checkLiteralCanonical cur op sortId limbs s!"{label}[{i}]"
        pure (.literal limbs)
      else if ar == Stage1Wire.arSymRef then
        if op != .symRef || a0.toNat ≥ symBound || a1 != 0 then
          throw s!"{label}[{i}]: malformed ar=5 symRef"
        let sym := cur.syms[a0.toNat]!
        if !sym.argSorts.isEmpty || sym.resSort != sortId then
          throw s!"{label}[{i}]: ar=5 symRef sort/arity mismatch"
        pure (.symRef a0)
      else if ar == Stage1Wire.arSymApp then
        let pOff := a0.toNat
        let pCnt := a1.toNat
        if op != .symApp || pCnt < 2 || pOff + pCnt > localPool.size then
          throw s!"{label}[{i}]: malformed ar=6 symApp"
        let symId := localPool[pOff]!
        if symId.toNat ≥ symBound then
          throw s!"{label}[{i}]: ar=6 symId {symId} >= {symBound}"
        let sym := cur.syms[symId.toNat]!
        if sym.argSorts.size != pCnt - 1 || sym.resSort != sortId then
          throw s!"{label}[{i}]: ar=6 symApp arity/resSort mismatch"
        let mut args : Array UInt32 := Array.emptyWithCapacity (pCnt - 1)
        for j in [0:pCnt - 1] do
          let argTid := localPool[pOff + 1 + j]!
          if argTid.toNat ≥ selfId then
            throw s!"{label}[{i}]: ar=6 non-topological arg {argTid} >= {selfId}"
          if cur.nodeSort? argTid != some sym.argSorts[j]! then
            throw s!"{label}[{i}]: ar=6 arg {j} sort mismatch"
          args := args.push argTid
        pure (.symApp symId args)
      else
        throw s!"{label}[{i}]: invalid arity code {ar}"

    -- Validate operator typing for `ar ∈ {0, 1, 2, 3}`
    if ar ≤ Stage1Wire.arPooled then
      if op == .boolTrue || op == .boolFalse then
        if ar != 0 || cur.sortDesc? sortId != some .bool then
          throw s!"{label}[{i}]: invalid bool constant record"
      else
        let (_, inferredSid) ← inferOpSort cur op payload.children (some sortId)
        if inferredSid != sortId then
          throw s!"{label}[{i}]: declared SortId {sortId} != inferred {inferredSid}"

    let nk : NodeKey := { op, sortId, payload }
    cur := { cur with nodes := cur.nodes.push nk }
  return cur

/-- Decode `in0` (`PROB ‖ ROM`) and `cert` (`CERT`) from raw bytes and validate all Ruling 2
`DagWf` invariants (headers, 8-byte alignment, `PROB` closure, `child < self`, `typeOf`,
canonical literals) plus step/scope liveness. -/
public def validateCpc1Bytes (in0 cert : ByteArray) : Except String ValidatedCpc1 := do
  if in0.size < 64 || cert.size < 64 then
    throw "CPC1 buffers smaller than 64-byte header"
  if readU32LE in0 0 != Stage1Wire.probMagic || readU32LE in0 4 != Stage1Wire.wireVersion then
    throw "invalid PROB magic or version"
  let nSorts := (readU32LE in0 8).toNat
  let nSyms := (readU32LE in0 12).toNat
  let nNodes := (readU32LE in0 16).toNat
  let nPool := (readU32LE in0 20).toNat
  let nLit := (readU32LE in0 24).toNat
  let nAsserts := (readU32LE in0 28).toNat
  let nLemmas := (readU32LE in0 32).toNat
  let nDt := (readU32LE in0 36).toNat
  let probBytes := (readU32LE in0 40).toNat
  let romBytes := (readU32LE in0 44).toNat
  for r in [12:16] do
    if readU32LE in0 (r * 4) != 0 then throw "non-zero PROB reserved header word"
  if probBytes % 8 != 0 || probBytes + romBytes != in0.size then
    throw s!"PROB/ROM length mismatch: prob={probBytes} rom={romBytes} in0={in0.size}"

  let probPoolOff := 64 + (nSorts + nSyms + nNodes) * 16
  let (probPool, probLitOff) ← decodeU32Slice in0 probPoolOff nPool "PROB.POOL"
  let (probLits, probAssertOff) ← decodeU64Slice in0 probLitOff nLit "PROB.LIT"
  let (assertIds, probLemmaOff) ← decodeU32Slice in0 probAssertOff nAsserts "PROB.ASSERT"
  let (lemmaIds, probDtOff) ← decodeU32Slice in0 probLemmaOff nLemmas "PROB.LEMMA"
  let (_, probEndOff) ← decodeU32Slice in0 probDtOff nDt "PROB.DT"
  if probEndOff != probBytes then
    throw s!"PROB section end {probEndOff} != declared prob_bytes {probBytes}"

  let (arena, probSymOff) ← validateSortTable in0 64 nSorts 0 nSorts {} "PROB.SORT"
  let (arena, probNodeOff) ←
    validateSymTable in0 probSymOff nSyms 0 nSorts probPool arena "PROB.SYM"
  let arena ←
    validateNodeTable in0 probNodeOff nNodes 0 nSorts nSyms probPool probLits arena "PROB.NODE"

  for aid in assertIds do
    if aid.toNat ≥ nNodes then
      throw s!"PROB.ASSERT references non-PROB TermId {aid} >= {nNodes}"
    let some sid := arena.nodeSort? aid | throw "invalid ASSERT TermId"
    if arena.sortDesc? sid != some .bool then
      throw "PROB.ASSERT node does not have Bool sort"
  for lid in lemmaIds do
    if lid.toNat ≥ nNodes then
      throw s!"PROB.LEMMA references non-PROB TermId {lid} >= {nNodes}"
    let some sid := arena.nodeSort? lid | throw "invalid LEMMA TermId"
    if arena.sortDesc? sid != some .bool then
      throw "PROB.LEMMA node does not have Bool sort"

  if readU32LE cert 0 != Stage1Wire.certMagic || readU32LE cert 4 != Stage1Wire.wireVersion then
    throw "invalid CERT magic or version"
  let nSortsX := (readU32LE cert 8).toNat
  let nSymsX := (readU32LE cert 12).toNat
  let nNodesX := (readU32LE cert 16).toNat
  let nPoolX := (readU32LE cert 20).toNat
  let nLitX := (readU32LE cert 24).toNat
  let nSteps := (readU32LE cert 28).toNat
  let stepWords := (readU32LE cert 32).toNat
  let maxDepth := (readU32LE cert 36).toNat
  let scratchBytes := (readU32LE cert 40).toNat
  let auxBytes := (readU32LE cert 44).toNat
  for r in [12:16] do
    if readU32LE cert (r * 4) != 0 then throw "non-zero CERT reserved header word"
  if scratchBytes % 8 != 0 then
    throw "CERT scratch_bytes is not 8-byte aligned"

  let totSorts := nSorts + nSortsX
  let totSyms := nSyms + nSymsX
  let totNodes := nNodes + nNodesX

  let certPoolOff := 64 + (nSortsX + nSymsX + nNodesX) * 16
  let (certPool, certLitOff) ← decodeU32Slice cert certPoolOff nPoolX "CERT.POOLX"
  let (certLits, certStepOff) ← decodeU64Slice cert certLitOff nLitX "CERT.LITX"
  let (stepStream, certAuxOff) ← decodeU32Slice cert certStepOff stepWords "CERT.STEP"
  if certAuxOff + Stage1Wire.align8 auxBytes != cert.size then
    throw "CERT section end does not match cert.size"

  let (arena, certSymOff) ←
    validateSortTable cert 64 nSortsX nSorts totSorts arena "CERT.SORTX"
  let (arena, certNodeOff) ←
    validateSymTable cert certSymOff nSymsX nSyms totSorts certPool arena "CERT.SYMX"
  let arena ←
    validateNodeTable cert certNodeOff nNodesX nNodes totSorts totSyms
      certPool certLits arena "CERT.NODEX"

  -- Validate `CERT.STEP` control, scope discipline, and premise liveness (`O(1)` amortized)
  let mut facts : Array (Option UInt32) := Array.replicate nSteps none
  let mut liveIndices : Array Nat := Array.emptyWithCapacity nSteps
  let mut scopes : Array (Nat × UInt32) := #[]
  let mut curWord : Nat := 0
  for stepIdx in [0:nSteps] do
    if curWord + 4 > stepStream.size then
      throw s!"CERT.STEP[{stepIdx}]: truncated step header"
    let w0 := stepStream[curWord]!
    let concl := stepStream[curWord + 1]!
    let nPrem := stepStream[curWord + 2]!.toNat
    let nArg := stepStream[curWord + 3]!.toNat
    curWord := curWord + 4
    if curWord + nPrem + nArg > stepStream.size then
      throw s!"CERT.STEP[{stepIdx}]: truncated step body"
    let opcRaw : UInt32 := w0 &&& (0xFFFF : UInt32)
    let some opc := StepOpc.ofCode? opcRaw
      | throw s!"CERT.STEP[{stepIdx}]: unknown step opcode {opcRaw}"
    if concl.toNat ≥ totNodes then
      throw s!"CERT.STEP[{stepIdx}]: conclusion TermId {concl} >= {totNodes}"
    let some cSid := arena.nodeSort? concl | throw "invalid conclusion sort"
    if arena.sortDesc? cSid != some .bool then
      throw s!"CERT.STEP[{stepIdx}]: conclusion is not Bool-sorted"

    let mut premFacts : Array UInt32 := Array.emptyWithCapacity nPrem
    for j in [0:nPrem] do
      let pf := stepStream[curWord + j]!.toNat
      if pf ≥ stepIdx then
        throw s!"CERT.STEP[{stepIdx}]: non-causal premise FactId {pf} >= {stepIdx}"
      let some fTid := facts[pf]!
        | throw s!"CERT.STEP[{stepIdx}]: premise FactId {pf} is dead (popped scope)"
      premFacts := premFacts.push fTid
    let argStart := curWord + nPrem
    curWord := curWord + nPrem + nArg

    match opc with
    | .assume =>
      if !scopes.isEmpty || nPrem != 0 || nArg != 1 then
        throw s!"CERT.STEP[{stepIdx}]: invalid ASSUME step shape"
      let slot := stepStream[argStart]!.toNat
      if slot ≥ assertIds.size || assertIds[slot]! != concl then
        throw s!"CERT.STEP[{stepIdx}]: ASSUME conclusion != PROB.ASSERT[{slot}]"
      facts := facts.set! stepIdx (some concl)
      liveIndices := liveIndices.push stepIdx
    | .lemma =>
      if nPrem != 0 || nArg != 1 then
        throw s!"CERT.STEP[{stepIdx}]: invalid LEMMA step shape"
      let slot := stepStream[argStart]!.toNat
      if slot ≥ lemmaIds.size || lemmaIds[slot]! != concl then
        throw s!"CERT.STEP[{stepIdx}]: LEMMA conclusion != PROB.LEMMA[{slot}]"
      facts := facts.set! stepIdx (some concl)
      liveIndices := liveIndices.push stepIdx
    | .push =>
      if nPrem != 0 || nArg != 0 then
        throw s!"CERT.STEP[{stepIdx}]: invalid PUSH step shape"
      scopes := scopes.push (stepIdx, concl)
      if scopes.size > maxDepth then
        throw s!"CERT.STEP[{stepIdx}]: scope depth {scopes.size} > declared max_depth {maxDepth}"
      facts := facts.set! stepIdx (some concl)
      liveIndices := liveIndices.push stepIdx
    | .pop =>
      if scopes.isEmpty || nPrem != 1 || nArg != 0 then
        throw s!"CERT.STEP[{stepIdx}]: invalid POP step shape"
      let (pushIdx, asmTid) := scopes[scopes.size - 1]!
      scopes := scopes.pop
      let bodyTid := premFacts[0]!
      match arena.nodes[concl.toNat]? with
      | some { op := .implies, payload := .inline2 l r, .. } =>
        if l != asmTid || r != bodyTid then
          throw s!"CERT.STEP[{stepIdx}]: POP conclusion != (F => G)"
      | _ => throw s!"CERT.STEP[{stepIdx}]: POP conclusion is not an implication"
      while !liveIndices.isEmpty && liveIndices[liveIndices.size - 1]! ≥ pushIdx do
        let deadIdx := liveIndices[liveIndices.size - 1]!
        liveIndices := liveIndices.pop
        facts := facts.set! deadIdx none
      facts := facts.set! stepIdx (some concl)
      liveIndices := liveIndices.push stepIdx
    | _ =>
      facts := facts.set! stepIdx (some concl)
      liveIndices := liveIndices.push stepIdx

  if curWord != stepStream.size then
    throw s!"CERT.STEP word count mismatch ({curWord} != {stepStream.size})"
  if !scopes.isEmpty then
    throw s!"CERT.STEP left {scopes.size} unclosed PUSH scopes"

  let endsInFalse :=
    if nSteps == 0 then false
    else
      match facts[nSteps - 1]! with
      | some lastTid => arena.boolLit? lastTid == some false
      | none => false

  return {
    nSorts
    nSortsX
    nSyms
    nSymsX
    nNodes
    nNodesX
    nAsserts
    nLemmas
    nSteps
    maxDepth
    endsInFalse
  }

end LeanQbe.T.Examples.Cpc.Stage1
