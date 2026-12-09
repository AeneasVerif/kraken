module

public import LeanQbe.T.Wasm.Ast
public import LeanQbe.T.Wasm.Validate
public import LeanQbe.T.Wasm.Decode

/-!
# Untrusted WebAssembly Normalizer (`LeanQbe.T.Wasm.Normalize`)

Decodes raw WebAssembly binaries (`RawWModule`) containing Clang/LLVM/wasm-ld constructs
outside the verified core subset and lowers them purely at the Lean AST level into
core `WModule`s accepted by `LeanQbe.T.Wasm.validateModule`:
* Mutable `i32`/`i64` globals + `global.set` (`0x24`) -> linear-memory slots.
* Active `Sec 11 (Data)` segments (memory 0, `i32.const` offset) + optional
  `Sec 12 (DataCount)` -> leaf `__init_data` helper guarded by `initFlagSlot` at the
  entry of every exported function.
* Functions with `> maxParams` (`≤ maxWasmParams`) parameters -> recursion-safe
  guest shadow-stack spill/reload via `*spSlot`.
* Optional unused empty `Sec 4 (Table)` / empty `Sec 9 (Elem)` (`0` elements, `0`
  `call_indirect`) stripped cleanly.

Exports `decodeNormalizeWasm` (see `LeanQbe.T.Wasm.Pipeline` for `decodeNormalizeAndLowerWasm`,
`decodeNormalizeAndLowerWasm_ok`, and `decodeNormalizeAndLowerWasm_semScc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm

open LeanQbe.T

/-! ## Configuration & Raw Extended AST -/

/-- Configuration for untrusted WebAssembly normalization into core `WModule`. -/
public structure WNormConfig where
  maxParams : Nat := maxWasmParams
  spSlot : UInt32 := 1020
  initFlagSlot : UInt32 := 1016
  initFnName : String := "__init_data"
  resetSpOnExportedEntry : Bool := false
  isolatedState : Bool := true
  auxStackBytes : Nat := 65536
  inlineMaxInstrs : Nat := 24
  inlineRounds : Nat := 2
  inlineCallerMaxInstrs : Nat := 16384
  inlineMaxAddedInstrs : Nat := 4096
  deriving Inhabited

/-- Active linear-memory data segment from WebAssembly Section 11 (aliases core `WDataSeg`). -/
public abbrev RawWDataSeg := WDataSeg

/-- Extended WebAssembly instruction AST supporting `global.set` (`0x24`). -/
public inductive RawWInstr where
  | block (bt : WBlockTy) (body : List RawWInstr)
  | loop (bt : WBlockTy) (body : List RawWInstr)
  | if_ (bt : WBlockTy) (thenBody : List RawWInstr) (elseBody : List RawWInstr)
  | global_set (idx : Nat)
  | leaf (instr : WInstr)
  deriving Inhabited

/-- Raw decoded WebAssembly function before normalization. -/
public structure RawWFunc where
  name : Sym
  typeIdx : Nat
  locals : List WValTy := []
  body : List RawWInstr := []
  isExported : Bool := false
  deriving Inhabited

/-- Raw decoded WebAssembly module before normalization. -/
public structure RawWModule where
  types : List WFuncTy := []
  funcs : List RawWFunc := []
  memory : Option WMemSpec := none
  globals : List WGlobalDecl := []
  dataSegs : List RawWDataSeg := []
  deriving Inhabited

/-! ## Extended Binary Section & Instruction Decoder -/

mutual
/-- Decode a raw instruction sequence until `0x0B` (`end`), or `0x05` (`else`) when
`stopOnElse` is true. -/
@[expose] public def decodeRawInstrSeq (fuel : Nat) (stopOnElse : Bool) (r : Reader) :
    Except String (List RawWInstr × Bool × Reader) :=
  match fuel with
  | 0 => .error s!"decodeRawInstrSeq: fuel exhausted at offset {r.pos}"
  | fuel + 1 => do
    let (opByte, r1) ← r.readU8
    if opByte == 0x0B then
      .ok ([], false, r1)
    else if opByte == 0x05 then
      if stopOnElse then .ok ([], true, r1)
      else .error s!"unexpected 'else' opcode 0x05 at offset {r.pos}"
    else
      let (instr, r2) ← decodeOneRawInstr fuel opByte r1
      let (rest, endedElse, r3) ← decodeRawInstrSeq fuel stopOnElse r2
      .ok (instr :: rest, endedElse, r3)

/-- Decode one raw instruction (supporting `0x24 global.set` and rejecting
`call_indirect` / table ops). -/
@[expose] public def decodeOneRawInstr (fuel : Nat) (opByte : UInt8) (r : Reader) :
    Except String (RawWInstr × Reader) :=
  match fuel with
  | 0 => .error s!"decodeOneRawInstr: fuel exhausted at offset {r.pos}"
  | fuel + 1 => do
    if let some instr := decodePureOp? opByte then return (.leaf instr, r)
    if let some (ty, w, sg) := decodeLoadOp? opByte then
      let (arg, r1) ← decodeMemArg r; return (.leaf (.load ty w sg arg), r1)
    if let some (ty, w) := decodeStoreOp? opByte then
      let (arg, r1) ← decodeMemArg r; return (.leaf (.store ty w arg), r1)
    match opByte with
    | 0x02 | 0x03 =>
      let (bt, r1) ← decodeBlockTy r
      let (body, endedElse, r2) ← decodeRawInstrSeq fuel false r1
      if endedElse then .error s!"structured block closed with 'else' at offset {r1.pos}"
      else .ok (if opByte == 0x02 then .block bt body else .loop bt body, r2)
    | 0x04 =>
      let (bt, r1) ← decodeBlockTy r
      let (thenBody, endedElse, r2) ← decodeRawInstrSeq fuel true r1
      if endedElse then
        let (elseBody, endedElse2, r3) ← decodeRawInstrSeq fuel false r2
        if endedElse2 then .error s!"nested 'else' inside else-branch at offset {r2.pos}"
        else .ok (.if_ bt thenBody elseBody, r3)
      else .ok (.if_ bt thenBody [], r2)
    | 0x0C => let (d, r1) ← decodeU32Nat r; .ok (.leaf (.br d), r1)
    | 0x0D => let (d, r1) ← decodeU32Nat r; .ok (.leaf (.br_if d), r1)
    | 0x0E =>
      let (cnt, r1) ← decodeU32 r
      let (targets, r2) ← decodeList (r1.remaining + 1) cnt.toNat decodeU32Nat r1
      let (defT, r3) ← decodeU32Nat r2; .ok (.leaf (.br_table targets defT), r3)
    | 0x10 => let (idx, r1) ← decodeU32Nat r; .ok (.leaf (.call idx), r1)
    | 0x11 => .error s!"call_indirect (0x11) unsupported at offset {r.pos}"
    | 0x20 => let (idx, r1) ← decodeU32Nat r; .ok (.leaf (.local_get idx), r1)
    | 0x21 => let (idx, r1) ← decodeU32Nat r; .ok (.leaf (.local_set idx), r1)
    | 0x22 => let (idx, r1) ← decodeU32Nat r; .ok (.leaf (.local_tee idx), r1)
    | 0x23 => let (idx, r1) ← decodeU32Nat r; .ok (.leaf (.global_get idx), r1)
    | 0x24 => let (idx, r1) ← decodeU32Nat r; .ok (.global_set idx, r1)
    | 0x3F => let r1 ← r.expectZero "memory.size"; .ok (.leaf .memory_size, r1)
    | 0x40 => let r1 ← r.expectZero "memory.grow"; .ok (.leaf .memory_grow, r1)
    | 0x41 => let (c, r1) ← decodeS32 r; .ok (.leaf (.i32_const c), r1)
    | 0x42 => let (c, r1) ← decodeS64 r; .ok (.leaf (.i64_const c), r1)
    | 0xFC =>
      let (subOp, r1) ← decodeU32 r
      match subOp.toNat with
      | 0x0A =>
        let r2 ← r1.expectZero "memory.copy[0]"; let r3 ← r2.expectZero "memory.copy[1]"
        .ok (.leaf .memory_copy, r3)
      | 0x0B => let r2 ← r1.expectZero "memory.fill"; .ok (.leaf .memory_fill, r2)
      | _ => .error s!"unsupported 0xFC prefix opcode {subOp} at offset {r.pos}"
    | _ => .error s!"unsupported WebAssembly opcode {opByte} at offset {r.pos}"
end

/-- Parse Import section (id 2): only `0` imports allowed. -/
public def decodeImportSectionEmpty (r : Reader) : Except String Unit := do
  let (count, r1) ← decodeU32 r
  if count != 0 then
    throw s!"imports unsupported in WebAssembly normalizer (got {count})"
  r1.ensureEmpty "import section"

/-- Parse Table section (id 4): allow at most 1 unused table (verified empty with `0`
elements and `0` `call_indirect`), returning declared table count (`0` or `1`). -/
@[expose] public def decodeTableSectionUnused (r : Reader) : Except String Nat := do
  let (count, cur) ← decodeU32 r
  if count > 1 then
    throw s!"multiple tables ({count}) unsupported in WebAssembly normalizer"
  let mut rCur := cur
  for _ in List.range count.toNat do
    let (elemTy, rElem) ← rCur.readU8
    if elemTy != 0x70 && elemTy != 0x6F then
      throw s!"unsupported table element type {elemTy} at offset {rCur.pos}"
    let (flag, rMin) ← rElem.readU8
    let (_, rLim) ← decodeU32 rMin
    match flag with
    | 0x00 => rCur := rLim
    | 0x01 =>
      let (_, rMax) ← decodeU32 rLim
      rCur := rMax
    | _ => throw s!"invalid table limits flag {flag} at offset {rElem.pos}"
  rCur.ensureEmpty "table section"
  .ok count.toNat

/-- Parse Element section (id 9): only `0` element segments allowed. -/
public def decodeElemSectionEmpty (r : Reader) : Except String Unit := do
  let (count, r1) ← decodeU32 r
  if count != 0 then
    throw s!"non-empty element section ({count} segments) unsupported"
  r1.ensureEmpty "element section"

/-- Decode a single raw function's locals and extended instruction body from `bodyBytes`. -/
@[expose] public def decodeRawFuncBody (fnIdx : Nat) (bodyBytes : ByteArray) :
    Except String (List WValTy × List RawWInstr) := do
  let bodyReader : Reader := ⟨bodyBytes, 0⟩
  let (localDeclsCount, rLocCount) ← decodeU32 bodyReader
  if localDeclsCount.toNat > 65536 then
    throw s!"function {fnIdx} exceeds local declarations cap (65536)"
  let (locals, curLoc) ← decodeLocalDecls fnIdx localDeclsCount.toNat 0 rLocCount []
  let (body, endedElse, rEnd) ← decodeRawInstrSeq (bodyReader.remaining + 1) false curLoc
  if endedElse then throw s!"function {fnIdx} code body terminated with unexpected 'else'"
  rEnd.ensureEmpty s!"function {fnIdx} code body"
  .ok (locals, body)

/-- Build secondary export forwarding stubs for raw function `i` with extra export names `rest`. -/
@[expose] public def mkRawExportAliases (i tIdx : Nat) (types : List WFuncTy) (rest : List String) :
    List RawWFunc :=
  let paramsLen := match types[tIdx]? with | some ft => ft.params.length | none => 0
  let fwdBody := (List.range paramsLen).map (fun p => RawWInstr.leaf (.local_get p)) ++
    [.leaf (.call i)]
  rest.map fun aliasName => ⟨aliasName, tIdx, [], fwdBody, true⟩

/-- Structurally recursive loop decoding `rem` raw code entries starting at index `i`. -/
@[expose] public def decodeRawCodeEntries (types : List WFuncTy) (typeIndices : List Nat)
    (fnExports : List (Nat × String)) :
    Nat → Nat → Reader → StrSet → List RawWFunc → List RawWFunc →
    Except String (List RawWFunc × Reader)
  | 0, _, cur, _, funcsRev, aliasesRev => .ok (funcsRev.reverse ++ aliasesRev.reverse, cur)
  | rem + 1, i, cur, usedNames, funcsRev, aliasesRev => do
    let (bodySize, rBodySize) ← decodeU32 cur
    let (bodyBytes, rNext) ← rBodySize.readBytes bodySize.toNat
    let (locals, body) ← decodeRawFuncBody i bodyBytes
    let tIdx := typeIndices[i]?.getD 0
    let exps := (fnExports.filter (·.1 == i)).map (·.2)
    let (fnName, isExp, usedNames', aliasesRev') := match exps with
      | [] =>
        let nm := pickFreshFnNameStrSet usedNames ("wasm_fn_" ++ natToDecStr i)
        (nm, false, usedNames.insert nm, aliasesRev)
      | prim :: rest =>
        let newAliases := mkRawExportAliases i tIdx types rest
        (prim, true, usedNames, newAliases.reverse ++ aliasesRev)
    decodeRawCodeEntries types typeIndices fnExports rem (i + 1) rNext usedNames'
      (⟨fnName, tIdx, locals, body, isExp⟩ :: funcsRev) aliasesRev'

/-- Parse Code section (id 10) into `RawWFunc` definitions with collision-free internal names
and forwarding stubs for secondary function export aliases. -/
@[expose] public def decodeRawCodeSection (r : Reader) (fnCount : Nat) (types : List WFuncTy)
    (typeIndices : List Nat) (fnExports : List (Nat × String)) : Except String (List RawWFunc) := do
  let (count, r1) ← decodeU32 r
  if count.toNat != fnCount then
    throw s!"function section count ({fnCount}) != code section count ({count})"
  let usedNames := fnExports.foldl (fun s (_, nm) => s.insert nm) StrSet.empty
  let (funcs, cur) ←
    decodeRawCodeEntries types typeIndices fnExports fnCount 0 r1 usedNames [] []
  cur.ensureEmpty "code section"
  .ok funcs

/-- WebAssembly binary section order rank (`1..9`, `12` DataCount, `10` Code, `11` Data). -/
@[expose] public def wasmSectionRank (secId : UInt8) : Except String Nat :=
  match secId with
  | 1 => .ok 1
  | 2 => .ok 2
  | 3 => .ok 3
  | 4 => .ok 4
  | 5 => .ok 5
  | 6 => .ok 6
  | 7 => .ok 7
  | 8 => .error "start section (id 8) unsupported in WebAssembly normalizer"
  | 9 => .ok 9
  | 12 => .ok 10
  | 10 => .ok 11
  | 11 => .ok 12
  | _ => .error s!"unknown section id {secId}"

/-- Intermediate accumulator for `decodeRawSectionsLoop`. -/
public structure RawSecAcc where
  lastRank : Nat := 0
  types : List WFuncTy := []
  typeIndices : List Nat := []
  numTables : Nat := 0
  memory : Option WMemSpec := none
  globals : List WGlobalDecl := []
  fnExports : List (Nat × String) := []
  funcs : List RawWFunc := []
  dataSegs : List RawWDataSeg := []
  dataCount? : Option Nat := none
  seenCode : Bool := false

/-- Structurally recursive section-decoding loop for `decodeRawWasmBytes` (kernel-reducible,
zero `while`/`repeatM`). -/
@[expose] public def decodeRawSectionsLoop (bs : ByteArray) :
    Nat → Reader → RawSecAcc → Except String RawWModule
  | fuel, cur, acc =>
    if cur.pos < bs.size then
      match fuel with
      | 0 => .error "section loop fuel exhausted"
      | fuel' + 1 => do
        let (secId, r1) ← cur.readU8
        let (secLen, r2) ← decodeU32 r1
        let (secBytes, rNext) ← r2.readBytes secLen.toNat
        if secId == 0 then
          decodeRawSectionsLoop bs fuel' rNext acc
        else
          let rank ← wasmSectionRank secId
          if rank ≤ acc.lastRank then
            throw s!"section {secId} out of order or duplicated"
          let secReader : Reader := ⟨secBytes, 0⟩
          let acc1 := { acc with lastRank := rank }
          let acc2 ← match secId with
            | 1 => do
              let ts ← decodeTypeSection secReader
              pure { acc1 with types := ts }
            | 2 => do
              decodeImportSectionEmpty secReader
              pure acc1
            | 3 => do
              let tis ← decodeFuncSection secReader
              pure { acc1 with typeIndices := tis }
            | 4 => do
              let nt ← decodeTableSectionUnused secReader
              pure { acc1 with numTables := nt }
            | 5 => do
              let mem ← decodeMemorySection secReader
              pure { acc1 with memory := mem }
            | 6 => do
              let globs ← decodeGlobalSection secReader
              pure { acc1 with globals := globs }
            | 7 => do
              let numMems := if acc1.memory.isSome then 1 else 0
              let exps ← decodeExportSectionChecked
                acc1.typeIndices.length acc1.numTables numMems acc1.globals.length secReader
              pure { acc1 with fnExports := exps }
            | 9 => do
              decodeElemSectionEmpty secReader
              pure acc1
            | 12 => do
              let dc ← decodeDataCountSection secReader
              pure { acc1 with dataCount? := some dc }
            | 10 => do
              let fs ← decodeRawCodeSection secReader
                acc1.typeIndices.length acc1.types acc1.typeIndices acc1.fnExports
              pure { acc1 with funcs := fs, seenCode := true }
            | 11 => do
              let ds ← decodeDataSection secReader
              pure { acc1 with dataSegs := ds }
            | _ => throw s!"unexpected section id {secId}"
          decodeRawSectionsLoop bs fuel' rNext acc2
    else do
      if !acc.typeIndices.isEmpty && !acc.seenCode then
        throw "function section present without corresponding code section"
      if let some dc := acc.dataCount? then
        if dc != acc.dataSegs.length then
          throw s!"datacount mismatch ({dc} != {acc.dataSegs.length})"
      .ok { types := acc.types, funcs := acc.funcs, memory := acc.memory,
            globals := acc.globals, dataSegs := acc.dataSegs }

/-- Decode raw `.wasm` binary bytes into a `RawWModule` prior to AST normalization. -/
@[expose] public def decodeRawWasmBytes (bs : ByteArray) : Except String RawWModule := do
  if bs.size < 8 then throw s!"binary too short ({bs.size} bytes < 8-byte wasm header)"
  if bs.extract 0 4 != ⟨#[0x00, 0x61, 0x73, 0x6D]⟩ then
    throw "invalid WebAssembly magic header (expected '\\0asm')"
  if bs.extract 4 8 != ⟨#[0x01, 0x00, 0x00, 0x00]⟩ then
    throw "unsupported WebAssembly binary version (expected version 1)"
  decodeRawSectionsLoop bs (bs.size + 100) ⟨bs, 8⟩ {}

/-! ## AST Normalization Analysis & Helpers -/

/-- Global variable lowering target: kept immutable global, linear-memory slot (legacy mode),
or isolated auxiliary-buffer slot (`isolatedState = true`). -/
public inductive GlobalLoc where
  | imm (newIdx : Nat)
  | mem (addr : UInt32) (ty : WValTy)
  | aux (addr : UInt32) (ty : WValTy)
  deriving Inhabited

/-- Per-function statistics collected prior to single-pass AST rewriting. -/
public structure FnNormStats where
  usesMutI32 : Bool := false
  usesMutI64 : Bool := false
  callsSpilled : Bool := false
  maxExtraI32 : Nat := 0
  maxExtraI64 : Nat := 0
  maxSpillFrameBytes : Nat := 0
  deriving Inhabited

/-- Count `(i32, i64)` items in a `WValTy` list. -/
@[expose] public def countValTys : List WValTy → Nat × Nat
  | [] => (0, 0)
  | .i32 :: ts => let (n32, n64) := countValTys ts; (n32 + 1, n64)
  | .i64 :: ts => let (n32, n64) := countValTys ts; (n32, n64 + 1)

/-- Pure kernel-reducible balanced binary search tree (AVL) over `Nat` (zero opaque `USize` /
`Std.HashSet`). -/
public inductive NatSet where
  | empty
  | node (h : Nat) (k : Nat) (l r : NatSet)
  deriving Inhabited

private def NatSet.height : NatSet → Nat
  | .empty => 0
  | .node h _ _ _ => h

private def NatSet.mkNode (k : Nat) (l r : NatSet) : NatSet :=
  .node (max l.height r.height + 1) k l r

public def NatSet.balance (k : Nat) (l r : NatSet) : NatSet :=
  let hl := l.height
  let hr := r.height
  if hl > hr + 1 then
    match l with
    | .node _ lk ll lr =>
      if ll.height ≥ lr.height then
        NatSet.mkNode lk ll (NatSet.mkNode k lr r)
      else
        match lr with
        | .node _ lrk lrl lrr =>
          NatSet.mkNode lrk (NatSet.mkNode lk ll lrl) (NatSet.mkNode k lrr r)
        | .empty => NatSet.mkNode k l r
    | .empty => NatSet.mkNode k l r
  else if hr > hl + 1 then
    match r with
    | .node _ rk rl rr =>
      if rr.height ≥ rl.height then
        NatSet.mkNode rk (NatSet.mkNode k l rl) rr
      else
        match rl with
        | .node _ rlk rll rlr =>
          NatSet.mkNode rlk (NatSet.mkNode k l rll) (NatSet.mkNode rk rlr rr)
        | .empty => NatSet.mkNode k l r
    | .empty => NatSet.mkNode k l r
  else
    NatSet.mkNode k l r

@[expose] public def NatSet.contains (s : NatSet) (x : Nat) : Bool :=
  match s with
  | .empty => false
  | .node _ k l r =>
    if x < k then l.contains x
    else if x > k then r.contains x
    else true

@[expose] public def NatSet.insert (s : NatSet) (x : Nat) : NatSet :=
  match s with
  | .empty => .node 1 x .empty .empty
  | .node _ k l r =>
    if x < k then NatSet.balance k (l.insert x) r
    else if x > k then NatSet.balance k l (r.insert x)
    else s

mutual
/-- Pre-scan raw instruction sequence to validate global/call indices and compute temp-local
requirements plus internally called function indices. -/
@[expose] public def scanRawSeq (globals : Array WGlobalDecl) (fnParams : Array (List WValTy))
    (maxParams : Nat) : List RawWInstr → FnNormStats → NatSet →
    Except String (FnNormStats × NatSet)
  | [], st, called => .ok (st, called)
  | i :: rest, st, called => do
    let (st1, called1) ← scanRawInstr globals fnParams maxParams i st called
    scanRawSeq globals fnParams maxParams rest st1 called1

/-- Pre-scan one raw instruction. -/
@[expose] public def scanRawInstr (globals : Array WGlobalDecl) (fnParams : Array (List WValTy))
    (maxParams : Nat) (instr : RawWInstr) (st : FnNormStats) (called : NatSet) :
    Except String (FnNormStats × NatSet) :=
  match instr with
  | .block _ body | .loop _ body => scanRawSeq globals fnParams maxParams body st called
  | .if_ _ tb eb => do
    let (st1, c1) ← scanRawSeq globals fnParams maxParams tb st called
    scanRawSeq globals fnParams maxParams eb st1 c1
  | .global_set idx =>
    match globals[idx]? with
    | none => .error s!"global.set index {idx} out of bounds"
    | some g =>
      if !g.mut_ then .error s!"global.set on immutable global {idx}"
      else
        let st' := match g.ty with
          | .i32 => { st with usesMutI32 := true }
          | .i64 => { st with usesMutI64 := true }
        .ok (st', called)
  | .leaf (.global_get idx) =>
    if idx < globals.size then .ok (st, called)
    else .error s!"global.get index {idx} out of bounds"
  | .leaf (.call fnIdx) =>
    match fnParams[fnIdx]? with
    | none => .error s!"call target index {fnIdx} out of bounds"
    | some ps =>
      let called' := called.insert fnIdx
      if ps.length ≤ maxParams then
        .ok (st, called')
      else
        let extra := ps.drop maxParams
        if extra.length > 65536 then
          .error s!"callee {fnIdx} exceeds extra spilled param cap"
        else
          let (n32, n64) := countValTys extra
          let frameBytes := ((8 * extra.length + 15) / 16) * 16
          let st' :=
            { st with
              callsSpilled := true
              maxExtraI32 := max st.maxExtraI32 n32
              maxExtraI64 := max st.maxExtraI64 n64
              maxSpillFrameBytes := max st.maxSpillFrameBytes frameBytes }
          .ok (st', called')
  | .leaf _ => .ok (st, called)
end

/-- Read an unsigned 64-bit little-endian value from `bs` starting at `i`. -/
@[expose] public def readU64LE (bs : ByteArray) (i : Nat) : BitVec 64 :=
  Id.run do
    let mut acc : Nat := 0
    for k in List.range 8 do
      let b := if i + k < bs.size then bs[i + k]!.toNat else 0
      acc := acc ||| (b <<< (8 * k))
    return BitVec.ofNat 64 acc

/-- Read an unsigned 32-bit little-endian value from `bs` starting at `i`. -/
@[expose] public def readU32LE (bs : ByteArray) (i : Nat) : BitVec 32 :=
  Id.run do
    let mut acc : Nat := 0
    for k in List.range 4 do
      let b := if i + k < bs.size then bs[i + k]!.toNat else 0
      acc := acc ||| (b <<< (8 * k))
    return BitVec.ofNat 32 acc

/-- Emit packed little-endian stores (`i64.store`, tail `i32.store`, tail `i32.store8`) for one
data segment into reversed instruction accumulator `acc`. -/
@[expose] public def emitDataSegRev (base : Nat) (bs : ByteArray) :
    Nat → Nat → List WInstr → List WInstr
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if i + 8 ≤ bs.size then
      let addr := BitVec.ofNat 32 (base + i)
      let val := readU64LE bs i
      let align := if (base + i) % 8 == 0 then 3 else 0
      let acc1 :=
        .store .i64 .w64 { offset := 0, align := align } :: .i64_const val :: .i32_const addr :: acc
      emitDataSegRev base bs fuel (i + 8) acc1
    else if i + 4 ≤ bs.size then
      let addr := BitVec.ofNat 32 (base + i)
      let val := readU32LE bs i
      let align := if (base + i) % 4 == 0 then 2 else 0
      let acc1 :=
        .store .i32 .w32 { offset := 0, align := align } :: .i32_const val :: .i32_const addr :: acc
      emitDataSegRev base bs fuel (i + 4) acc1
    else if i < bs.size then
      let addr := BitVec.ofNat 32 (base + i)
      let val := BitVec.ofNat 32 bs[i]!.toNat
      let acc1 :=
        .store .i32 .w8 { offset := 0, align := 0 } :: .i32_const val :: .i32_const addr :: acc
      emitDataSegRev base bs fuel (i + 1) acc1
    else
      acc

/-- Build `__init_data` body: initialize active `Sec 11` data segments, mutable global memory
slots, optional shadow-stack pointer, and `initFlagSlot := 1`. -/
@[expose] public def buildInitDataBody (dataSegs : List RawWDataSeg)
    (mutSlots : List (UInt32 × WValTy × BitVec 64)) (spInit? : Option (UInt32 × BitVec 32))
    (initFlagSlot : UInt32) : List WInstr :=
  Id.run do
    let mut acc : List WInstr := []
    for seg in dataSegs do
      acc := emitDataSegRev seg.offset.toNat seg.data seg.data.size 0 acc
    for (addr, ty, initVal) in mutSlots do
      let addr32 := BitVec.ofNat 32 addr.toNat
      match ty with
      | .i32 =>
        acc := .store .i32 .w32 { offset := 0, align := 2 } ::
          .i32_const (BitVec.ofNat 32 initVal.toNat) :: .i32_const addr32 :: acc
      | .i64 =>
        acc := .store .i64 .w64 { offset := 0, align := 3 } ::
          .i64_const initVal :: .i32_const addr32 :: acc
    if let some (spAddr, spVal) := spInit? then
      acc := .store .i32 .w32 { offset := 0, align := 2 } ::
        .i32_const spVal :: .i32_const (BitVec.ofNat 32 spAddr.toNat) :: acc
    acc := .store .i32 .w32 { offset := 0, align := 2 } ::
      .i32_const 1#32 :: .i32_const (BitVec.ofNat 32 initFlagSlot.toNat) :: acc
    return acc.reverse

/-- Intern a `WFuncTy` in `typesArr`, returning `(idx, typesArr')`. -/
@[expose] public def internFuncTy (typesArr : Array WFuncTy) (ft : WFuncTy) : Nat × Array WFuncTy :=
  match typesArr.findIdx? (· == ft) with
  | some idx => (idx, typesArr)
  | none => (typesArr.size, typesArr.push ft)

/-- Pick a function name not colliding with `existingNames`. -/
@[expose] public def pickFreshFnName (existing : List String) (base : String) : String :=
  if !existing.contains base then base
  else
    let rec go (fuel k : Nat) : String :=
      let cand := base ++ "_" ++ natToDecStr k
      if !existing.contains cand then cand
      else match fuel with
        | 0 => cand
        | f + 1 => go f (k + 1)
    go (existing.length + 1) 0

/-- Check half-open interval overlap `[a, a+aw)` vs `[b, b+bw)`. -/
@[expose] public def intervalsOverlap (a aw b bw : Nat) : Bool :=
  a < b + bw && b < a + aw

/-- Normalized slot, global, data-segment, and auxiliary-region allocation plan. -/
public structure WNormPlan where
  immGlobals : List WGlobalDecl := []
  globalLocs : Array GlobalLoc := #[]
  mutSlots : List (UInt32 × WValTy × BitVec 64) := []
  spInit? : Option (UInt32 × BitVec 32) := none
  spCanShareG0 : Bool := false
  needInit : Bool := false
  auxBytes : Nat := 0
  auxInits : List (UInt32 × WValTy × BitVec 64) := []
  auxSpSlot? : Option UInt32 := none
  auxStackBase : UInt32 := 0
  auxStackTop : UInt32 := 0
  deriving Inhabited

/-- Validate and allocate global slots and shadow-stack configuration (supporting both
isolated auxiliary state and legacy linear-memory mode). -/
@[expose] public def planGlobalsAndSlots (cfg : WNormConfig) (raw : RawWModule)
    (hasSpilledFn : Bool) : Except String WNormPlan := do
  let hasMutGlobals := raw.globals.any (·.mut_)
  if cfg.isolatedState then
    if !raw.dataSegs.isEmpty && raw.memory.isNone then
      throw "normalizeRawModule: linear memory section required for active data segments"
    if !validateDataSegs raw.memory raw.dataSegs then
      throw "normalizeRawModule: active data segment exceeds initial linear memory bounds"
    let mut immGlobals : Array WGlobalDecl := #[]
    let mut locs : Array GlobalLoc := Array.emptyWithCapacity raw.globals.length
    let mut auxInits : Array (UInt32 × WValTy × BitVec 64) := #[]
    let mut cursor : Nat := 0
    for g in raw.globals do
      if !g.mut_ then
        locs := locs.push (.imm immGlobals.size)
        immGlobals := immGlobals.push g
      else
        if cursor + 8 > 2 ^ 32 then
          throw "normalizeRawModule: auxiliary mutable global buffer overflow"
        let addr := UInt32.ofNat cursor
        locs := locs.push (.aux addr g.ty)
        auxInits := auxInits.push (addr, g.ty, g.init)
        cursor := cursor + 8
    let (auxSpSlot?, auxStackBase, auxStackTop, auxBytes) ←
      if hasSpilledFn then
        if cfg.auxStackBytes < 16 || cfg.auxStackBytes % 16 != 0 then
          throw s!"normalizeRawModule: invalid auxStackBytes {cfg.auxStackBytes}"
        if cursor + 8 > 2 ^ 32 then
          throw "normalizeRawModule: auxiliary buffer overflow allocating shadow stack slot"
        let spSlot := UInt32.ofNat cursor
        let cursor1 := cursor + 8
        let stackBase := ((cursor1 + 15) / 16) * 16
        let stackTop := stackBase + cfg.auxStackBytes
        if stackTop + 16 > 2 ^ 32 then
          throw "normalizeRawModule: auxiliary shadow stack exceeds 32-bit address space"
        auxInits := auxInits.push (spSlot, .i32, BitVec.ofNat 64 stackTop)
        pure (some spSlot, UInt32.ofNat stackBase, UInt32.ofNat stackTop, stackTop)
      else
        if cursor > 2 ^ 32 then
          throw "normalizeRawModule: auxiliary buffer size exceeds 32-bit range"
        pure (none, (0 : UInt32), (0 : UInt32), cursor)
    .ok
      { immGlobals := immGlobals.toList
        globalLocs := locs
        needInit := false
        auxBytes := auxBytes
        auxInits := auxInits.toList
        auxSpSlot? := auxSpSlot?
        auxStackBase := auxStackBase
        auxStackTop := auxStackTop }
  else
    let spCanShareG0 :=
      match raw.globals[0]? with
      | some g0 => g0.mut_ && g0.ty == .i32 && (!hasSpilledFn || g0.init.toNat ≥ 1024)
      | none => false
    let needSpSlot := hasSpilledFn || spCanShareG0
    let needInit := !raw.dataSegs.isEmpty || hasMutGlobals || hasSpilledFn
    if needInit && raw.memory.isNone then
      throw "normalizeRawModule: linear memory section required for normalization"
    let mut immGlobals : Array WGlobalDecl := #[]
    let mut locs : Array GlobalLoc := Array.emptyWithCapacity raw.globals.length
    let mut mutSlots : Array (UInt32 × WValTy × BitVec 64) := #[]
    let mut extraCursor : Nat :=
      ((min cfg.spSlot.toNat cfg.initFlagSlot.toNat) / 8) * 8
    for (g, gIdx) in raw.globals.zipIdx do
      if !g.mut_ then
        locs := locs.push (.imm immGlobals.size)
        immGlobals := immGlobals.push g
      else if gIdx == 0 && spCanShareG0 then
        locs := locs.push (.mem cfg.spSlot .i32)
        mutSlots := mutSlots.push (cfg.spSlot, .i32, g.init)
      else
        if extraCursor < 8 then
          throw "normalizeRawModule: exhausted null-guard slot space for mutable globals"
        extraCursor := extraCursor - 8
        let addr := UInt32.ofNat extraCursor
        locs := locs.push (.mem addr g.ty)
        mutSlots := mutSlots.push (addr, g.ty, g.init)
    let initBytes := (raw.memory.map (·.initPages)).getD 0 * 65536
    let spInit? ←
      if hasSpilledFn && !spCanShareG0 then
        let initPages := (raw.memory.map (·.initPages)).getD 0
        if initPages == 0 then
          throw "normalizeRawModule: memory initPages >= 1 required for shadow stack"
        let spNat := min (initPages * 65536) 0xFFFFFFF0
        pure (some (cfg.spSlot, BitVec.ofNat 32 spNat))
      else
        pure none
    -- Check interval bounds & non-overlap among reserved slots and data segments
    let mut intervals : List (Nat × Nat) := []
    if needInit then
      intervals := (cfg.initFlagSlot.toNat, 4) :: intervals
    if needSpSlot then
      intervals := (cfg.spSlot.toNat, 4) :: intervals
    for (addr, ty, _) in mutSlots do
      if !(addr == cfg.spSlot && needSpSlot) then
        intervals := (addr.toNat, ty.bitWidth / 8) :: intervals
    for (s, w) in intervals do
      if s + w > 2 ^ 32 || (needInit && s + w > initBytes) then
        throw s!"normalizeRawModule: slot {s} overflows initial memory/address space"
    let revInts := intervals.reverse
    for i in List.range revInts.length do
      let (s1, w1) := revInts[i]!
      for j in (List.range revInts.length).drop (i + 1) do
        let (s2, w2) := revInts[j]!
        if intervalsOverlap s1 w1 s2 w2 then
          throw s!"normalizeRawModule: overlapping slot addresses {s1} and {s2}"
    for seg in raw.dataSegs do
      let base := seg.offset.toNat
      let len := seg.data.size
      if base + len > 2 ^ 32 || base + len > initBytes then
        let msg :=
          s!"normalizeRawModule: data segment [{base}, {base + len}) OOB (init={initBytes})"
        throw msg
      for (s, w) in intervals do
        if intervalsOverlap base len s w then
          throw s!"normalizeRawModule: data segment [{base}, {base + len}) overlaps slot {s}"
    .ok
      { immGlobals := immGlobals.toList
        globalLocs := locs
        mutSlots := mutSlots.toList
        spInit? := spInit?
        spCanShareG0 := spCanShareG0
        needInit := needInit }

/-! ## AST Rewriting (Mutable Globals & Call/Callee Spill) -/

/-- Context for rewriting one function body. -/
public structure FnRewriteCtx where
  cfg : WNormConfig
  rawTypes : Array WFuncTy
  fnParams : Array (List WValTy)
  globalLocs : Array GlobalLoc
  fnShift : Nat
  spTmpIdx : Nat
  i64GlobTmpIdx : Nat
  i32ArgBase : Nat
  i64ArgBase : Nat
  auxSpSlot? : Option UInt32 := none
  auxStackBase : UInt32 := 0
  auxStackTop : UInt32 := 0
  deriving Inhabited

/-- Emit spilled caller sequence for `.call callee` when `calleeParams.length > maxParams`. -/
@[expose] public def emitSpilledCall (ctx : FnRewriteCtx) (callee : Nat) (extra : List WValTy)
    (acc : Array WInstr) : Array WInstr := Id.run do
  let frameBytes := ((8 * extra.length + 15) / 16) * 16
  let mut i32C := 0
  let mut i64C := 0
  let mut slots : Array (WValTy × Nat) := Array.emptyWithCapacity extra.length
  for vt in extra do
    match vt with
    | .i32 =>
      slots := slots.push (.i32, ctx.i32ArgBase + i32C)
      i32C := i32C + 1
    | .i64 =>
      slots := slots.push (.i64, ctx.i64ArgBase + i64C)
      i64C := i64C + 1
  let mut out := acc
  for (_, lidx) in slots.reverse do
    out := out.push (.local_set lidx)
  match ctx.auxSpSlot? with
  | some auxSpSlot =>
    let spSlot32 := BitVec.ofNat 32 auxSpSlot.toNat
    let minSp32 := BitVec.ofNat 32 (ctx.auxStackBase.toNat + frameBytes)
    out := out.push (.i32_const spSlot32)
    out := out.push (.aux_load .i32 {})
    out := out.push (.local_tee ctx.spTmpIdx)
    out := out.push (.i32_const minSp32)
    out := out.push (.relop .i32 .lt_u)
    out := out.push (.if_ .empty [.unreachable] [])
    out := out.push (.i32_const spSlot32)
    out := out.push (.local_get ctx.spTmpIdx)
    out := out.push (.i32_const (BitVec.ofNat 32 frameBytes))
    out := out.push (.binop .i32 .sub)
    out := out.push (.local_tee ctx.spTmpIdx)
    out := out.push (.aux_store .i32 {})
    for j in List.range slots.size do
      let (vt, lidx) := slots[j]!
      let off := UInt32.ofNat (8 * j)
      out := out.push (.local_get ctx.spTmpIdx)
      out := out.push (.local_get lidx)
      out := out.push (.aux_store vt { offset := off, align := 0 })
    out := out.push (.call (callee + ctx.fnShift))
    out := out.push (.i32_const spSlot32)
    out := out.push (.local_get ctx.spTmpIdx)
    out := out.push (.i32_const (BitVec.ofNat 32 frameBytes))
    out := out.push (.binop .i32 .add)
    out := out.push (.aux_store .i32 {})
    return out
  | none =>
    let spAddr32 := BitVec.ofNat 32 ctx.cfg.spSlot.toNat
    out := out.push (.i32_const spAddr32)
    out := out.push (.i32_const spAddr32)
    out := out.push (.load .i32 .w32 false { offset := 0, align := 2 })
    out := out.push (.i32_const (BitVec.ofNat 32 frameBytes))
    out := out.push (.binop .i32 .sub)
    out := out.push (.local_tee ctx.spTmpIdx)
    out := out.push (.store .i32 .w32 { offset := 0, align := 2 })
    for j in List.range slots.size do
      let (vt, lidx) := slots[j]!
      let off := UInt32.ofNat (8 * j)
      out := out.push (.local_get ctx.spTmpIdx)
      out := out.push (.local_get lidx)
      out := out.push <| match vt with
        | .i32 => .store .i32 .w32 { offset := off, align := 2 }
        | .i64 => .store .i64 .w64 { offset := off, align := 3 }
    out := out.push (.call (callee + ctx.fnShift))
    out := out.push (.i32_const spAddr32)
    out := out.push (.local_get ctx.spTmpIdx)
    out := out.push (.i32_const (BitVec.ofNat 32 frameBytes))
    out := out.push (.binop .i32 .add)
    out := out.push (.store .i32 .w32 { offset := 0, align := 2 })
    return out

/-- Remap a `WBlockTy` against `rawTypes` and intern into `typesArr`. -/
@[expose] public def remapBlockTy (rawTypes : Array WFuncTy) (typesArr : Array WFuncTy) :
    WBlockTy → Except String (WBlockTy × Array WFuncTy)
  | .empty => .ok (.empty, typesArr)
  | .val t => .ok (.val t, typesArr)
  | .inline ft => .ok (.inline ft, typesArr)
  | .func idx =>
    match rawTypes[idx]? with
    | none => .error s!"invalid block type index {idx}"
    | some ft =>
      let (newIdx, typesArr') := internFuncTy typesArr ft
      .ok (.func newIdx, typesArr')

mutual
/-- Rewrite a sequence of raw instructions into `acc`, threading `typesArr`. -/
@[expose] public def rewriteRawSeq (ctx : FnRewriteCtx) :
    List RawWInstr → Array WInstr → Array WFuncTy →
    Except String (Array WInstr × Array WFuncTy)
  | [], acc, typesArr => .ok (acc, typesArr)
  | i :: rest, acc, typesArr => do
    let (acc1, types1) ← rewriteRawInstr ctx i acc typesArr
    rewriteRawSeq ctx rest acc1 types1

/-- Rewrite one raw instruction into `acc`, threading `typesArr`. -/
@[expose] public def rewriteRawInstr (ctx : FnRewriteCtx) (instr : RawWInstr)
    (acc : Array WInstr) (typesArr : Array WFuncTy) :
    Except String (Array WInstr × Array WFuncTy) :=
  match instr with
  | .block bt body => do
    let (bt', types1) ← remapBlockTy ctx.rawTypes typesArr bt
    let (bodyArr, types2) ← rewriteRawSeq ctx body #[] types1
    .ok (acc.push (.block bt' bodyArr.toList), types2)
  | .loop bt body => do
    let (bt', types1) ← remapBlockTy ctx.rawTypes typesArr bt
    let (bodyArr, types2) ← rewriteRawSeq ctx body #[] types1
    .ok (acc.push (.loop bt' bodyArr.toList), types2)
  | .if_ bt tb eb => do
    let (bt', types1) ← remapBlockTy ctx.rawTypes typesArr bt
    let (tbArr, types2) ← rewriteRawSeq ctx tb #[] types1
    let (ebArr, types3) ← rewriteRawSeq ctx eb #[] types2
    .ok (acc.push (.if_ bt' tbArr.toList ebArr.toList), types3)
  | .global_set idx =>
    match ctx.globalLocs[idx]? with
    | some (.mem addr ty) =>
      let addr32 := BitVec.ofNat 32 addr.toNat
      let out := match ty with
        | .i32 =>
          acc.push (.local_set ctx.spTmpIdx)
            |>.push (.i32_const addr32)
            |>.push (.local_get ctx.spTmpIdx)
            |>.push (.store .i32 .w32 { offset := 0, align := 2 })
        | .i64 =>
          acc.push (.local_set ctx.i64GlobTmpIdx)
            |>.push (.i32_const addr32)
            |>.push (.local_get ctx.i64GlobTmpIdx)
            |>.push (.store .i64 .w64 { offset := 0, align := 3 })
      .ok (out, typesArr)
    | some (.aux addr ty) =>
      let addr32 := BitVec.ofNat 32 addr.toNat
      let out := match ty with
        | .i32 =>
          acc.push (.local_set ctx.spTmpIdx)
            |>.push (.i32_const addr32)
            |>.push (.local_get ctx.spTmpIdx)
            |>.push (.aux_store .i32 {})
        | .i64 =>
          acc.push (.local_set ctx.i64GlobTmpIdx)
            |>.push (.i32_const addr32)
            |>.push (.local_get ctx.i64GlobTmpIdx)
            |>.push (.aux_store .i64 {})
      .ok (out, typesArr)
    | _ => .error s!"global.set on non-mutable global {idx}"
  | .leaf (.global_get idx) =>
    match ctx.globalLocs[idx]? with
    | some (.imm newIdx) => .ok (acc.push (.global_get newIdx), typesArr)
    | some (.mem addr ty) =>
      let addr32 := BitVec.ofNat 32 addr.toNat
      let ld := match ty with
        | .i32 => WInstr.load .i32 .w32 false { offset := 0, align := 2 }
        | .i64 => WInstr.load .i64 .w64 false { offset := 0, align := 3 }
      .ok (acc.push (.i32_const addr32) |>.push ld, typesArr)
    | some (.aux addr ty) =>
      let addr32 := BitVec.ofNat 32 addr.toNat
      .ok (acc.push (.i32_const addr32) |>.push (.aux_load ty {}), typesArr)
    | none => .error s!"global.get index {idx} out of bounds"
  | .leaf (.call callee) =>
    match ctx.fnParams[callee]? with
    | none => .error s!"call target index {callee} out of bounds"
    | some cParams =>
      if cParams.length ≤ ctx.cfg.maxParams then
        .ok (acc.push (.call (callee + ctx.fnShift)), typesArr)
      else
        .ok (emitSpilledCall ctx callee (cParams.drop ctx.cfg.maxParams) acc, typesArr)
  | .leaf other => .ok (acc.push other, typesArr)
end

/-- Normalize a single raw function body and local declarations. -/
@[expose] public def normalizeOneFunc (cfg : WNormConfig) (rawTypes : Array WFuncTy)
    (fnParams : Array (List WValTy)) (globalLocs : Array GlobalLoc)
    (calledFns : NatSet) (spResetVal? : Option (BitVec 32))
    (needInit : Bool) (fnShift : Nat) (auxSpSlot? : Option UInt32)
    (auxStackBase auxStackTop : UInt32) (fnIdx : Nat) (f : RawWFunc)
    (newTypeIdx : Nat) (stats : FnNormStats) (typesArr : Array WFuncTy) :
    Except String (WFunc × Array WFuncTy) := do
  let origParams := fnParams[fnIdx]!
  let k := origParams.length
  let spilledParams := origParams.drop cfg.maxParams
  let extraBase := min k cfg.maxParams
  let tempBase := k + f.locals.length
  let needSpTmp := !spilledParams.isEmpty || stats.callsSpilled || stats.usesMutI32
  let needI64GlobTmp := stats.usesMutI64
  let spTmpIdx := tempBase
  let i64GlobTmpIdx := tempBase + (if needSpTmp then 1 else 0)
  let i32ArgBase := i64GlobTmpIdx + (if needI64GlobTmp then 1 else 0)
  let i64ArgBase := i32ArgBase + stats.maxExtraI32
  let extraTempLocals : List WValTy :=
    (if needSpTmp then [.i32] else []) ++
    (if needI64GlobTmp then [.i64] else []) ++
    List.replicate stats.maxExtraI32 .i32 ++
    List.replicate stats.maxExtraI64 .i64
  let newLocals := spilledParams ++ f.locals ++ extraTempLocals
  let mut entryPrefix : Array WInstr := #[]
  if needInit && f.isExported then
    entryPrefix := entryPrefix.push (.block .empty
      [ .i32_const (BitVec.ofNat 32 cfg.initFlagSlot.toNat)
      , .load .i32 .w32 false { offset := 0, align := 2 }
      , .br_if 0
      , .call 0
      ])
  if cfg.resetSpOnExportedEntry && f.isExported && !calledFns.contains fnIdx &&
      spilledParams.isEmpty then
    if let some spSlot := auxSpSlot? then
      entryPrefix := entryPrefix.push (.i32_const (BitVec.ofNat 32 spSlot.toNat))
      entryPrefix := entryPrefix.push (.i32_const (BitVec.ofNat 32 auxStackTop.toNat))
      entryPrefix := entryPrefix.push (.aux_store .i32 {})
    else if let some spVal := spResetVal? then
      entryPrefix := entryPrefix.push (.i32_const (BitVec.ofNat 32 cfg.spSlot.toNat))
      entryPrefix := entryPrefix.push (.i32_const spVal)
      entryPrefix := entryPrefix.push (.store .i32 .w32 { offset := 0, align := 2 })
  if !spilledParams.isEmpty then
    match auxSpSlot? with
    | some spSlot =>
      entryPrefix := entryPrefix.push (.i32_const (BitVec.ofNat 32 spSlot.toNat))
      entryPrefix := entryPrefix.push (.aux_load .i32 {})
      entryPrefix := entryPrefix.push (.local_set spTmpIdx)
      for j in List.range spilledParams.length do
        let vt := spilledParams[j]!
        let off := UInt32.ofNat (8 * j)
        entryPrefix := entryPrefix.push (.local_get spTmpIdx)
        entryPrefix := entryPrefix.push (.aux_load vt { offset := off, align := 0 })
        entryPrefix := entryPrefix.push (.local_set (extraBase + j))
    | none =>
      entryPrefix := entryPrefix.push (.i32_const (BitVec.ofNat 32 cfg.spSlot.toNat))
      entryPrefix := entryPrefix.push (.load .i32 .w32 false { offset := 0, align := 2 })
      entryPrefix := entryPrefix.push (.local_set spTmpIdx)
      for j in List.range spilledParams.length do
        let vt := spilledParams[j]!
        let off := UInt32.ofNat (8 * j)
        entryPrefix := entryPrefix.push (.local_get spTmpIdx)
        entryPrefix := entryPrefix.push <| match vt with
          | .i32 => .load .i32 .w32 false { offset := off, align := 2 }
          | .i64 => .load .i64 .w64 false { offset := off, align := 3 }
        entryPrefix := entryPrefix.push (.local_set (extraBase + j))
  let ctx : FnRewriteCtx :=
    { cfg, rawTypes, fnParams, globalLocs, fnShift,
      spTmpIdx, i64GlobTmpIdx, i32ArgBase, i64ArgBase,
      auxSpSlot?, auxStackBase, auxStackTop }
  let (bodyArr, typesArr') ← rewriteRawSeq ctx f.body entryPrefix typesArr
  .ok ({ name := f.name, typeIdx := newTypeIdx, locals := newLocals, body := bodyArr.toList },
       typesArr')

/-! ## Untrusted Tiny-Callee Inliner -/

/-- Summary counters from `inlineRawModuleWithStats`. -/
public structure WInlineStats where
  roundsRun : Nat := 0
  beforeCalls : Nat := 0
  afterCalls : Nat := 0
  inlinedSites : Nat := 0
  forwardedSites : Nat := 0
  expandedSites : Nat := 0
  deriving Inhabited

/-- Per-callee metadata determining whether direct calls can be inlined. -/
public structure CalleeInlineInfo where
  eligible : Bool := false
  instrCount : Nat := 0
  needsWrap : Bool := false
  forwardTarget? : Option Nat := none
  deriving Inhabited

/-- Per-caller state during one inlining pass (reuses typed scratch locals across sibling
sites in the same round). -/
public structure InlineState where
  poolI32 : Array Nat := #[]
  poolI64 : Array Nat := #[]
  addedLocals : Array WValTy := #[]
  curInstrs : Nat := 0
  addedInstrs : Nat := 0
  forwardedCount : Nat := 0
  expandedCount : Nat := 0
  deriving Inhabited

mutual
/-- Count instructions recursively across structured `RawWInstr` control trees. -/
@[expose] public def rawSeqCount : List RawWInstr → Nat
  | [] => 0
  | i :: rest => rawInstrCount i + rawSeqCount rest

/-- Count instructions recursively inside a single `RawWInstr`. -/
@[expose] public def rawInstrCount : RawWInstr → Nat
  | .block _ body | .loop _ body => 1 + rawSeqCount body
  | .if_ _ tb eb => 1 + rawSeqCount tb + rawSeqCount eb
  | .global_set _ | .leaf _ => 1
end

mutual
/-- Collect direct call target indices in `instrs`. -/
@[expose] public def rawSeqCalls (acc : Array Nat) : List RawWInstr → Array Nat
  | [] => acc
  | i :: rest => rawSeqCalls (rawInstrCalls acc i) rest

/-- Collect direct call target indices inside a single `RawWInstr`. -/
@[expose] public def rawInstrCalls (acc : Array Nat) : RawWInstr → Array Nat
  | .block _ body | .loop _ body => rawSeqCalls acc body
  | .if_ _ tb eb => rawSeqCalls (rawSeqCalls acc tb) eb
  | .leaf (.call idx) => acc.push idx
  | _ => acc
end

/-- Count total static direct `.call` instructions across a function list. -/
@[expose] public def countModuleCalls (funcs : List RawWFunc) : Nat :=
  funcs.foldl (fun acc f => acc + (rawSeqCalls #[] f.body).size) 0

/-- Check whether `bt` references a valid type index `< numTypes`. -/
@[expose] public def checkRawBlockTy (numTypes : Nat) : WBlockTy → Bool
  | .empty | .val _ | .inline _ => true
  | .func idx => idx < numTypes

mutual
/-- Verify a callee instruction sequence has valid local/call/branch indices and return
whether an outer wrapper `block` is needed (`return_`, outer `br*`, or top-level
`unreachable`). Returns `none` if any index or branch target is out of bounds. -/
@[expose] public def checkCalleeSeq (numTypes numFuncs numLocals depth : Nat) (needWrap : Bool) :
    List RawWInstr → Option Bool
  | [] => some needWrap
  | i :: rest => do
    let w1 ← checkCalleeInstr numTypes numFuncs numLocals depth needWrap i
    checkCalleeSeq numTypes numFuncs numLocals depth w1 rest

/-- Verify one callee instruction at nesting `depth`. -/
@[expose] public def checkCalleeInstr (numTypes numFuncs numLocals depth : Nat) (needWrap : Bool) :
    RawWInstr → Option Bool
  | .block bt body | .loop bt body =>
    if checkRawBlockTy numTypes bt then
      checkCalleeSeq numTypes numFuncs numLocals (depth + 1) needWrap body
    else none
  | .if_ bt tb eb => do
    if !checkRawBlockTy numTypes bt then none
    let w1 ← checkCalleeSeq numTypes numFuncs numLocals (depth + 1) needWrap tb
    checkCalleeSeq numTypes numFuncs numLocals (depth + 1) w1 eb
  | .global_set _ => some needWrap
  | .leaf (.call fnIdx) => if fnIdx < numFuncs then some needWrap else none
  | .leaf (.local_get idx) | .leaf (.local_set idx) | .leaf (.local_tee idx) =>
    if idx < numLocals then some needWrap else none
  | .leaf .return_ => some true
  | .leaf (.br t) | .leaf (.br_if t) =>
    if t > depth then none else some (needWrap || t == depth)
  | .leaf (.br_table targets defT) =>
    if defT > depth || targets.any (· > depth) then none
    else some (needWrap || defT == depth || targets.any (· == depth))
  | .leaf .unreachable => some (needWrap || depth == 0)
  | .leaf _ => some needWrap
end

/-- Match a prefix `[local.get 0, ..., local.get (n - 1)]`, returning the remaining tail. -/
@[expose] public def matchParamPrefix (n : Nat) : Nat → List RawWInstr → Option (List RawWInstr)
  | k, xs =>
    if k ≥ n then some xs
    else match xs with
      | .leaf (.local_get idx) :: rest =>
        if idx == k then matchParamPrefix n (k + 1) rest else none
      | _ => none

/-- Detect pure identity-forwarding thunks (`[local.get 0 .. local.get (n-1), call target]`)
with no extra locals and identical signature to `target`. -/
@[expose] public def matchIdentityForward? (rawTypes : Array WFuncTy) (funcs : Array RawWFunc)
    (calleeIdx : Nat) (callee : RawWFunc) (calleeFt : WFuncTy) : Option Nat :=
  if !callee.locals.isEmpty then none
  else
    match matchParamPrefix calleeFt.params.length 0 callee.body with
    | some [.leaf (.call target)] =>
      if target != calleeIdx then
        match funcs[target]? with
        | some tf =>
          match rawTypes[tf.typeIdx]? with
          | some tft => if tft == calleeFt then some target else none
          | none => none
        | none => none
      else none
    | _ => none

/-- Structurally recursive DFS loop for `canReachSelf` (bounded by `adj.size`, zero `while`). -/
@[expose] public def canReachSelfLoop (adj : Array (Array Nat)) (start : Nat) :
    Nat → Array Bool → Array Nat → Bool
  | 0, _, _ => false
  | fuel + 1, vis, stk =>
    if stk.isEmpty then false
    else
      let u := stk.back!
      let stk0 := stk.pop
      let (found, vis', stk') := Id.run do
        let mut visM := vis
        let mut stkM := stk0
        for v in adj[u]! do
          if v == start then return (true, visM, stkM)
          if v < adj.size && !visM[v]! then
            visM := visM.set! v true
            stkM := stkM.push v
        return (false, visM, stkM)
      if found then true else canReachSelfLoop adj start fuel vis' stk'

/-- Check whether `start` can reach itself via ≥ 1 direct `call` edges (self or mutual
recursion). -/
@[expose] public def canReachSelf (adj : Array (Array Nat)) (start : Nat) : Bool := Id.run do
  let n := adj.size
  let mut vis := Array.replicate n false
  let mut stk : Array Nat := #[]
  for v in adj[start]! do
    if v == start then return true
    if v < n && !vis[v]! then
      vis := vis.set! v true
      stk := stk.push v
  return canReachSelfLoop adj start n vis stk

/-- Build per-function inlinability metadata over a module snapshot. -/
@[expose] public def buildCalleeInfos (cfg : WNormConfig) (rawTypes : Array WFuncTy)
    (funcs : Array RawWFunc) : Array CalleeInlineInfo := Id.run do
  let n := funcs.size
  let mut adj : Array (Array Nat) := Array.emptyWithCapacity n
  for f in funcs do
    let rawCalls := rawSeqCalls #[] f.body
    let mut seen : NatSet := .empty
    let mut uniq : Array Nat := #[]
    for c in rawCalls do
      if c < n && !seen.contains c then
        seen := seen.insert c
        uniq := uniq.push c
    adj := adj.push uniq
  let mut infos : Array CalleeInlineInfo := Array.emptyWithCapacity n
  for i in List.range n do
    let f := funcs[i]!
    let some ft := rawTypes[f.typeIdx]?
      | infos := infos.push {}
        continue
    let cnt := rawSeqCount f.body
    if ft.params.length > cfg.maxParams || cnt > cfg.inlineMaxInstrs ||
        canReachSelf adj i then
      infos := infos.push { instrCount := cnt }
      continue
    let numLocals := ft.params.length + f.locals.length
    match checkCalleeSeq rawTypes.size n numLocals 0 false f.body with
    | none => infos := infos.push { instrCount := cnt }
    | some needsWrap =>
      let fwd? := matchIdentityForward? rawTypes funcs i f ft
      infos := infos.push
        { eligible := true, instrCount := cnt, needsWrap := needsWrap, forwardTarget? := fwd? }
  return infos

mutual
/-- Rewrite callee instructions for inlining: remap local indices and rewrite `return_` to
`br depth` targeting the outer wrapper `block`. -/
private def rewriteInlinedSeq (localMap : Array Nat) (depth : Nat)
    (acc : Array RawWInstr) : List RawWInstr → Array RawWInstr
  | [] => acc
  | i :: rest =>
    let acc1 := rewriteInlinedInstr localMap depth acc i
    rewriteInlinedSeq localMap depth acc1 rest

/-- Rewrite one callee instruction during inlining. -/
private def rewriteInlinedInstr (localMap : Array Nat) (depth : Nat)
    (acc : Array RawWInstr) : RawWInstr → Array RawWInstr
  | .block bt body =>
    let b := rewriteInlinedSeq localMap (depth + 1) #[] body
    acc.push (.block bt b.toList)
  | .loop bt body =>
    let b := rewriteInlinedSeq localMap (depth + 1) #[] body
    acc.push (.loop bt b.toList)
  | .if_ bt tb eb =>
    let tb' := rewriteInlinedSeq localMap (depth + 1) #[] tb
    let eb' := rewriteInlinedSeq localMap (depth + 1) #[] eb
    acc.push (.if_ bt tb'.toList eb'.toList)
  | .global_set idx => acc.push (.global_set idx)
  | .leaf (.local_get idx) => acc.push (.leaf (.local_get (localMap.getD idx idx)))
  | .leaf (.local_set idx) => acc.push (.leaf (.local_set (localMap.getD idx idx)))
  | .leaf (.local_tee idx) => acc.push (.leaf (.local_tee (localMap.getD idx idx)))
  | .leaf .return_ => acc.push (.leaf (.br depth))
  | .leaf other => acc.push (.leaf other)
end

/-- Emit an inlined callee expansion at a direct `.call` site, reusing per-round typed scratch
locals, zero-initializing non-param callee locals, and wrapping in a typed `block` when
needed. -/
public def emitInlinedCallee (baseNumLocals : Nat) (calleeFt : WFuncTy) (callee : RawWFunc)
    (needsWrap : Bool) (acc : Array RawWInstr) (st : InlineState) (cost : Nat) :
    Array RawWInstr × InlineState := Id.run do
  let nParams := calleeFt.params.length
  let nLocs := callee.locals.length
  let mut poolI32 := st.poolI32
  let mut poolI64 := st.poolI64
  let mut addedLocals := st.addedLocals
  let mut usedI32 : Nat := 0
  let mut usedI64 : Nat := 0
  let mut localMap : Array Nat := Array.emptyWithCapacity (nParams + nLocs)
  let assignLocal (ty : WValTy) (p32 p64 : Array Nat) (added : Array WValTy)
      (u32 u64 : Nat) : Nat × Array Nat × Array Nat × Array WValTy × Nat × Nat :=
    match ty with
    | .i32 =>
      if u32 < p32.size then (p32[u32]!, p32, p64, added, u32 + 1, u64)
      else
        let idx := baseNumLocals + added.size
        (idx, p32.push idx, p64, added.push .i32, u32 + 1, u64)
    | .i64 =>
      if u64 < p64.size then (p64[u64]!, p32, p64, added, u32, u64 + 1)
      else
        let idx := baseNumLocals + added.size
        (idx, p32, p64.push idx, added.push .i64, u32, u64 + 1)
  for ty in calleeFt.params do
    let (idx, p32, p64, add', u32, u64) :=
      assignLocal ty poolI32 poolI64 addedLocals usedI32 usedI64
    poolI32 := p32; poolI64 := p64; addedLocals := add'; usedI32 := u32; usedI64 := u64
    localMap := localMap.push idx
  for ty in callee.locals do
    let (idx, p32, p64, add', u32, u64) :=
      assignLocal ty poolI32 poolI64 addedLocals usedI32 usedI64
    poolI32 := p32; poolI64 := p64; addedLocals := add'; usedI32 := u32; usedI64 := u64
    localMap := localMap.push idx
  let mut out := acc
  -- Pop arguments from operand stack in reverse order into param scratch locals.
  for k in List.range nParams do
    let pIdx := nParams - 1 - k
    out := out.push (.leaf (.local_set localMap[pIdx]!))
  -- Explicitly zero-initialize non-param locals so loop-inlined calls observe fresh zeros.
  for j in List.range nLocs do
    let locIdx := localMap[nParams + j]!
    match callee.locals[j]! with
    | .i32 => out := out.push (.leaf (.i32_const 0#32)) |>.push (.leaf (.local_set locIdx))
    | .i64 => out := out.push (.leaf (.i64_const 0#64)) |>.push (.leaf (.local_set locIdx))
  let rewritten := rewriteInlinedSeq localMap 0 #[] callee.body
  if needsWrap then
    let wrapBt : WBlockTy := match calleeFt.results with
      | [] => .empty
      | [t] => .val t
      | rs => .inline { params := [], results := rs }
    out := out.push (.block wrapBt rewritten.toList)
  else
    out := out ++ rewritten
  let newCur := if st.curInstrs + cost > 0 then st.curInstrs + cost - 1 else 0
  let st' : InlineState :=
    { poolI32 := poolI32
      poolI64 := poolI64
      addedLocals := addedLocals
      curInstrs := newCur
      addedInstrs := st.addedInstrs + cost
      forwardedCount := st.forwardedCount
      expandedCount := st.expandedCount + 1 }
  return (out, st')

/-- Attempt to inline one `.call calleeIdx` site inside `callerIdx`. -/
@[expose] public def inlineCallSite (cfg : WNormConfig) (callerIdx baseNumLocals : Nat)
    (rawTypes : Array WFuncTy) (snap : Array RawWFunc) (infos : Array CalleeInlineInfo)
    (calleeIdx : Nat) (acc : Array RawWInstr) (st : InlineState) :
    Array RawWInstr × InlineState :=
  if calleeIdx == callerIdx then
    (acc.push (.leaf (.call calleeIdx)), st)
  else
    match infos[calleeIdx]?, snap[calleeIdx]? with
    | some info, some callee =>
      if !info.eligible then
        (acc.push (.leaf (.call calleeIdx)), st)
      else if let some target := info.forwardTarget? then
        (acc.push (.leaf (.call target)),
          { st with forwardedCount := st.forwardedCount + 1 })
      else
        match rawTypes[callee.typeIdx]? with
        | none => (acc.push (.leaf (.call calleeIdx)), st)
        | some calleeFt =>
          let cost := calleeFt.params.length + 2 * callee.locals.length +
            info.instrCount + (if info.needsWrap then 1 else 0)
          let withinCallerCap := st.curInstrs + cost ≤ cfg.inlineCallerMaxInstrs
          let withinAddedCap :=
            info.instrCount ≤ 4 || st.addedInstrs + cost ≤ cfg.inlineMaxAddedInstrs
          if !(withinCallerCap && withinAddedCap) then
            (acc.push (.leaf (.call calleeIdx)), st)
          else
            emitInlinedCallee baseNumLocals calleeFt callee info.needsWrap acc st cost
    | _, _ => (acc.push (.leaf (.call calleeIdx)), st)

mutual
/-- Rewrite one caller instruction sequence, expanding eligible tiny direct calls. -/
@[expose] public def inlineRawSeq (cfg : WNormConfig) (callerIdx baseNumLocals : Nat)
    (rawTypes : Array WFuncTy) (snap : Array RawWFunc) (infos : Array CalleeInlineInfo) :
    List RawWInstr → Array RawWInstr → InlineState → Array RawWInstr × InlineState
  | [], acc, st => (acc, st)
  | i :: rest, acc, st =>
    let (acc1, st1) :=
      inlineRawInstr cfg callerIdx baseNumLocals rawTypes snap infos i acc st
    inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos rest acc1 st1

/-- Rewrite one caller instruction, recursing into nested `block`/`loop`/`if_`. -/
@[expose] public def inlineRawInstr (cfg : WNormConfig) (callerIdx baseNumLocals : Nat)
    (rawTypes : Array WFuncTy) (snap : Array RawWFunc) (infos : Array CalleeInlineInfo)
    (instr : RawWInstr) (acc : Array RawWInstr) (st : InlineState) :
    Array RawWInstr × InlineState :=
  match instr with
  | .block bt body =>
    let (bodyArr, st1) :=
      inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos body #[] st
    (acc.push (.block bt bodyArr.toList), st1)
  | .loop bt body =>
    let (bodyArr, st1) :=
      inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos body #[] st
    (acc.push (.loop bt bodyArr.toList), st1)
  | .if_ bt tb eb =>
    let (tbArr, st1) :=
      inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos tb #[] st
    let (ebArr, st2) :=
      inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos eb #[] st1
    (acc.push (.if_ bt tbArr.toList ebArr.toList), st2)
  | .leaf (.call calleeIdx) =>
    inlineCallSite cfg callerIdx baseNumLocals rawTypes snap infos calleeIdx acc st
  | other => (acc.push other, st)
end

/-- Run up to `cfg.inlineRounds` bounded snapshot rounds of tiny-callee inlining on `raw`,
returning the transformed `RawWModule` and deterministic summary counters. -/
@[expose] public def inlineRawModuleWithStats (cfg : WNormConfig) (raw : RawWModule) :
    RawWModule × WInlineStats := Id.run do
  let beforeCalls := countModuleCalls raw.funcs
  if cfg.inlineRounds == 0 || cfg.inlineMaxInstrs == 0 then
    return (raw, { beforeCalls := beforeCalls, afterCalls := beforeCalls })
  let rawTypes := raw.types.toArray
  let mut curFuncs := raw.funcs.toArray
  let mut roundsRun : Nat := 0
  let mut forwardedSites : Nat := 0
  let mut expandedSites : Nat := 0
  for _ in List.range cfg.inlineRounds do
    let snap := curFuncs
    let infos := buildCalleeInfos cfg rawTypes snap
    let mut roundFwd : Nat := 0
    let mut roundExp : Nat := 0
    let mut nextFuncs : Array RawWFunc := Array.emptyWithCapacity snap.size
    for i in List.range snap.size do
      let f := snap[i]!
      match rawTypes[f.typeIdx]? with
      | none => nextFuncs := nextFuncs.push f
      | some ft =>
        let baseLocals := ft.params.length + f.locals.length
        let initSt : InlineState := { curInstrs := rawSeqCount f.body }
        let (bodyArr, stEnd) :=
          inlineRawSeq cfg i baseLocals rawTypes snap infos f.body #[] initSt
        roundFwd := roundFwd + stEnd.forwardedCount
        roundExp := roundExp + stEnd.expandedCount
        if stEnd.forwardedCount == 0 && stEnd.expandedCount == 0 then
          nextFuncs := nextFuncs.push f
        else
          nextFuncs := nextFuncs.push
            { f with locals := f.locals ++ stEnd.addedLocals.toList, body := bodyArr.toList }
    curFuncs := nextFuncs
    roundsRun := roundsRun + 1
    forwardedSites := forwardedSites + roundFwd
    expandedSites := expandedSites + roundExp
    if roundFwd == 0 && roundExp == 0 then
      break
  let outFuncs := curFuncs.toList
  let afterCalls := countModuleCalls outFuncs
  let stats : WInlineStats :=
    { roundsRun := roundsRun
      beforeCalls := beforeCalls
      afterCalls := afterCalls
      inlinedSites := forwardedSites + expandedSites
      forwardedSites := forwardedSites
      expandedSites := expandedSites }
  return ({ raw with funcs := outFuncs }, stats)

/-! ## Top-Level AST Normalizer & Verified Lowering Bridge -/

/-- Collect per-function parameter lists and detect whether any function exceeds `maxParams`. -/
@[expose] public def collectFnParamsLoop (rawTypes : Array WFuncTy) (maxParams : Nat) :
    List RawWFunc → Nat → Array (List WValTy) → Bool →
    Except String (Array (List WValTy) × Bool)
  | [], _, acc, hasSpilled => .ok (acc, hasSpilled)
  | f :: rest, i, acc, hasSpilled =>
    match rawTypes[f.typeIdx]? with
    | none => .error s!"normalizeRawModule: function {i} invalid typeIdx {f.typeIdx}"
    | some ft =>
      let hasSpilled' := hasSpilled || decide (ft.params.length > maxParams)
      collectFnParamsLoop rawTypes maxParams rest (i + 1) (acc.push ft.params) hasSpilled'

/-- Pre-scan all raw functions to compute per-function normalization stats and called-fn set. -/
@[expose] public def scanFuncsLoop (rawGlobals : Array WGlobalDecl)
    (fnParamsArr : Array (List WValTy)) (maxParams : Nat) :
    List RawWFunc → Array FnNormStats → NatSet → Nat →
    Except String (Array FnNormStats × NatSet × Nat)
  | [], statsAcc, calledFns, maxFrame => .ok (statsAcc, calledFns, maxFrame)
  | f :: rest, statsAcc, calledFns, maxFrame => do
    let (st, called') ← scanRawSeq rawGlobals fnParamsArr maxParams f.body {} calledFns
    scanFuncsLoop rawGlobals fnParamsArr maxParams rest (statsAcc.push st) called'
      (max maxFrame st.maxSpillFrameBytes)

/-- Intern truncated function signatures for all functions in `fs`. -/
@[expose] public def internFuncTypesLoop (rawTypes : Array WFuncTy) (maxParams : Nat) :
    List RawWFunc → Array WFuncTy → Array Nat → Array WFuncTy × Array Nat
  | [], typesArr, fnIdxs => (typesArr, fnIdxs)
  | f :: rest, typesArr, fnIdxs =>
    let origFt := rawTypes[f.typeIdx]!
    let truncFt : WFuncTy :=
      { params := origFt.params.take maxParams, results := origFt.results }
    let (ti, t') := internFuncTy typesArr truncFt
    internFuncTypesLoop rawTypes maxParams rest t' (fnIdxs.push ti)

/-- Normalize all raw functions in `fs`, threading interned `typesArr` and `outFuncs`. -/
@[expose] public def normFuncsLoop (cfg : WNormConfig) (rawTypes : Array WFuncTy)
    (fnParamsArr : Array (List WValTy)) (globalLocs : Array GlobalLoc) (calledFns : NatSet)
    (spResetVal? : Option (BitVec 32)) (needInit : Bool) (fnShift : Nat)
    (auxSpSlot? : Option UInt32) (auxStackBase auxStackTop : UInt32)
    (fnNewTypeIdxs : Array Nat) (statsArr : Array FnNormStats) :
    List RawWFunc → Nat → Array WFuncTy → Array WFunc →
    Except String (Array WFuncTy × Array WFunc)
  | [], _, typesArr, outFuncs => .ok (typesArr, outFuncs)
  | f :: rest, i, typesArr, outFuncs => do
    let (wf, t') ← normalizeOneFunc cfg rawTypes fnParamsArr globalLocs calledFns
      spResetVal? needInit fnShift auxSpSlot? auxStackBase auxStackTop
      i f fnNewTypeIdxs[i]! statsArr[i]! typesArr
    normFuncsLoop cfg rawTypes fnParamsArr globalLocs calledFns
      spResetVal? needInit fnShift auxSpSlot? auxStackBase auxStackTop
      fnNewTypeIdxs statsArr rest (i + 1) t' (outFuncs.push wf)

/-- Inner implementation of `normalizeRawModule`. -/
@[expose] public def normalizeRawModuleBody (cfg : WNormConfig) (raw : RawWModule) :
    Except String WModule := do
  if cfg.maxParams > maxWasmParams then
    throw s!"normalizeRawModule: maxParams {cfg.maxParams} exceeds maxWasmParams {maxWasmParams}"
  let rawTypes := raw.types.toArray
  let rawGlobals := raw.globals.toArray
  let (fnParamsArr, hasSpilledFn) ←
    collectFnParamsLoop rawTypes cfg.maxParams raw.funcs 0
      (Array.emptyWithCapacity raw.funcs.length) false
  let raw := (inlineRawModuleWithStats cfg raw).1
  let (statsArr, calledFns, maxSpillFrameBytes) ←
    scanFuncsLoop rawGlobals fnParamsArr cfg.maxParams raw.funcs
      (Array.emptyWithCapacity raw.funcs.length) .empty 0
  if cfg.isolatedState && hasSpilledFn && maxSpillFrameBytes > cfg.auxStackBytes then
    throw s!"normalizeRawModule: spill frame {maxSpillFrameBytes} > {cfg.auxStackBytes}"
  let plan ← planGlobalsAndSlots cfg raw hasSpilledFn
  let fnShift := if plan.needInit then 1 else 0
  let (initTypeIdx, typesArr0) :=
    if plan.needInit then internFuncTy #[] { params := [], results := [] }
    else (0, #[])
  let (typesArr1, fnNewTypeIdxs) :=
    internFuncTypesLoop rawTypes cfg.maxParams raw.funcs typesArr0
      (Array.emptyWithCapacity raw.funcs.length)
  let spResetVal? : Option (BitVec 32) :=
    if plan.spCanShareG0 then some (BitVec.ofNat 32 rawGlobals[0]!.init.toNat) else none
  let outFuncs0 :=
    if plan.needInit then
      let initName := pickFreshFnName (raw.funcs.map (·.name)) cfg.initFnName
      let initBody := buildInitDataBody raw.dataSegs plan.mutSlots plan.spInit? cfg.initFlagSlot
      (Array.emptyWithCapacity (raw.funcs.length + fnShift)).push
        { name := initName, typeIdx := initTypeIdx, locals := [], body := initBody }
    else
      Array.emptyWithCapacity (raw.funcs.length + fnShift)
  let (typesArr2, outFuncs) ←
    normFuncsLoop cfg rawTypes fnParamsArr plan.globalLocs calledFns
      spResetVal? plan.needInit fnShift plan.auxSpSlot? plan.auxStackBase plan.auxStackTop
      fnNewTypeIdxs statsArr raw.funcs 0 typesArr1 outFuncs0
  .ok { types := typesArr2.toList, funcs := outFuncs.toList, memory := raw.memory,
        globals := plan.immGlobals,
        dataSegs := if cfg.isolatedState then raw.dataSegs else [],
        auxBytes := plan.auxBytes, auxInits := plan.auxInits }

/-- Transform a decoded `RawWModule` into a core `WModule` with `0` mutable globals and all
functions having `≤ cfg.maxParams` parameters. -/
@[expose] public def normalizeRawModule (cfg : WNormConfig := {}) (raw : RawWModule) :
    Except String WModule :=
  (normalizeRawModuleBody cfg raw).map fun wm =>
    if cfg.isolatedState then wm else { wm with dataSegs := [], auxBytes := 0, auxInits := [] }

/-- Decode raw `.wasm` binary bytes and normalize into a core `WModule`. -/
@[expose] public def decodeNormalizeWasm (cfg : WNormConfig := {}) (bs : ByteArray) :
    Except String WModule := do
  let raw ← decodeRawWasmBytes bs
  normalizeRawModule cfg raw

private theorem normalizeRawModule_auxBytes_of_false {cfg : WNormConfig}
    (hiso : cfg.isolatedState = false) {raw : RawWModule} {wm : WModule}
    (h : normalizeRawModule cfg raw = .ok wm) : wm.auxBytes = 0 := by
  simp only [normalizeRawModule, Except.map] at h
  cases hb : normalizeRawModuleBody cfg raw <;> simp only [hb] at h
  · cases h
  · simp only [hiso, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst h; rfl

public theorem decodeNormalizeWasm_auxBytes_of_false {cfg : WNormConfig}
    (hiso : cfg.isolatedState = false) {bs : ByteArray} {wm : WModule}
    (h : decodeNormalizeWasm cfg bs = .ok wm) : wm.auxBytes = 0 := by
  simp only [decodeNormalizeWasm, Bind.bind, Except.bind] at h
  cases hraw : decodeRawWasmBytes bs <;> simp only [hraw] at h
  · cases h
  · exact normalizeRawModule_auxBytes_of_false hiso h

end LeanQbe.T.Wasm
