module

public import LeanQbe.T.Wasm.Ast
public import LeanQbe.T.Wasm.Validate
public import LeanQbe.T.Wasm.Decode

/-!
# Untrusted WebAssembly Normalizer (`LeanQbe.T.Wasm.Normalize`)

Decodes raw WebAssembly binaries (`RawWModule`) via `LeanQbe.T.Wasm.Decode`'s unified parameterized
`List UInt8` binary decoder (`WInstrOps`) and lowers Clang/LLVM/wasm-ld constructs purely at the
Lean AST level into core `WModule`s accepted by `LeanQbe.T.Wasm.validateModule`:
* Mutable `i32`/`i64` globals + `global.set` (`0x24`) -> isolated auxiliary slots or linear memory.
* Active `Sec 11 (Data)` segments (memory 0, `i32.const` offset) + optional `Sec 12 (DataCount)`.
* Functions with `> maxParams` (`≤ maxWasmParams`) parameters -> shadow-stack spill/reload.
* Optional unused empty `Sec 4 (Table)` / empty `Sec 9 (Elem)` / empty `Sec 2 (Import)` stripped.

Exports `decodeNormalizeWasm` (see `LeanQbe.T.Wasm.Pipeline` for `decodeNormalizeAndLowerWasm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm

open LeanQbe.T

/-! ## Configuration, Raw Extended AST & Unified Raw Binary Decoder -/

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

/-- Extended `RawWInstr` constructor algebra (`0x24 global.set` enabled) for `Decode.lean`. -/
@[expose] public def rawInstrOps : WInstrOps RawWInstr where
  ofLeaf := .leaf
  mkBlock := .block
  mkLoop := .loop
  mkIf := .if_
  onGlobalSet? := some .global_set

/-- Decode raw `.wasm` binary bytes into a `RawWModule` via the unified `Decode.lean` parser. -/
@[expose] public def decodeRawWasmBytes (bs : ByteArray) : Except String RawWModule := do
  let body ← peelWasmHeaderL bs.data.toList
  let st ← decodeSectionsLoopLG true rawInstrOps RawWFunc.mk bs.size body {}
  .ok { types := st.types, funcs := st.funcs, memory := st.memory,
        globals := st.globals, dataSegs := st.dataSegs }

/-! ## Shared `WInstr` Classifier & AST Normalization Analysis -/

/-- Single 25-arm classifier over `WInstr` shared across all `Normalize` passes (avoids
synthesizing multiple `_sparseCasesOn` matcher tables in `Normalize.olean`). -/
@[expose] public def WInstr.casesNorm {α : Type}
    (onCall : Nat → α)
    (onGlobGet : Nat → α)
    (onLoc : UInt8 → Nat → α)
    (onBr : UInt8 → Nat → List Nat → α)
    (onOther : WInstr → α) : WInstr → α
  | .call idx => onCall idx
  | .global_get idx => onGlobGet idx
  | .local_get idx => onLoc 0 idx
  | .local_set idx => onLoc 1 idx
  | .local_tee idx => onLoc 2 idx
  | .return_ => onBr 0 0 []
  | .unreachable => onBr 1 0 []
  | .br t => onBr 2 t []
  | .br_if t => onBr 3 t []
  | .br_table ts defT => onBr 4 defT ts
  | other => onOther other

/-- Kernel-reducible `Nat` set alias reusing `Decode.lean`'s polymorphic AVL `OrdSet`. -/
public abbrev NatSet := OrdSet Nat

/-- Global lowering target: `.inl newIdx` (immutable), `.inr (false, addr, ty)` (linear memory),
or `.inr (true, addr, ty)` (isolated auxiliary buffer). -/
public abbrev GlobalLoc := Nat ⊕ (Bool × UInt32 × WValTy)

/-- Per-function pre-scan stats:
`(usesMutI32, usesMutI64, callsSpilled, maxExtraI32, maxExtraI64, maxSpillFrameBytes)`. -/
public abbrev FnNormStats := Bool × Bool × Bool × Nat × Nat × Nat

/-- Default empty `FnNormStats`. -/
@[expose] public def emptyFnNormStats : FnNormStats :=
  (false, false, false, 0, 0, 0)

/-- Count `(i32, i64)` items in a `WValTy` list. -/
@[expose] public def countValTys : List WValTy → Nat × Nat
  | [] => (0, 0)
  | .i32 :: ts => let (n32, n64) := countValTys ts; (n32 + 1, n64)
  | .i64 :: ts => let (n32, n64) := countValTys ts; (n32, n64 + 1)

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
    | none => .error "global.set index out of bounds"
    | some g =>
      if !g.mut_ then .error "global.set on immutable global"
      else
        let (u32, u64, cs, m32, m64, mf) := st
        let st' : FnNormStats := match g.ty with
          | .i32 => (true, u64, cs, m32, m64, mf)
          | .i64 => (u32, true, cs, m32, m64, mf)
        .ok (st', called)
  | .leaf ins =>
    ins.casesNorm
      (fun fnIdx =>
        match fnParams[fnIdx]? with
        | none => .error "call target index out of bounds"
        | some ps =>
          let called' := called.insert fnIdx
          if ps.length ≤ maxParams then .ok (st, called')
          else
            let extra := ps.drop maxParams
            if extra.length > 65536 then .error "callee exceeds extra spilled param cap"
            else
              let (n32, n64) := countValTys extra
              let frameBytes := ((8 * extra.length + 15) / 16) * 16
              let (u32, u64, _, m32, m64, mf) := st
              .ok ((u32, u64, true, max m32 n32, max m64 n64, max mf frameBytes), called'))
      (fun idx =>
        if idx < globals.size then .ok (st, called)
        else .error "global.get index out of bounds")
      (fun _ _ => .ok (st, called))
      (fun _ _ _ => .ok (st, called))
      (fun _ => .ok (st, called))
end

/-- Structurally recursive little-endian `k`-byte unsigned integer reader from `bs` at `i`. -/
@[expose] public def readLEAux (bs : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let b := if i + k < bs.size then bs[i + k]!.toNat else 0
    readLEAux bs i k ||| (b <<< (8 * k))

/-- Emit packed little-endian stores (`i64.store`, tail `i32.store`, tail `i32.store8`) for one
data segment into reversed instruction accumulator `acc`. -/
@[expose] public def emitDataSegRev (base : Nat) (bs : ByteArray) :
    Nat → Nat → List WInstr → List WInstr
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if i + 8 ≤ bs.size then
      let addr := BitVec.ofNat 32 (base + i)
      let val := BitVec.ofNat 64 (readLEAux bs i 8)
      let align := if (base + i) % 8 == 0 then 3 else 0
      let acc1 :=
        .store .i64 .w64 { offset := 0, align := align } :: .i64_const val :: .i32_const addr :: acc
      emitDataSegRev base bs fuel (i + 8) acc1
    else if i + 4 ≤ bs.size then
      let addr := BitVec.ofNat 32 (base + i)
      let val := BitVec.ofNat 32 (readLEAux bs i 4)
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
    else acc

/-- Build `__init_data` body: initialize active `Sec 11` data segments, mutable global memory
slots, optional shadow-stack pointer, and `initFlagSlot := 1`. -/
@[expose] public def buildInitDataBody (dataSegs : List RawWDataSeg)
    (mutSlots : List (UInt32 × WValTy × BitVec 64)) (spInit? : Option (UInt32 × BitVec 32))
    (initFlagSlot : UInt32) : List WInstr :=
  let acc := dataSegs.foldl
    (fun a seg => emitDataSegRev seg.offset.toNat seg.data seg.data.size 0 a) []
  let acc := mutSlots.foldl (fun a (addr, ty, initVal) =>
    let addr32 := BitVec.ofNat 32 addr.toNat
    match ty with
    | .i32 => .store .i32 .w32 { offset := 0, align := 2 } ::
        .i32_const (BitVec.ofNat 32 initVal.toNat) :: .i32_const addr32 :: a
    | .i64 => .store .i64 .w64 { offset := 0, align := 3 } ::
        .i64_const initVal :: .i32_const addr32 :: a) acc
  let acc := match spInit? with
    | some (spAddr, spVal) => .store .i32 .w32 { offset := 0, align := 2 } ::
        .i32_const spVal :: .i32_const (BitVec.ofNat 32 spAddr.toNat) :: acc
    | none => acc
  let acc := .store .i32 .w32 { offset := 0, align := 2 } ::
    .i32_const 1#32 :: .i32_const (BitVec.ofNat 32 initFlagSlot.toNat) :: acc
  acc.reverse

/-- Intern a `WFuncTy` in `typesArr`, returning `(idx, typesArr')`. -/
@[expose] public def internFuncTy (typesArr : Array WFuncTy) (ft : WFuncTy) :
    Nat × Array WFuncTy :=
  match typesArr.findIdx? (· == ft) with
  | some idx => (idx, typesArr)
  | none => (typesArr.size, typesArr.push ft)

/-- Check half-open interval overlap `[a, a+aw)` vs `[b, b+bw)`. -/
@[expose] public def intervalsOverlap (a aw b bw : Nat) : Bool :=
  a < b + bw && b < a + aw

/-- Allocate isolated auxiliary-buffer slots for mutable globals. -/
@[expose] public def allocIsoGlobals :
    List WGlobalDecl → Nat → Array WGlobalDecl → Array GlobalLoc →
    Array (UInt32 × WValTy × BitVec 64) →
    Except String (Array WGlobalDecl × Array GlobalLoc × Array (UInt32 × WValTy × BitVec 64) × Nat)
  | [], cursor, imm, locs, inits => .ok (imm, locs, inits, cursor)
  | g :: rest, cursor, imm, locs, inits =>
    if !g.mut_ then
      allocIsoGlobals rest cursor (imm.push g) (locs.push (.inl imm.size)) inits
    else if cursor + 8 > 2 ^ 32 then
      .error "normalizeRawModule: auxiliary mutable global buffer overflow"
    else
      let addr := UInt32.ofNat cursor
      allocIsoGlobals rest (cursor + 8) imm (locs.push (.inr (true, addr, g.ty)))
        (inits.push (addr, g.ty, g.init))

/-- Allocate legacy linear-memory null-guard slots for mutable globals. -/
@[expose] public def allocLegacyGlobals (spCanShareG0 : Bool) (spSlot : UInt32) :
    List WGlobalDecl → Nat → Nat → Array WGlobalDecl → Array GlobalLoc →
    Array (UInt32 × WValTy × BitVec 64) →
    Except String (Array WGlobalDecl × Array GlobalLoc × Array (UInt32 × WValTy × BitVec 64))
  | [], _, _, imm, locs, slots => .ok (imm, locs, slots)
  | g :: rest, gIdx, cur, imm, locs, slots =>
    if !g.mut_ then
      allocLegacyGlobals spCanShareG0 spSlot rest (gIdx + 1) cur (imm.push g)
        (locs.push (.inl imm.size)) slots
    else if gIdx == 0 && spCanShareG0 then
      allocLegacyGlobals spCanShareG0 spSlot rest (gIdx + 1) cur imm
        (locs.push (.inr (false, spSlot, .i32))) (slots.push (spSlot, .i32, g.init))
    else if cur < 8 then
      .error "normalizeRawModule: exhausted null-guard slot space for mutable globals"
    else
      let cur' := cur - 8
      let addr := UInt32.ofNat cur'
      allocLegacyGlobals spCanShareG0 spSlot rest (gIdx + 1) cur' imm
        (locs.push (.inr (false, addr, g.ty))) (slots.push (addr, g.ty, g.init))

/-- Verify all reserved `(addr, width)` slots fit within `cap` and are pairwise disjoint. -/
@[expose] public def checkIntervalsDisjoint (cap : Nat) :
    List (Nat × Nat) → Except String Unit
  | [] => .ok ()
  | (s, w) :: rest =>
    if s + w > cap then .error "normalizeRawModule: slot overflows initial memory"
    else if rest.any (fun (s2, w2) => intervalsOverlap s w s2 w2) then
      .error "normalizeRawModule: overlapping slot addresses"
    else checkIntervalsDisjoint cap rest

/-- Verify all active data segments fit within `cap` and are disjoint from `intervals`. -/
@[expose] public def checkDataSegsDisjoint (cap : Nat) (intervals : List (Nat × Nat)) :
    List RawWDataSeg → Except String Unit
  | [] => .ok ()
  | seg :: rest =>
    let base := seg.offset.toNat
    let len := seg.data.size
    if base + len > cap then .error "normalizeRawModule: data segment OOB"
    else if intervals.any (fun (s, w) => intervalsOverlap base len s w) then
      .error "normalizeRawModule: data segment overlaps reserved slot"
    else checkDataSegsDisjoint cap intervals rest

/-- Slot, global, data-segment, and auxiliary-region allocation plan tuple:
`(immGlobals, globalLocs, mutSlots, spInit?, spCanShareG0, needInit, auxBytes, auxInits,
  auxSpSlot?, auxStackBase, auxStackTop)`. -/
public abbrev WNormPlan :=
  List WGlobalDecl × Array GlobalLoc × List (UInt32 × WValTy × BitVec 64) ×
    Option (UInt32 × BitVec 32) × Bool × Bool × Nat × List (UInt32 × WValTy × BitVec 64) ×
    Option UInt32 × UInt32 × UInt32

/-- Validate and allocate global slots and shadow-stack configuration (supporting both
isolated auxiliary state and legacy linear-memory mode). -/
@[expose] public def planGlobalsAndSlots (cfg : WNormConfig) (raw : RawWModule)
    (hasSpilledFn : Bool) : Except String WNormPlan := do
  let hasMutGlobals := raw.globals.any (·.mut_)
  if cfg.isolatedState then
    if !raw.dataSegs.isEmpty && raw.memory.isNone then
      .error "normalizeRawModule: linear memory section required for active data segments"
    else if !validateDataSegs raw.memory raw.dataSegs then
      .error "normalizeRawModule: active data segment exceeds initial linear memory bounds"
    else do
      let (immGlobals, locs, auxInits, cursor) ← allocIsoGlobals raw.globals 0 #[] #[] #[]
      let (auxInits', auxSpSlot?, auxStackBase, auxStackTop, auxBytes) ←
        if hasSpilledFn then
          if cfg.auxStackBytes < 16 || cfg.auxStackBytes % 16 != 0 then
            .error "normalizeRawModule: invalid auxStackBytes"
          else if cursor + 8 > 2 ^ 32 then
            .error "normalizeRawModule: auxiliary buffer overflow allocating shadow stack slot"
          else
            let spSlot := UInt32.ofNat cursor
            let stackBase := ((cursor + 8 + 15) / 16) * 16
            let stackTop := stackBase + cfg.auxStackBytes
            if stackTop + 16 > 2 ^ 32 then
              .error "normalizeRawModule: auxiliary shadow stack exceeds 32-bit address space"
            else
              .ok (auxInits.push (spSlot, .i32, BitVec.ofNat 64 stackTop),
                   some spSlot, UInt32.ofNat stackBase, UInt32.ofNat stackTop, stackTop)
        else if cursor > 2 ^ 32 then
          .error "normalizeRawModule: auxiliary buffer size exceeds 32-bit range"
        else .ok (auxInits, none, (0 : UInt32), (0 : UInt32), cursor)
      .ok (immGlobals.toList, locs, [], none, false, false, auxBytes, auxInits'.toList,
           auxSpSlot?, auxStackBase, auxStackTop)
  else
    let spCanShareG0 := match raw.globals[0]? with
      | some g0 => g0.mut_ && g0.ty == .i32 && (!hasSpilledFn || g0.init.toNat ≥ 1024)
      | none => false
    let needSpSlot := hasSpilledFn || spCanShareG0
    let needInit := !raw.dataSegs.isEmpty || hasMutGlobals || hasSpilledFn
    if needInit && raw.memory.isNone then
      .error "normalizeRawModule: linear memory section required for normalization"
    else do
      let cur0 := ((min cfg.spSlot.toNat cfg.initFlagSlot.toNat) / 8) * 8
      let (immGlobals, locs, mutSlotsArr) ←
        allocLegacyGlobals spCanShareG0 cfg.spSlot raw.globals 0 cur0 #[] #[] #[]
      let mutSlots := mutSlotsArr.toList
      let initPages := (raw.memory.map (·.initPages)).getD 0
      let initBytes := initPages * 65536
      let spInit? ←
        if hasSpilledFn && !spCanShareG0 then
          if initPages == 0 then
            .error "normalizeRawModule: memory initPages >= 1 required for shadow stack"
          else .ok (some (cfg.spSlot, BitVec.ofNat 32 (min initBytes 0xFFFFFFF0)))
        else .ok none
      let intervals0 := if needInit then [(cfg.initFlagSlot.toNat, 4)] else []
      let intervals1 := if needSpSlot then (cfg.spSlot.toNat, 4) :: intervals0 else intervals0
      let intervals := mutSlots.foldl (fun acc (addr, ty, _) =>
        if addr == cfg.spSlot && needSpSlot then acc
        else (addr.toNat, ty.bitWidth / 8) :: acc) intervals1
      let memCap := min (2 ^ 32) initBytes
      checkIntervalsDisjoint (if needInit then memCap else 2 ^ 32) intervals
      checkDataSegsDisjoint memCap intervals raw.dataSegs
      .ok (immGlobals.toList, locs, mutSlots, spInit?, spCanShareG0, needInit,
           0, [], none, 0, 0)

/-! ## AST Rewriting (Mutable Globals & Call/Callee Spill) -/

/-- Emit spilled caller sequence for `.call callee` when `calleeParams.length > maxParams`. -/
@[expose] public def emitSpilledCall (spSlotCfg : UInt32)
    (fnShift spTmpIdx i32ArgBase i64ArgBase : Nat) (auxSpSlot? : Option UInt32)
    (auxStackBase : UInt32) (callee : Nat) (extra : List WValTy)
    (acc : Array WInstr) : Array WInstr :=
  let frameBytes := ((8 * extra.length + 15) / 16) * 16
  let (slots, _, _) := extra.foldl
    (fun ((accS : Array (WValTy × Nat)), c32, c64) vt =>
      match vt with
      | .i32 => (accS.push (.i32, i32ArgBase + c32), c32 + 1, c64)
      | .i64 => (accS.push (.i64, i64ArgBase + c64), c32, c64 + 1)) (#[], 0, 0)
  let out0 := slots.reverse.foldl
    (fun (o : Array WInstr) (_, lidx) => o.push (.local_set lidx)) acc
  match auxSpSlot? with
  | some auxSpSlot =>
    let spSlot32 := BitVec.ofNat 32 auxSpSlot.toNat
    let minSp32 := BitVec.ofNat 32 (auxStackBase.toNat + frameBytes)
    let out1 := out0
      |>.push (.i32_const spSlot32) |>.push (.aux_load .i32 {})
      |>.push (.local_tee spTmpIdx) |>.push (.i32_const minSp32)
      |>.push (.relop .i32 .lt_u) |>.push (.if_ .empty [.unreachable] [])
      |>.push (.i32_const spSlot32) |>.push (.local_get spTmpIdx)
      |>.push (.i32_const (BitVec.ofNat 32 frameBytes)) |>.push (.binop .i32 .sub)
      |>.push (.local_tee spTmpIdx) |>.push (.aux_store .i32 {})
    let out2 := (List.range slots.size).foldl (fun (o : Array WInstr) j =>
      let (vt, lidx) := slots[j]!
      o.push (.local_get spTmpIdx) |>.push (.local_get lidx)
       |>.push (.aux_store vt { offset := UInt32.ofNat (8 * j), align := 0 })) out1
    out2.push (.call (callee + fnShift))
      |>.push (.i32_const spSlot32) |>.push (.local_get spTmpIdx)
      |>.push (.i32_const (BitVec.ofNat 32 frameBytes)) |>.push (.binop .i32 .add)
      |>.push (.aux_store .i32 {})
  | none =>
    let spAddr32 := BitVec.ofNat 32 spSlotCfg.toNat
    let out1 := out0
      |>.push (.i32_const spAddr32) |>.push (.i32_const spAddr32)
      |>.push (.load .i32 .w32 false { offset := 0, align := 2 })
      |>.push (.i32_const (BitVec.ofNat 32 frameBytes)) |>.push (.binop .i32 .sub)
      |>.push (.local_tee spTmpIdx) |>.push (.store .i32 .w32 { offset := 0, align := 2 })
    let out2 := (List.range slots.size).foldl (fun (o : Array WInstr) j =>
      let (vt, lidx) := slots[j]!
      let off := UInt32.ofNat (8 * j)
      let stIns := match vt with
        | .i32 => WInstr.store .i32 .w32 { offset := off, align := 2 }
        | .i64 => WInstr.store .i64 .w64 { offset := off, align := 3 }
      o.push (.local_get spTmpIdx) |>.push (.local_get lidx) |>.push stIns) out1
    out2.push (.call (callee + fnShift))
      |>.push (.i32_const spAddr32) |>.push (.local_get spTmpIdx)
      |>.push (.i32_const (BitVec.ofNat 32 frameBytes)) |>.push (.binop .i32 .add)
      |>.push (.store .i32 .w32 { offset := 0, align := 2 })

/-- Remap a `WBlockTy` against `rawTypes` and intern into `typesArr`. -/
@[expose] public def remapBlockTy (rawTypes : Array WFuncTy) (typesArr : Array WFuncTy) :
    WBlockTy → Except String (WBlockTy × Array WFuncTy)
  | .empty => .ok (.empty, typesArr)
  | .val t => .ok (.val t, typesArr)
  | .inline ft => .ok (.inline ft, typesArr)
  | .func idx =>
    match rawTypes[idx]? with
    | none => .error "invalid block type index"
    | some ft =>
      let (newIdx, typesArr') := internFuncTy typesArr ft
      .ok (.func newIdx, typesArr')

mutual
/-- Rewrite a sequence of raw instructions into `acc`, threading `typesArr`. -/
@[expose] public def rewriteRawSeq (maxParams : Nat) (spSlotCfg : UInt32)
    (rawTypes : Array WFuncTy) (fnParams : Array (List WValTy)) (globalLocs : Array GlobalLoc)
    (fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase : Nat)
    (auxSpSlot? : Option UInt32) (auxStackBase : UInt32) :
    List RawWInstr → Array WInstr → Array WFuncTy →
    Except String (Array WInstr × Array WFuncTy)
  | [], acc, typesArr => .ok (acc, typesArr)
  | i :: rest, acc, typesArr => do
    let (acc1, types1) ← rewriteRawInstr maxParams spSlotCfg rawTypes fnParams globalLocs
      fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase auxSpSlot? auxStackBase i acc typesArr
    rewriteRawSeq maxParams spSlotCfg rawTypes fnParams globalLocs
      fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase auxSpSlot? auxStackBase rest acc1 types1

/-- Rewrite one raw instruction into `acc`, threading `typesArr`. -/
@[expose] public def rewriteRawInstr (maxParams : Nat) (spSlotCfg : UInt32)
    (rawTypes : Array WFuncTy) (fnParams : Array (List WValTy)) (globalLocs : Array GlobalLoc)
    (fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase : Nat)
    (auxSpSlot? : Option UInt32) (auxStackBase : UInt32)
    (instr : RawWInstr) (acc : Array WInstr) (typesArr : Array WFuncTy) :
    Except String (Array WInstr × Array WFuncTy) :=
  match instr with
  | .block bt body => do
    let (bt', types1) ← remapBlockTy rawTypes typesArr bt
    let (bodyArr, types2) ← rewriteRawSeq maxParams spSlotCfg rawTypes fnParams globalLocs
      fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase auxSpSlot? auxStackBase body #[] types1
    .ok (acc.push (.block bt' bodyArr.toList), types2)
  | .loop bt body => do
    let (bt', types1) ← remapBlockTy rawTypes typesArr bt
    let (bodyArr, types2) ← rewriteRawSeq maxParams spSlotCfg rawTypes fnParams globalLocs
      fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase auxSpSlot? auxStackBase body #[] types1
    .ok (acc.push (.loop bt' bodyArr.toList), types2)
  | .if_ bt tb eb => do
    let (bt', types1) ← remapBlockTy rawTypes typesArr bt
    let (tbArr, types2) ← rewriteRawSeq maxParams spSlotCfg rawTypes fnParams globalLocs
      fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase auxSpSlot? auxStackBase tb #[] types1
    let (ebArr, types3) ← rewriteRawSeq maxParams spSlotCfg rawTypes fnParams globalLocs
      fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase auxSpSlot? auxStackBase eb #[] types2
    .ok (acc.push (.if_ bt' tbArr.toList ebArr.toList), types3)
  | .global_set idx =>
    match globalLocs[idx]? with
    | some (.inr (isAux, addr, ty)) =>
      let addr32 := BitVec.ofNat 32 addr.toNat
      let tmpIdx := match ty with | .i32 => spTmpIdx | .i64 => i64GlobTmpIdx
      let stIns := if isAux then WInstr.aux_store ty {}
        else match ty with
          | .i32 => .store .i32 .w32 { offset := 0, align := 2 }
          | .i64 => .store .i64 .w64 { offset := 0, align := 3 }
      let out := acc.push (.local_set tmpIdx) |>.push (.i32_const addr32)
        |>.push (.local_get tmpIdx) |>.push stIns
      .ok (out, typesArr)
    | _ => .error "global.set on non-mutable global"
  | .leaf ins =>
    ins.casesNorm
      (fun callee =>
        match fnParams[callee]? with
        | none => .error "call target index out of bounds"
        | some cParams =>
          if cParams.length ≤ maxParams then
            .ok (acc.push (.call (callee + fnShift)), typesArr)
          else
            .ok (emitSpilledCall spSlotCfg fnShift spTmpIdx i32ArgBase i64ArgBase
                  auxSpSlot? auxStackBase callee (cParams.drop maxParams) acc, typesArr))
      (fun idx =>
        match globalLocs[idx]? with
        | some (.inl newIdx) => .ok (acc.push (.global_get newIdx), typesArr)
        | some (.inr (isAux, addr, ty)) =>
          let addr32 := BitVec.ofNat 32 addr.toNat
          let ld := if isAux then WInstr.aux_load ty {}
            else match ty with
              | .i32 => .load .i32 .w32 false { offset := 0, align := 2 }
              | .i64 => .load .i64 .w64 false { offset := 0, align := 3 }
          .ok (acc.push (.i32_const addr32) |>.push ld, typesArr)
        | none => .error "global.get index out of bounds")
      (fun _ _ => .ok (acc.push ins, typesArr))
      (fun _ _ _ => .ok (acc.push ins, typesArr))
      (fun _ => .ok (acc.push ins, typesArr))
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
  let (usesMutI32, usesMutI64, callsSpilled, maxExtraI32, maxExtraI64, _) := stats
  let needSpTmp := !spilledParams.isEmpty || callsSpilled || usesMutI32
  let spTmpIdx := tempBase
  let i64GlobTmpIdx := tempBase + (if needSpTmp then 1 else 0)
  let i32ArgBase := i64GlobTmpIdx + (if usesMutI64 then 1 else 0)
  let i64ArgBase := i32ArgBase + maxExtraI32
  let extraTempLocals : List WValTy :=
    (if needSpTmp then [.i32] else []) ++
    (if usesMutI64 then [.i64] else []) ++
    List.replicate maxExtraI32 .i32 ++
    List.replicate maxExtraI64 .i64
  let newLocals := spilledParams ++ f.locals ++ extraTempLocals
  let p0 : Array WInstr :=
    if needInit && f.isExported then
      #[.block .empty
        [ .i32_const (BitVec.ofNat 32 cfg.initFlagSlot.toNat)
        , .load .i32 .w32 false { offset := 0, align := 2 }
        , .br_if 0, .call 0 ]]
    else #[]
  let p1 : Array WInstr :=
    if cfg.resetSpOnExportedEntry && f.isExported && !calledFns.contains fnIdx &&
        spilledParams.isEmpty then
      match auxSpSlot? with
      | some spSlot =>
        p0.push (.i32_const (BitVec.ofNat 32 spSlot.toNat))
          |>.push (.i32_const (BitVec.ofNat 32 auxStackTop.toNat))
          |>.push (.aux_store .i32 {})
      | none =>
        match spResetVal? with
        | some spVal =>
          p0.push (.i32_const (BitVec.ofNat 32 cfg.spSlot.toNat))
            |>.push (.i32_const spVal)
            |>.push (.store .i32 .w32 { offset := 0, align := 2 })
        | none => p0
    else p0
  let entryPrefix : Array WInstr :=
    if spilledParams.isEmpty then p1
    else match auxSpSlot? with
      | some spSlot =>
        let p2 := p1.push (.i32_const (BitVec.ofNat 32 spSlot.toNat))
          |>.push (.aux_load .i32 {}) |>.push (.local_set spTmpIdx)
        (List.range spilledParams.length).foldl (fun (o : Array WInstr) j =>
          o.push (.local_get spTmpIdx)
           |>.push (.aux_load spilledParams[j]! { offset := UInt32.ofNat (8 * j), align := 0 })
           |>.push (.local_set (extraBase + j))) p2
      | none =>
        let p2 := p1.push (.i32_const (BitVec.ofNat 32 cfg.spSlot.toNat))
          |>.push (.load .i32 .w32 false { offset := 0, align := 2 })
          |>.push (.local_set spTmpIdx)
        (List.range spilledParams.length).foldl (fun (o : Array WInstr) j =>
          let off := UInt32.ofNat (8 * j)
          let ld := match spilledParams[j]! with
            | .i32 => WInstr.load .i32 .w32 false { offset := off, align := 2 }
            | .i64 => WInstr.load .i64 .w64 false { offset := off, align := 3 }
          o.push (.local_get spTmpIdx) |>.push ld |>.push (.local_set (extraBase + j))) p2
  let (bodyArr, typesArr') ← rewriteRawSeq cfg.maxParams cfg.spSlot rawTypes fnParams globalLocs
    fnShift spTmpIdx i64GlobTmpIdx i32ArgBase i64ArgBase auxSpSlot? auxStackBase
    f.body entryPrefix typesArr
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

/-- Per-callee metadata: `none` if ineligible, else
`some (instrCount, needsWrap, forwardTarget?)`. -/
public abbrev CalleeInlineInfo := Option (Nat × Bool × Option Nat)

/-- Per-caller state during one inlining pass:
`(poolI32, poolI64, addedLocals, curInstrs, addedInstrs, forwardedCount, expandedCount)`. -/
public abbrev InlineState :=
  Array Nat × Array Nat × Array WValTy × Nat × Nat × Nat × Nat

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
  | .global_set _ => acc
  | .leaf ins =>
    ins.casesNorm (fun idx => acc.push idx) (fun _ => acc) (fun _ _ => acc)
      (fun _ _ _ => acc) (fun _ => acc)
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
whether an outer wrapper `block` is needed. -/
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
  | .if_ bt tb eb =>
    if !checkRawBlockTy numTypes bt then none
    else do
      let w1 ← checkCalleeSeq numTypes numFuncs numLocals (depth + 1) needWrap tb
      checkCalleeSeq numTypes numFuncs numLocals (depth + 1) w1 eb
  | .global_set _ => some needWrap
  | .leaf ins =>
    ins.casesNorm
      (fun fnIdx => if fnIdx < numFuncs then some needWrap else none)
      (fun _ => some needWrap)
      (fun _ idx => if idx < numLocals then some needWrap else none)
      (fun kind d ts =>
        if kind == 0 then some true
        else if kind == 1 then some (needWrap || depth == 0)
        else if kind == 4 then
          if d > depth || ts.any (· > depth) then none
          else some (needWrap || d == depth || ts.any (· == depth))
        else
          if d > depth then none else some (needWrap || d == depth))
      (fun _ => some needWrap)
end

/-- Match a prefix `[local.get 0, ..., local.get (n - 1)]`, returning the remaining tail. -/
@[expose] public def matchParamPrefix (n : Nat) : Nat → List RawWInstr → Option (List RawWInstr)
  | k, xs =>
    if k ≥ n then some xs
    else match xs with
      | .leaf ins :: rest =>
        ins.casesNorm (fun _ => none) (fun _ => none)
          (fun kind idx => if kind == 0 && idx == k then matchParamPrefix n (k + 1) rest else none)
          (fun _ _ _ => none) (fun _ => none)
      | _ => none

/-- Detect pure identity-forwarding thunks (`[local.get 0 .. local.get (n-1), call target]`). -/
@[expose] public def matchIdentityForward? (rawTypes : Array WFuncTy) (funcs : Array RawWFunc)
    (calleeIdx : Nat) (callee : RawWFunc) (calleeFt : WFuncTy) : Option Nat :=
  if !callee.locals.isEmpty then none
  else match matchParamPrefix calleeFt.params.length 0 callee.body with
    | some [.leaf ins] =>
      ins.casesNorm
        (fun target =>
          if target != calleeIdx then
            match funcs[target]? with
            | some tf =>
              match rawTypes[tf.typeIdx]? with
              | some tft => if tft == calleeFt then some target else none
              | none => none
            | none => none
          else none)
        (fun _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ => none)
    | _ => none

/-- Push unvisited neighbors of a vertex onto the DFS stack, short-circuiting on `start`. -/
@[expose] public def pushUnvisited (adjSize start : Nat) :
    List Nat → Array Bool → List Nat → Bool × Array Bool × List Nat
  | [], vis, stk => (false, vis, stk)
  | v :: vs, vis, stk =>
    if v == start then (true, vis, stk)
    else if v < adjSize && !vis[v]! then
      pushUnvisited adjSize start vs (vis.set! v true) (v :: stk)
    else pushUnvisited adjSize start vs vis stk

/-- Structurally recursive DFS loop for `canReachSelf` (bounded by `adj.size`). -/
@[expose] public def canReachSelfLoop (adj : Array (Array Nat)) (start : Nat) :
    Nat → Array Bool → List Nat → Bool
  | 0, _, _ | _ + 1, _, [] => false
  | fuel + 1, vis, u :: stk0 =>
    let (found, vis', stk') := pushUnvisited adj.size start adj[u]!.toList vis stk0
    if found then true else canReachSelfLoop adj start fuel vis' stk'

/-- Check whether `start` can reach itself via ≥ 1 direct `call` edges. -/
@[expose] public def canReachSelf (adj : Array (Array Nat)) (start : Nat) : Bool :=
  let n := adj.size
  let (found, vis, stk) :=
    pushUnvisited n start adj[start]!.toList (Array.replicate n false) []
  if found then true else canReachSelfLoop adj start n vis stk

/-- Build deduplicated adjacency list and per-function inlinability metadata. -/
@[expose] public def buildCalleeInfos (cfg : WNormConfig) (rawTypes : Array WFuncTy)
    (funcs : Array RawWFunc) : Array CalleeInlineInfo :=
  let n := funcs.size
  let adj := funcs.map fun f =>
    ((rawSeqCalls #[] f.body).foldl (fun ((seen : NatSet), (uniq : Array Nat)) c =>
      if c < n && !seen.contains c then (seen.insert c, uniq.push c)
      else (seen, uniq)) (.empty, #[])).2
  (List.range n).foldl (fun (infos : Array CalleeInlineInfo) i =>
    let f := funcs[i]!
    let info : CalleeInlineInfo := match rawTypes[f.typeIdx]? with
      | none => none
      | some ft =>
        let cnt := rawSeqCount f.body
        if ft.params.length > cfg.maxParams || cnt > cfg.inlineMaxInstrs ||
            canReachSelf adj i then none
        else
          let numLocals := ft.params.length + f.locals.length
          match checkCalleeSeq rawTypes.size n numLocals 0 false f.body with
          | none => none
          | some needsWrap => some (cnt, needsWrap, matchIdentityForward? rawTypes funcs i f ft)
    infos.push info) #[]

mutual
/-- Rewrite callee instructions for inlining: remap local indices and rewrite `return_` to
`br depth` targeting the outer wrapper `block`. -/
private def rewriteInlinedSeq (localMap : Array Nat) (depth : Nat)
    (acc : Array RawWInstr) : List RawWInstr → Array RawWInstr
  | [] => acc
  | i :: rest =>
    rewriteInlinedSeq localMap depth (rewriteInlinedInstr localMap depth acc i) rest

/-- Rewrite one callee instruction during inlining. -/
private def rewriteInlinedInstr (localMap : Array Nat) (depth : Nat)
    (acc : Array RawWInstr) : RawWInstr → Array RawWInstr
  | .block bt body => acc.push (.block bt (rewriteInlinedSeq localMap (depth + 1) #[] body).toList)
  | .loop bt body => acc.push (.loop bt (rewriteInlinedSeq localMap (depth + 1) #[] body).toList)
  | .if_ bt tb eb =>
    let tb' := rewriteInlinedSeq localMap (depth + 1) #[] tb
    let eb' := rewriteInlinedSeq localMap (depth + 1) #[] eb
    acc.push (.if_ bt tb'.toList eb'.toList)
  | .global_set idx => acc.push (.global_set idx)
  | .leaf ins =>
    ins.casesNorm
      (fun _ => acc.push (.leaf ins))
      (fun _ => acc.push (.leaf ins))
      (fun kind idx =>
        let idx' := localMap.getD idx idx
        let ins' := if kind == 0 then .local_get idx'
          else if kind == 1 then .local_set idx' else .local_tee idx'
        acc.push (.leaf ins'))
      (fun kind _ _ =>
        if kind == 0 then acc.push (.leaf (.br depth)) else acc.push (.leaf ins))
      (fun _ => acc.push (.leaf ins))
end

/-- Allocate or reuse scratch locals for a list of `WValTy`s during callee inlining. -/
private def assignScratchLocals (baseNumLocals : Nat) :
    List WValTy → Array Nat → Array Nat → Array WValTy → Nat → Nat → Array Nat →
    Array Nat × Array Nat × Array WValTy × Nat × Nat × Array Nat
  | [], p32, p64, added, u32, u64, lmap => (p32, p64, added, u32, u64, lmap)
  | .i32 :: tys, p32, p64, added, u32, u64, lmap =>
    if u32 < p32.size then
      assignScratchLocals baseNumLocals tys p32 p64 added (u32 + 1) u64 (lmap.push p32[u32]!)
    else
      let idx := baseNumLocals + added.size
      assignScratchLocals baseNumLocals tys (p32.push idx) p64 (added.push .i32)
        (u32 + 1) u64 (lmap.push idx)
  | .i64 :: tys, p32, p64, added, u32, u64, lmap =>
    if u64 < p64.size then
      assignScratchLocals baseNumLocals tys p32 p64 added u32 (u64 + 1) (lmap.push p64[u64]!)
    else
      let idx := baseNumLocals + added.size
      assignScratchLocals baseNumLocals tys p32 (p64.push idx) (added.push .i64)
        u32 (u64 + 1) (lmap.push idx)

/-- Emit an inlined callee expansion at a direct `.call` site, reusing per-round typed scratch
locals, zero-initializing non-param callee locals, and wrapping in a typed `block` if needed. -/
public def emitInlinedCallee (baseNumLocals : Nat) (calleeFt : WFuncTy) (callee : RawWFunc)
    (needsWrap : Bool) (acc : Array RawWInstr) (st : InlineState) (cost : Nat) :
    Array RawWInstr × InlineState :=
  let (p32, p64, added, curInstrs, addedInstrs, fwdCnt, expCnt) := st
  let nParams := calleeFt.params.length
  let nLocs := callee.locals.length
  let (p32', p64', added', _, _, localMap) :=
    assignScratchLocals baseNumLocals (calleeFt.params ++ callee.locals) p32 p64 added 0 0 #[]
  let out1 := (List.range nParams).foldl
    (fun (o : Array RawWInstr) k => o.push (.leaf (.local_set localMap[nParams - 1 - k]!))) acc
  let out2 := (List.range nLocs).foldl (fun (o : Array RawWInstr) j =>
    let locIdx := localMap[nParams + j]!
    let z := match callee.locals[j]! with
      | .i32 => WInstr.i32_const 0#32
      | .i64 => WInstr.i64_const 0#64
    o.push (.leaf z) |>.push (.leaf (.local_set locIdx))) out1
  let rewritten := rewriteInlinedSeq localMap 0 #[] callee.body
  let out3 :=
    if needsWrap then
      let wrapBt : WBlockTy := match calleeFt.results with
        | [] => .empty
        | [t] => .val t
        | rs => .inline { params := [], results := rs }
      out2.push (.block wrapBt rewritten.toList)
    else out2 ++ rewritten
  let newCur := if curInstrs + cost > 0 then curInstrs + cost - 1 else 0
  (out3, (p32', p64', added', newCur, addedInstrs + cost, fwdCnt, expCnt + 1))

/-- Attempt to inline one `.call calleeIdx` site inside `callerIdx`. -/
@[expose] public def inlineCallSite (cfg : WNormConfig) (callerIdx baseNumLocals : Nat)
    (rawTypes : Array WFuncTy) (snap : Array RawWFunc) (infos : Array CalleeInlineInfo)
    (calleeIdx : Nat) (acc : Array RawWInstr) (st : InlineState) :
    Array RawWInstr × InlineState :=
  if calleeIdx == callerIdx then
    (acc.push (.leaf (.call calleeIdx)), st)
  else match infos[calleeIdx]?, snap[calleeIdx]? with
    | some (some (instrCount, needsWrap, fwd?)), some callee =>
      if let some target := fwd? then
        let (p32, p64, added, curI, addI, fwdC, expC) := st
        (acc.push (.leaf (.call target)), (p32, p64, added, curI, addI, fwdC + 1, expC))
      else match rawTypes[callee.typeIdx]? with
        | none => (acc.push (.leaf (.call calleeIdx)), st)
        | some calleeFt =>
          let (_, _, _, curI, addI, _, _) := st
          let cost := calleeFt.params.length + 2 * callee.locals.length +
            instrCount + (if needsWrap then 1 else 0)
          let withinCap := curI + cost ≤ cfg.inlineCallerMaxInstrs &&
            (instrCount ≤ 4 || addI + cost ≤ cfg.inlineMaxAddedInstrs)
          if !withinCap then (acc.push (.leaf (.call calleeIdx)), st)
          else emitInlinedCallee baseNumLocals calleeFt callee needsWrap acc st cost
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
    let (bodyArr, st1) := inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos body #[] st
    (acc.push (.block bt bodyArr.toList), st1)
  | .loop bt body =>
    let (bodyArr, st1) := inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos body #[] st
    (acc.push (.loop bt bodyArr.toList), st1)
  | .if_ bt tb eb =>
    let (tbArr, st1) := inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos tb #[] st
    let (ebArr, st2) := inlineRawSeq cfg callerIdx baseNumLocals rawTypes snap infos eb #[] st1
    (acc.push (.if_ bt tbArr.toList ebArr.toList), st2)
  | .global_set _ => (acc.push instr, st)
  | .leaf ins =>
    ins.casesNorm
      (fun calleeIdx =>
        inlineCallSite cfg callerIdx baseNumLocals rawTypes snap infos calleeIdx acc st)
      (fun _ => (acc.push instr, st))
      (fun _ _ => (acc.push instr, st))
      (fun _ _ _ => (acc.push instr, st))
      (fun _ => (acc.push instr, st))
end

/-- Structurally recursive loop executing up to `remRounds` snapshot rounds of tiny-callee inlining.
-/
@[expose] public def inlineRoundsLoop (cfg : WNormConfig) (rawTypes : Array WFuncTy) :
    Nat → Array RawWFunc → Nat → Nat → Nat → Array RawWFunc × Nat × Nat × Nat
  | 0, curFuncs, roundsRun, fwdSites, expSites => (curFuncs, roundsRun, fwdSites, expSites)
  | rem + 1, snap, roundsRun, fwdSites, expSites =>
    let infos := buildCalleeInfos cfg rawTypes snap
    let (nextFuncs, roundFwd, roundExp) := (List.range snap.size).foldl
      (fun ((nf : Array RawWFunc), rFwd, rExp) i =>
        let f := snap[i]!
        match rawTypes[f.typeIdx]? with
        | none => (nf.push f, rFwd, rExp)
        | some ft =>
          let baseLocals := ft.params.length + f.locals.length
          let initSt : InlineState := (#[], #[], #[], rawSeqCount f.body, 0, 0, 0)
          let (bodyArr, (_, _, addedLocs, _, _, fwdC, expC)) :=
            inlineRawSeq cfg i baseLocals rawTypes snap infos f.body #[] initSt
          let f' :=
            if fwdC == 0 && expC == 0 then f
            else { f with locals := f.locals ++ addedLocs.toList, body := bodyArr.toList }
          (nf.push f', rFwd + fwdC, rExp + expC))
      (#[], 0, 0)
    let roundsRun' := roundsRun + 1
    let fwdSites' := fwdSites + roundFwd
    let expSites' := expSites + roundExp
    if roundFwd == 0 && roundExp == 0 then (nextFuncs, roundsRun', fwdSites', expSites')
    else inlineRoundsLoop cfg rawTypes rem nextFuncs roundsRun' fwdSites' expSites'

/-- Run up to `cfg.inlineRounds` bounded snapshot rounds of tiny-callee inlining on `raw`. -/
@[expose] public def inlineRawModuleWithStats (cfg : WNormConfig) (raw : RawWModule) :
    RawWModule × WInlineStats :=
  let beforeCalls := countModuleCalls raw.funcs
  if cfg.inlineRounds == 0 || cfg.inlineMaxInstrs == 0 then
    (raw, { beforeCalls := beforeCalls, afterCalls := beforeCalls })
  else
    let (curFuncs, roundsRun, fwdSites, expSites) :=
      inlineRoundsLoop cfg raw.types.toArray cfg.inlineRounds raw.funcs.toArray 0 0 0
    let outFuncs := curFuncs.toList
    let afterCalls := countModuleCalls outFuncs
    ({ raw with funcs := outFuncs },
     { roundsRun := roundsRun
       beforeCalls := beforeCalls
       afterCalls := afterCalls
       inlinedSites := fwdSites + expSites
       forwardedSites := fwdSites
       expandedSites := expSites })

/-! ## Top-Level AST Normalizer & Verified Lowering Bridge -/

/-- Collect per-function parameter lists and detect whether any function exceeds `maxParams`. -/
@[expose] public def collectFnParamsLoop (rawTypes : Array WFuncTy) (maxParams : Nat) :
    List RawWFunc → Nat → Array (List WValTy) → Bool →
    Except String (Array (List WValTy) × Bool)
  | [], _, acc, hasSpilled => .ok (acc, hasSpilled)
  | f :: rest, i, acc, hasSpilled =>
    match rawTypes[f.typeIdx]? with
    | none => .error "normalizeRawModule: invalid function typeIdx"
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
    let (st, called') ←
      scanRawSeq rawGlobals fnParamsArr maxParams f.body emptyFnNormStats calledFns
    let (_, _, _, _, _, frameBytes) := st
    scanFuncsLoop rawGlobals fnParamsArr maxParams rest (statsAcc.push st) called'
      (max maxFrame frameBytes)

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
    .error "normalizeRawModule: maxParams exceeds maxWasmParams"
  else
    let rawTypes := raw.types.toArray
    let rawGlobals := raw.globals.toArray
    let (fnParamsArr, hasSpilledFn) ← collectFnParamsLoop rawTypes cfg.maxParams raw.funcs 0 #[]
      false
    let raw := (inlineRawModuleWithStats cfg raw).1
    let (statsArr, calledFns, maxSpillFrameBytes) ←
      scanFuncsLoop rawGlobals fnParamsArr cfg.maxParams raw.funcs #[] .empty 0
    if cfg.isolatedState && hasSpilledFn && maxSpillFrameBytes > cfg.auxStackBytes then
      .error "normalizeRawModule: spill frame exceeds auxStackBytes"
    else
      let (immGlobals, globalLocs, mutSlots, spInit?, spCanShareG0, needInit,
           auxBytes, auxInits, auxSpSlot?, auxStackBase, auxStackTop) ←
        planGlobalsAndSlots cfg raw hasSpilledFn
      let fnShift := if needInit then 1 else 0
      let (initTypeIdx, typesArr0) :=
        if needInit then internFuncTy #[] { params := [], results := [] } else (0, #[])
      let (typesArr1, fnNewTypeIdxs) :=
        internFuncTypesLoop rawTypes cfg.maxParams raw.funcs typesArr0 #[]
      let spResetVal? : Option (BitVec 32) :=
        if spCanShareG0 then some (BitVec.ofNat 32 rawGlobals[0]!.init.toNat) else none
      let outFuncs0 : Array WFunc :=
        if needInit then
          let used : StrSet := raw.funcs.foldl (fun s f => s.insert f.name) .empty
          let initName := pickFreshFnNameStrSet used cfg.initFnName
          let initBody := buildInitDataBody raw.dataSegs mutSlots spInit? cfg.initFlagSlot
          #[{ name := initName, typeIdx := initTypeIdx, locals := [], body := initBody }]
        else #[]
      let (typesArr2, outFuncs) ←
        normFuncsLoop cfg rawTypes fnParamsArr globalLocs calledFns
          spResetVal? needInit fnShift auxSpSlot? auxStackBase auxStackTop
          fnNewTypeIdxs statsArr raw.funcs 0 typesArr1 outFuncs0
      .ok { types := typesArr2.toList, funcs := outFuncs.toList, memory := raw.memory,
            globals := immGlobals,
            dataSegs := if cfg.isolatedState then raw.dataSegs else [],
            auxBytes := auxBytes, auxInits := auxInits }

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
