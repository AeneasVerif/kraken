module

public import LeanQbe.T.Amd64.Asm.Encode
public import LeanQbe.T.Amd64.PrintATTAlign
public import LeanQbe.T.Asm.Elf64
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# x86-64 M1 Program Lowering (`Lower`)

Lowers x86-64 assembly directives (`List Kraken.X64.Directive`) or named function modules
(`List (String × List Directive)` / `List (String × List Kraken.X64.Instr)`) into a
structured `LoweredModule` containing:
1. Resolved variable-length x86-64 instructions (`LoweredInsn` wrapping `ResolvedInstr`) with
   `.p2align 5,,12` loop-header NOP padding (`1..12`B matching `llvm-mc`), monotone `short`->`near`
   branch relaxation, internal `STB_LOCAL` branch/call/`ripRel` resolution, and external/global
   `STB_GLOBAL` `R_X86_64_PLT32` / `R_X86_64_PC32` relocations.
2. Optional inline `.byteArray` / `.word` data items (`LoweredItem.data`).
3. Pure `ByteArray` serialization (`emitText`) ready for ELF64 emission (`EmitElf`) and
   constructive soundness proofs (`LowerSound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

open Kraken.X64
open LeanQbe.T.Asm

/-- A single lowered variable-length x86-64 instruction slot in `.text`. -/
public structure LoweredInsn where
  offset : Nat
  resolved : ResolvedInstr
  isAlignNop : Bool := false
  reloc? : Option ElfReloc := none
  deriving Repr, BEq

/-- A lowered `.text` item: either an encoded `ResolvedInstr` or raw `.byteArray`/`.word` bytes. -/
public inductive LoweredItem where
  | insn (li : LoweredInsn)
  | data (offset : Nat) (bytes : List UInt8)
  deriving Repr, BEq

/-- Byte length of a `LoweredItem`. -/
@[expose] public def LoweredItem.byteLen : LoweredItem → Nat
  | .insn li => (encodeResolved li.resolved).length
  | .data _ bs => bs.length

/-- Byte offset of a `LoweredItem` in `.text`. -/
@[expose] public def LoweredItem.offset : LoweredItem → Nat
  | .insn li => li.offset
  | .data off _ => off

/-- Exact encoded bytes of a `LoweredItem`. -/
@[expose] public def LoweredItem.bytes : LoweredItem → List UInt8
  | .insn li => encodeResolved li.resolved
  | .data _ bs => bs

/-- A defined label or function symbol recorded during lowering. -/
public structure LoweredLabel where
  name : String
  offset : Nat
  isGlobal : Bool
  isLocalBlock : Bool
  deriving Repr, BEq, DecidableEq

/-- Complete lowered x86-64 module ready for serialization and ELF64 object emission. -/
public structure LoweredModule where
  items : List LoweredItem
  codeEnd : Nat
  labels : List LoweredLabel
  globals : List String
  loopAlign : Bool := true
  deriving Repr, BEq

/-- All instruction slots in `lm`, in `.text` offset order. -/
@[expose] public def LoweredModule.insns (lm : LoweredModule) : List LoweredInsn :=
  lm.items.filterMap fun
    | .insn li => some li
    | .data _ _ => none

/-- All `.rela.text` relocations emitted by `lm`, in instruction offset order. -/
@[expose] public def LoweredModule.relocs (lm : LoweredModule) : List ElfReloc :=
  lm.items.filterMap fun
    | .insn li => li.reloc?
    | .data _ _ => none

/-- True iff `lm` contains only instructions (no raw `.byteArray`/`.word` data items). -/
@[expose] public def LoweredModule.isPureCode (lm : LoweredModule) : Bool :=
  lm.items.all fun
    | .insn _ => true
    | .data _ _ => false

/-- Byte width of a non-register immediate for `Width`. -/
@[expose] public def immWidthByteCount : Width → Nat
  | .W8 => 1
  | .W16 => 2
  | .W32 | .W64 => 4

@[expose] public def addrIsRip : ResolvedMemAddr → Bool
  | .ripRel _ => true
  | _ => false

@[expose] public def rmIsRip : ResolvedRm → Bool
  | .mem a => addrIsRip a
  | .reg _ => false

@[expose] public def opdIsRip : ResolvedOperand → Bool
  | .mem a => addrIsRip a
  | _ => false

/-- Return trailing immediate byte count after the 4-byte `disp32` whenever `ri` uses a
RIP-relative memory operand (`ripRel`), or `none` if `ri` does not use `ripRel`. -/
@[expose] public def ripTrailerLen? : ResolvedInstr → Option Nat
  | .alu _ w dst (.imm v) =>
    if rmIsRip dst then
      some (if w == .W8 || fitsImm8 w v then 1 else immWidthByteCount w)
    else none
  | .alu _ _ dst (.reg _) | .mov _ dst (.reg _) | .test _ dst (.reg _) =>
    if rmIsRip dst then some 0 else none
  | .alu _ _ (.reg _) (.mem a) | .mov _ (.reg _) (.mem a) =>
    if addrIsRip a then some 0 else none
  | .unary _ _ dst | .incDec _ _ dst | .bitcnt _ _ _ dst | .adcCarry _ _ _ dst
  | .movsx _ _ _ dst | .movzx _ _ _ dst | .setcc _ dst | .cmovcc _ _ _ dst
  | .bmi2Shift _ _ _ dst _ | .mulx _ _ _ dst | .jmpInd dst | .callInd dst =>
    if rmIsRip dst then some 0 else none
  | .shift _ _ dst .cl => if rmIsRip dst then some 0 else none
  | .shift _ _ dst (.imm8 c) =>
    if rmIsRip dst then some (if c == 1#8 then 0 else 1) else none
  | .doubleShift _ _ dst _ .cl => if rmIsRip dst then some 0 else none
  | .doubleShift _ _ dst _ (.imm8 _) => if rmIsRip dst then some 1 else none
  | .mov w dst (.imm _) =>
    if rmIsRip dst then some (immWidthByteCount w) else none
  | .test w dst (.imm _) =>
    if rmIsRip dst then some (immWidthByteCount w) else none
  | .lea _ _ a => if addrIsRip a then some 0 else none
  | .imul2 _ _ src => if opdIsRip src then some 0 else none
  | .rorx _ _ src _ => if rmIsRip src then some 1 else none
  | _ => none

@[expose] public def ripAddrOfRm {w : Width} : RegOrMem w → Option AddrExpr
  | .mem a => if a.base == some .rip then some a else none
  | .reg _ => none

@[expose] public def ripAddrOfOpd {w : Width} : Operand w → Option AddrExpr
  | .regOrMem rm => ripAddrOfRm rm
  | .imm _ => none

@[expose] public def ripAddrOfInstr? : Instr → Option AddrExpr
  | .regular .W64 _ op =>
    match op with
    | .add d s | .or d s | .adc d s | .sbb d s | .and d s | .sub d s | .xor d s | .cmp d s
    | .mov d s => ripAddrOfRm d <|> ripAddrOfOpd s
    | .test a b => ripAddrOfRm a <|> ripAddrOfOpd b
    | .imul none (.reg _) s => ripAddrOfOpd s
    | .not d | .neg d | .mul d | .imul1 d | .div d | .idiv d | .inc d | .dec d
    | .rol d _ | .ror d _ | .shl d _ | .shr d _ | .sar d _ | .shld d _ _ | .shrd d _ _
    | .shlx _ d _ | .sarx _ d _ | .shrx _ d _ | .popcnt _ d | .tzcnt _ d | .lzcnt _ d
    | .adcx _ d | .adox _ d | .setcc _ d | .cmovcc _ _ d | .rorx _ d _ | .mulx _ _ d =>
      ripAddrOfRm d
    | .movsx _ d | .movzx _ d => ripAddrOfRm d
    | .lea _ a => if a.base == some .rip then some a else none
    | .jmp (.mem a) | .call (.mem a) => if a.base == some .rip then some a else none
    | _ => none
  | _ => none

/-- Intermediate item produced during Pass 1 before branch relaxation. -/
public inductive LowerAsmItem where
  | label (name : String)
  | fixed (ri : ResolvedInstr)
  | rawData (bytes : List UInt8)
  | relBranch (isJcc : Bool) (cc : CondCode) (sym : String) (isExternal : Bool)
  | relImmBranch (isJcc : Bool) (cc : CondCode) (delta : Int)
  | callSym (sym : String) (isExternal : Bool)
  | callImm (delta : Int)
  | ripInstr (ins : Instr) (ripTarget? : Option String) (isExternal : Bool)
  deriving Repr, Inhabited

/-- Encode a `.word n e` directive into `n` little-endian bytes (`n ∈ {1, 2, 4, 8}`). -/
@[expose] public def encodeWordBytes (n : Nat) (e : ConstExpr) : Except String (List UInt8) := do
  if n != 1 && n != 2 && n != 4 && n != 8 then
    throw s!"Lower: unsupported .word byte width {n}"
  let v ← evalConstInt e
  let bv := BitVec.ofInt (n * 8) v
  let bytes := (List.range n).map fun k =>
    UInt8.ofNat ((bv.toNat >>> (8 * k)) &&& 0xff)
  pure bytes

/-- Collect all defined labels and reject empty or duplicate label names. -/
public def scanDefinedLabels (dirs : List Directive) :
    Except String (Std.HashSet String) := do
  let mut defined : Std.HashSet String := {}
  for d in dirs do
    match d with
    | .label l =>
      if l.isEmpty then
        throw "Lower: empty label name"
      if defined.contains l then
        throw s!"duplicate label '{l}'"
      defined := defined.insert l
    | _ => pure ()
  pure defined

/-- Validate global symbol declarations against defined labels. -/
public def buildGlobalSet (globals : List String)
    (definedLabels : Std.HashSet String) : Except String (Std.HashSet String) := do
  let mut gset : Std.HashSet String := {}
  for g in globals do
    if g.isEmpty then
      throw "Lower: empty global symbol name"
    if gset.contains g then
      throw s!"Lower: duplicate global symbol '{g}'"
    if !definedLabels.contains g then
      throw s!"global symbol '{g}' not defined in directives"
    gset := gset.insert g
  pure gset

/-- Translate one `Directive` into a `LowerAsmItem`. -/
@[expose] public def directiveToItem (globalSet definedLabels : Std.HashSet String) :
    Directive → Except String LowerAsmItem
  | .label l => .ok (.label l)
  | .byteArray bs => .ok (.rawData bs.toList)
  | .word n e => do .ok (.rawData (← encodeWordBytes n e))
  | .instr ins =>
    match ins with
    | .regular .W64 .W64 (.jcc cc l) =>
      if l.isEmpty then .error "jcc: empty branch target label"
      else
        let isExt := globalSet.contains l || !definedLabels.contains l
        .ok (.relBranch true cc l isExt)
    | .regular .W64 .W64 (.jmp (.rel c)) =>
      match extractRelLabel? c with
      | some l =>
        if l.isEmpty then .error "jmp: empty branch target label"
        else
          let isExt := globalSet.contains l || !definedLabels.contains l
          .ok (.relBranch false .o l isExt)
      | none => do
        .ok (.relImmBranch false .o (← evalConstInt c))
    | .regular .W64 .W64 (.call (.rel c)) =>
      match extractRelLabel? c with
      | some l =>
        if l.isEmpty then .error "call: empty call target symbol"
        else
          let isExt := globalSet.contains l || !definedLabels.contains l
          .ok (.callSym l isExt)
      | none => do
        .ok (.callImm (← evalConstInt c))
    | _ =>
      match ripAddrOfInstr? ins with
      | some a =>
        match extractRelLabel? a.disp with
        | some sym =>
          if sym.isEmpty then .error "rip-relative: empty target symbol"
          else
            let isExt := globalSet.contains sym || !definedLabels.contains sym
            .ok (.ripInstr ins (some sym) isExt)
        | none => .ok (.ripInstr ins none false)
      | none => do
        let ri ← resolveNonBranchInstr (fun _ _ => .error "unexpected RIP-relative operand") ins
        .ok (.fixed ri)

/-- Tail-recursive translation of `List Directive` into `List LowerAsmItem`. -/
@[expose] public def buildItemsAux (globalSet definedLabels : Std.HashSet String)
    (acc : List LowerAsmItem) : List Directive → Except String (List LowerAsmItem)
  | [] => .ok acc.reverse
  | d :: rest => do
    let it ← directiveToItem globalSet definedLabels d
    buildItemsAux globalSet definedLabels (it :: acc) rest

private inductive RelaxOp where
  | label (lblIdx : Nat) (isAlign isLocal : Bool)
  | fixed (len : Nat)
  | branch (brIdx : Nat) (isJcc : Bool)

private def pushFixedOp (ops : Array RelaxOp) (len : Nat) : Array RelaxOp :=
  if len == 0 then ops
  else if h : 0 < ops.size then
    match ops[ops.size - 1] with
    | .fixed prev => ops.set (ops.size - 1) (.fixed (prev + len))
    | _ => ops.push (.fixed len)
  else
    ops.push (.fixed len)

private def relaxAux (fuel : Nat) (ops : Array RelaxOp)
    (branchTargets : Array Nat) (labelPcs branchPcs : Array Nat)
    (brNear : Array Bool) : Except String (Array Bool × Array Nat × Nat) := do
  let mut lpcs := labelPcs
  let mut bpcs := branchPcs
  let mut pc : Nat := 0
  for op in ops do
    match op with
    | .label lblIdx isAlign isLocal =>
      if isAlign then
        pc := pc + (if isLocal then alignPadLen pc else entryAlignPadLen pc)
      lpcs := lpcs.set! lblIdx pc
    | .fixed len =>
      pc := pc + len
    | .branch brIdx isJcc =>
      bpcs := bpcs.set! brIdx pc
      pc := pc + branchLen isJcc brNear[brIdx]!
  let mut nextNear := brNear
  let mut changed := false
  for brIdx in [0:branchTargets.size] do
    if !nextNear[brIdx]! then
      let insPc := bpcs[brIdx]!
      let targetPc := lpcs[branchTargets[brIdx]!]!
      let delta : Int := (targetPc : Int) - ((insPc + 2 : Nat) : Int)
      if delta < -128 || delta > 127 then
        nextNear := nextNear.set! brIdx true
        changed := true
  if !changed then
    pure (nextNear, lpcs, pc)
  else
    match fuel with
    | 0 => throw "internal error: branch relaxation did not converge"
    | k + 1 => relaxAux k ops branchTargets lpcs bpcs nextNear

/-- Total structurally-recursive monotone `short` -> `near` branch relaxation loop
over precomputed compact layout ops (`RelaxOp`). -/
public def relaxLoop (fuel : Nat) (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (items : Array LowerAsmItem) (isNear : Array Bool) :
    Except String (Array Bool × Std.HashMap String Nat × Nat) := do
  let dummyRip : Nat → ConstExpr → Except String (BitVec 32) := fun _ _ => .ok 0#32
  let mut labelNames : Array String := #[]
  let mut labelIdMap : Std.HashMap String Nat := {}
  for idx in [0:items.size] do
    if let .label l := items[idx]! then
      let lblId := labelNames.size
      labelNames := labelNames.push l
      labelIdMap := labelIdMap.insert l lblId
  let mut ops : Array RelaxOp := #[]
  let mut branchTargets : Array Nat := #[]
  let mut branchItemIdxs : Array Nat := #[]
  let mut lblCounter : Nat := 0
  for idx in [0:items.size] do
    match items[idx]! with
    | .label l =>
      let isLocal := LeanQbe.T.PrintAlignCommon.isLocalLabel l
      let isAlign := loopAlign && (!isLocal || loopHdrs.contains l)
      ops := ops.push (.label lblCounter isAlign isLocal)
      lblCounter := lblCounter + 1
    | .fixed ri =>
      ops := pushFixedOp ops (encodeResolved ri).length
    | .rawData bs =>
      ops := pushFixedOp ops bs.length
    | .relBranch isJcc _ sym isExt =>
      if isExt || isNear[idx]! then
        ops := pushFixedOp ops (branchLen isJcc isNear[idx]!)
      else
        let some targetLbl := labelIdMap.get? sym
          | throw s!"undefined local label '{sym}'"
        let brIdx := branchTargets.size
        branchTargets := branchTargets.push targetLbl
        branchItemIdxs := branchItemIdxs.push idx
        ops := ops.push (.branch brIdx isJcc)
    | .relImmBranch isJcc _ _ =>
      ops := pushFixedOp ops (branchLen isJcc isNear[idx]!)
    | .callSym .. | .callImm .. =>
      ops := pushFixedOp ops 5
    | .ripInstr ins .. =>
      let ri ← resolveNonBranchInstr dummyRip ins
      ops := pushFixedOp ops (encodeResolved ri).length
  let labelPcs := Array.replicate labelNames.size 0
  let branchPcs := Array.replicate branchTargets.size 0
  let brNear := Array.replicate branchTargets.size false
  let (finalBrNear, finalLabelPcs, codeEnd) ←
    relaxAux fuel ops branchTargets labelPcs branchPcs brNear
  let mut outNear := isNear
  for brIdx in [0:branchItemIdxs.size] do
    if finalBrNear[brIdx]! then
      outNear := outNear.set! branchItemIdxs[brIdx]! true
  let mut labelsMap : Std.HashMap String Nat := {}
  for lblIdx in [0:labelNames.size] do
    labelsMap := labelsMap.insert labelNames[lblIdx]! finalLabelPcs[lblIdx]!
  pure (outNear, labelsMap, codeEnd)

/-- Resolve a `relBranch` or `relImmBranch` at byte offset `curPc`. -/
@[expose] public def lowerRelBranch (isJcc near : Bool) (cc : CondCode)
    (curPc : Nat) (delta : Int) : Except String LoweredInsn := do
  if near then
    let d32 ← checkSignedBits "near branch" 32 delta
    let ri := if isJcc then ResolvedInstr.jcc32 cc d32 else ResolvedInstr.jmp32 d32
    .ok { offset := curPc, resolved := ri }
  else
    let d8 ← checkSignedBits "short branch" 8 delta
    let ri := if isJcc then ResolvedInstr.jcc8 cc d8 else ResolvedInstr.jmp8 d8
    .ok { offset := curPc, resolved := ri }

/-- Resolve one `LowerAsmItem` (other than `.label`) at byte offset `curPc`. -/
@[expose] public def lowerNonLabelItem (labelsMap : Std.HashMap String Nat)
    (curPc : Nat) (it : LowerAsmItem) (near : Bool) : Except String LoweredItem := do
  match it with
  | .label _ => .error "internal error: unexpected label in lowerNonLabelItem"
  | .fixed ri => .ok (.insn { offset := curPc, resolved := ri })
  | .rawData bs => .ok (.data curPc bs)
  | .relBranch isJcc cc sym isExt =>
    if isExt then
      let opOff := if isJcc then 2 else 1
      let r : ElfReloc := { offset := curPc + opOff, sym, kind := .x86_64Plt32, addend := -4 }
      let ri := if isJcc then ResolvedInstr.jcc32 cc 0#32 else ResolvedInstr.jmp32 0#32
      .ok (.insn { offset := curPc, resolved := ri, reloc? := some r })
    else
      let some targetPc := labelsMap.get? sym | .error s!"undefined local label '{sym}'"
      let len := branchLen isJcc near
      let delta : Int := (targetPc : Int) - ((curPc + len : Nat) : Int)
      .ok (.insn (← lowerRelBranch isJcc near cc curPc delta))
  | .relImmBranch isJcc cc delta =>
    .ok (.insn (← lowerRelBranch isJcc near cc curPc delta))
  | .callSym sym isExt =>
    if isExt then
      let r : ElfReloc := { offset := curPc + 1, sym, kind := .x86_64Plt32, addend := -4 }
      .ok (.insn { offset := curPc, resolved := .call32 0#32, reloc? := some r })
    else
      let some targetPc := labelsMap.get? sym | .error s!"undefined local call '{sym}'"
      let delta : Int := (targetPc : Int) - ((curPc + 5 : Nat) : Int)
      let d32 ← checkSignedBits "call rel32" 32 delta
      .ok (.insn { offset := curPc, resolved := .call32 d32 })
  | .callImm delta =>
    let d32 ← checkSignedBits "call rel32" 32 delta
    .ok (.insn { offset := curPc, resolved := .call32 d32 })
  | .ripInstr ins ripTarget? isExt =>
    match isExt, ripTarget? with
    | true, some sym =>
      let ri ← resolveNonBranchInstr (fun _ _ => .ok 0#32) ins
      match ripTrailerLen? ri with
      | none => .error "internal error: missing RIP-relative operand in lowered instruction"
      | some tlen =>
        let encLen := (encodeResolved ri).length
        if encLen < 4 + tlen then
          .error "internal error: invalid RIP-relative encoding length"
        else
          let dispOff := encLen - 4 - tlen
          if ((encodeResolved ri).drop dispOff).take 4 != [0, 0, 0, 0] then
            .error "internal error: non-zero RIP relocation slot"
          else
            let addend : Int64 := Int64.ofInt (-((4 + tlen : Nat) : Int))
            let r : ElfReloc := { offset := curPc + dispOff, sym, kind := .x86_64Pc32, addend }
            .ok (.insn { offset := curPc, resolved := ri, reloc? := some r })
    | _, _ =>
      let resRip : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
        match extractRelLabel? disp with
        | some sym =>
          match labelsMap.get? sym with
          | some targetPc =>
            checkSignedBits "ripRel32" 32 ((targetPc : Int) - ((curPc + len : Nat) : Int))
          | none => .error s!"undefined RIP-relative target '{sym}'"
        | none => do
          checkSignedBits "ripRel32" 32 (← evalConstInt disp)
      let ri ← resolveNonBranchInstr resRip ins
      .ok (.insn { offset := curPc, resolved := ri })

/-- Pass 2 tail-recursive lowering from relaxed `(LowerAsmItem × Bool)` pairs into
`LoweredItem`s and `LoweredLabel`s, checking exact byte offset consistency. -/
@[expose] public def lowerItemsAux
    (isLoopHdr isGlobal : String → Bool)
    (labelsMap : Std.HashMap String Nat)
    (codeEnd curPc : Nat)
    (acc : List LoweredItem) (lblAcc : List LoweredLabel) :
    List (LowerAsmItem × Bool) → Except String (List LoweredItem × List LoweredLabel)
  | [] =>
    if curPc == codeEnd then .ok (acc.reverse, lblAcc.reverse)
    else .error "internal error: Pass 1 / Pass 2 code size mismatch"
  | (it, near) :: rest => do
    match it with
    | .label l =>
      let pad :=
        if isLoopHdr l then
          if LeanQbe.T.PrintAlignCommon.isLocalLabel l then alignPadLen curPc
          else entryAlignPadLen curPc
        else 0
      match NopLen.ofNat? pad with
      | some nl =>
        let li : LoweredInsn := { offset := curPc, resolved := .nop nl, isAlignNop := true }
        let curPc' := curPc + (encodeResolved (.nop nl)).length
        let lbl : LoweredLabel := {
          name := l, offset := curPc', isGlobal := isGlobal l,
          isLocalBlock := !isGlobal l && LeanQbe.T.PrintAlignCommon.isLocalLabel l
        }
        lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd curPc'
          (.insn li :: acc) (lbl :: lblAcc) rest
      | none =>
        let lbl : LoweredLabel := {
          name := l, offset := curPc, isGlobal := isGlobal l,
          isLocalBlock := !isGlobal l && LeanQbe.T.PrintAlignCommon.isLocalLabel l
        }
        lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd curPc acc (lbl :: lblAcc) rest
    | _ =>
      let li ← lowerNonLabelItem labelsMap curPc it near
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd (curPc + li.byteLen)
        (li :: acc) lblAcc rest

/-- Lower `dirs : List Kraken.X64.Directive` with exported `.globl` names `globals`
into a `LoweredModule`. When `loopAlign = true`, backward-branch loop headers are padded
with `.p2align 5,,12` NOPs (`1..12`B matching `llvm-mc`). When `bindDefinedGlobalsLocally = true`,
intra-module calls/jumps/RIP-refs to defined globals resolve directly to PC-relative offsets
with zero relocations. -/
@[expose] public def lowerDirectives (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String LoweredModule := do
  let definedLabels ← scanDefinedLabels dirs
  let globalSet ← buildGlobalSet globals definedLabels
  let loopHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Amd64.detectLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  let extGlobalSet : Std.HashSet String :=
    if bindDefinedGlobalsLocally then {} else globalSet
  let itemsList ← buildItemsAux extGlobalSet definedLabels [] dirs
  let items := itemsList.toArray
  let initNear := items.map fun
    | .relBranch _ _ _ isExt => isExt
    | .relImmBranch _ _ delta => delta < -128 || delta > 127
    | _ => false
  let (isNear, labelsMap, codeEnd) ←
    relaxLoop (items.size + 2) loopAlign loopHdrs items initNear
  if isNear.size != itemsList.length then
    throw "internal error: branch mode array size mismatch"
  let isLoopHdr : String → Bool :=
    fun l => loopAlign && (!LeanQbe.T.PrintAlignCommon.isLocalLabel l || loopHdrs.contains l)
  let isGlobal : String → Bool := fun l => globalSet.contains l
  let (loweredItems, labels) ←
    lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd 0 [] [] (itemsList.zip isNear.toList)
  pure {
    items := loweredItems
    codeEnd
    labels
    globals
    loopAlign
  }

/-- Lower a single named x86-64 function (`name`, `dirs`) into a `LoweredModule`. -/
@[expose] public def lowerFn (name : String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String LoweredModule :=
  let body := match dirs with
    | .label l :: _ => if l == name then dirs else .label name :: dirs
    | _ => .label name :: dirs
  lowerDirectives [name] body loopAlign bindDefinedGlobalsLocally

/-- Normalize `(name, dirs)` pairs into a flat directive stream and global symbol list. -/
@[expose] public def flattenDirModule (fns : List (String × List Directive)) :
    List String × List Directive :=
  let globals := fns.map Prod.fst
  let dirs := fns.foldr (init := []) fun (nm, ds) acc =>
    let body := match ds with
      | .label l :: _ => if l == nm then ds else .label nm :: ds
      | _ => .label nm :: ds
    body ++ acc
  (globals, dirs)

/-- Lower a module of named x86-64 functions (`List (String × List Directive)`) into a
single `LoweredModule`. -/
@[expose] public def lowerDirModule (fns : List (String × List Directive))
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String LoweredModule :=
  let (globals, dirs) := flattenDirModule fns
  lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally

/-- Lower a module of named x86-64 instruction lists (`List (String × List Instr)`)
into a `LoweredModule`. -/
@[expose] public def lowerInstrModule (fns : List (String × List Instr))
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String LoweredModule :=
  lowerDirModule (fns.map fun (nm, is) => (nm, is.map Kraken.Directive.instr))
    loopAlign bindDefinedGlobalsLocally

/-- Append a `List UInt8` onto a `ByteArray`. -/
@[expose] public def pushBytes (buf : ByteArray) (bs : List UInt8) : ByteArray :=
  bs.foldl ByteArray.push buf

/-- Append encoded machine bytes for `items` onto `buf`. -/
@[expose] public def emitItems (items : List LoweredItem)
    (buf : ByteArray := ByteArray.empty) : ByteArray :=
  match items with
  | [] => buf
  | it :: rest => emitItems rest (pushBytes buf it.bytes)

/-- Serialize the complete `.text` section bytes of `lm`. -/
@[expose] public def emitText (lm : LoweredModule) : ByteArray :=
  emitItems lm.items ByteArray.empty

end LeanQbe.T.Amd64.Asm
