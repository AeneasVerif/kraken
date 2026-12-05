module

public import LeanQbe.T.Amd64.AsmV2.Codec
public import LeanQbe.T.Amd64.AsmV2.Sound
public import LeanQbe.T.Amd64.PrintATTAlign
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# x86-64 `Amd64/AsmV2` ELF64 Relocatable Object Lowering & Emitter (`ElfLower`)

Routes x86-64 ELF64 `ET_REL` `.o` emission directly through `Amd64/AsmV2` (`Codec` + `Sound`)
and shared `LeanQbe.T.Asm.EmitElf`:
1. When `loopAlign = false` and the module has zero external relocations, calls
   `Codec.assembleX64With` directly so `.text` is verified by `Sound.assembleX64With_refines`
   (`XedKrakenDecodeRel` over `294` Intel XED blocks).
2. When `loopAlign = true` and the module has zero external relocations, inserts Option-A
   `<= 9`-byte `.nop` alignment directives via `insertAlignPads` and invokes
   `Codec.assembleX64With` directly (`lowerDirectives_closed_sound_aligned`).
3. When external relocations exist, layers monotone `relaxLoop`, Option-A `1..15`B `encodeNop`
   (`.p2align 4` entries / `.p2align 5,,12` loop headers), and `R_X86_64_PLT32` / `R_X86_64_PC32`
   relocation recording on top of `Codec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64
open LeanQbe.T.Asm

/-- Complete lowered x86-64 ELF64 module assembled via `Amd64/AsmV2`. -/
public structure ElfLoweredModule where
  bytes : ByteArray
  labels : List ElfLabel
  relocs : List ElfReloc
  globals : List String
  loopAlign : Bool := true
  deriving Repr, BEq

/-- Single Option-A `0..9`-byte x86-64 NOP encoding (matches `Codec.encodeNopPacket`). -/
@[expose] public def encodeNopOne : Nat → List UInt8
  | 0  => []
  | 1  => [0x90]
  | 2  => [0x66, 0x90]
  | 3  => [0x0f, 0x1f, 0x00]
  | 4  => [0x0f, 0x1f, 0x40, 0x00]
  | 5  => [0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 6  => [0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 7  => [0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00]
  | 8  => [0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 9  => [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | _  => []

/-- Option-A `1..15`-byte x86-64 NOP alignment sequence (at most two `<= 9`-byte NOPs). -/
@[expose] public def encodeNop (n : Nat) : List UInt8 :=
  if n ≤ 15 then (splitNopPad n).flatMap encodeNopOne else []

@[expose] public def branchLen (isJcc isNear : Bool) : Nat :=
  if isNear then (if isJcc then 6 else 5) else 2

@[expose] public def alignPadLen (pc : Nat) : Nat :=
  let rem := pc % 32
  if rem == 0 then 0 else let pad := 32 - rem; if pad <= 12 then pad else 0

@[expose] public def entryAlignPadLen (pc : Nat) : Nat :=
  let rem := pc % 16
  if rem == 0 then 0 else 16 - rem

@[expose] public def alignPadForLabel (isLoopHdr : String → Bool) (l : String) (pc : Nat) : Nat :=
  if isLoopHdr l then
    if LeanQbe.T.PrintAlignCommon.isLocalLabel l then alignPadLen pc
    else entryAlignPadLen pc
  else 0

/-- Insert Option-A `<= 9`-byte `.nop` alignment padding directives before aligned labels,
tracking the exact byte offset `pc` and branch counter `brIdx`. -/
@[expose] public def insertAlignPads (rc : RelaxChoices) (isLoopHdr : String → Bool) :
    Nat → Nat → List Directive → Except String (List Directive)
  | _, _, [] => .ok []
  | pc, brIdx, .label l :: rest => do
    let pad := alignPadForLabel isLoopHdr l pc
    let ks := splitNopPad pad
    let tail ← insertAlignPads rc isLoopHdr (pc + pad) brIdx rest
    .ok ((ks.map nopDir) ++ .label l :: tail)
  | pc, brIdx, d :: rest => do
    let (sz, brIdx') ← dirByteLen rc brIdx d
    let tail ← insertAlignPads rc isLoopHdr (pc + sz) brIdx' rest
    .ok (d :: tail)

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
  | fixed (bytes : List UInt8)
  | relBranch (isJcc : Bool) (cc : CondCode) (sym : String) (isExternal : Bool)
  | relImmBranch (isJcc : Bool) (cc : CondCode) (delta : Int)
  | callSym (sym : String) (isExternal : Bool)
  | callImm (delta : Int)
  | ripInstr (ins : Instr) (encLen : Nat) (ripTarget? : Option String)
      (isExternal : Bool) (dummyPkt : EncPacket)
  deriving Repr, Inhabited

@[expose] public def LowerAsmItem.isExtReloc : LowerAsmItem → Bool
  | .relBranch _ _ _ isExt => isExt
  | .callSym _ isExt => isExt
  | .ripInstr _ _ (some _) isExt _ => isExt
  | _ => false

public def scanDefinedLabels (dirs : List Directive) :
    Except String (Std.HashSet String) := do
  let mut defined : Std.HashSet String := {}
  for d in dirs do
    match d with
    | .label l =>
      if l.isEmpty then throw "ElfLower: empty label name"
      if defined.contains l then throw s!"duplicate label '{l}'"
      defined := defined.insert l
    | _ => pure ()
  pure defined

public def buildGlobalSet (globals : List String)
    (definedLabels : Std.HashSet String) : Except String (Std.HashSet String) := do
  let mut gset : Std.HashSet String := {}
  for g in globals do
    if g.isEmpty then throw "ElfLower: empty global symbol name"
    if gset.contains g then throw s!"ElfLower: duplicate global symbol '{g}'"
    if !definedLabels.contains g then throw s!"global symbol '{g}' not defined in directives"
    gset := gset.insert g
  pure gset

@[expose] public def directiveToItem (isExtSym : String → Bool) :
    Directive → Except String LowerAsmItem
  | .label l => .ok (.label l)
  | .byteArray bs => .ok (.fixed bs.data.toList)
  | .word n e =>
    match evalWordBytesX64 n e with
    | some bs => .ok (.fixed bs)
    | none => .error s!"ElfLower: unsupported .word byte width {n}"
  | .instr ins =>
    match isRelBranchInstr ins with
    | some (isJcc, cc, res) => do
      let tgt ← res
      match tgt with
      | .inl sym => .ok (.relBranch isJcc cc sym (isExtSym sym))
      | .inr delta => .ok (.relImmBranch isJcc cc delta)
    | none =>
      match isRelCallInstr ins with
      | some res => do
        let tgt ← res
        match tgt with
        | .inl sym => .ok (.callSym sym (isExtSym sym))
        | .inr delta => .ok (.callImm delta)
      | none => do
        let pkt ← encodeNonBranchPacket (fun _ _ => .ok 0#32) ins
        match pkt.modrm? with
        | some (_, .mem (.ripRel _)) =>
          match ripAddrOfInstr? ins with
          | none => .error "ElfLower: missing RIP-relative address in instruction"
          | some a =>
            match extractRelLabel? a.disp with
            | some sym =>
              if sym.isEmpty then .error "rip-relative: empty target symbol"
              else .ok (.ripInstr ins (encodePacket pkt).length (some sym) (isExtSym sym) pkt)
            | none => .ok (.ripInstr ins (encodePacket pkt).length none false pkt)
        | _ => .ok (.fixed (encodePacket pkt))

@[expose] public def buildItemsAux (isExtSym : String → Bool) (acc : List LowerAsmItem) :
    List Directive → Except String (List LowerAsmItem)
  | [] => .ok acc.reverse
  | d :: rest => do
    let it ← directiveToItem isExtSym d
    buildItemsAux isExtSym (it :: acc) rest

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
    | .fixed len => pc := pc + len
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
returning `(isNearPerItem, shortBranches, labelsMap, codeEnd)`. -/
public def relaxLoop (fuel : Nat) (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (items : Array LowerAsmItem) (initNear : Array Bool) :
    Except String (Array Bool × Array Bool × Std.HashMap String Nat × Nat) := do
  let mut labelNames : Array String := #[]
  let mut labelIdMap : Std.HashMap String Nat := {}
  for idx in [0:items.size] do
    if let .label l := items[idx]! then
      labelIdMap := labelIdMap.insert l labelNames.size
      labelNames := labelNames.push l
  let mut ops : Array RelaxOp := #[]
  let mut branchTargets : Array Nat := #[]
  let mut branchItemIdxs : Array Nat := #[]
  let mut allBranchItemIdxs : Array Nat := #[]
  let mut lblCounter : Nat := 0
  for idx in [0:items.size] do
    match items[idx]! with
    | .label l =>
      let isLocal := LeanQbe.T.PrintAlignCommon.isLocalLabel l
      let isAlign := loopAlign && (!isLocal || loopHdrs.contains l)
      ops := ops.push (.label lblCounter isAlign isLocal)
      lblCounter := lblCounter + 1
    | .fixed bs => ops := pushFixedOp ops bs.length
    | .relBranch isJcc _ sym isExt =>
      allBranchItemIdxs := allBranchItemIdxs.push idx
      if isExt || initNear[idx]! then
        ops := pushFixedOp ops (branchLen isJcc initNear[idx]!)
      else
        let some targetLbl := labelIdMap.get? sym
          | throw s!"undefined local label '{sym}'"
        let brIdx := branchTargets.size
        branchTargets := branchTargets.push targetLbl
        branchItemIdxs := branchItemIdxs.push idx
        ops := ops.push (.branch brIdx isJcc)
    | .relImmBranch isJcc _ _ =>
      allBranchItemIdxs := allBranchItemIdxs.push idx
      ops := pushFixedOp ops (branchLen isJcc initNear[idx]!)
    | .callSym .. | .callImm .. => ops := pushFixedOp ops 5
    | .ripInstr _ encLen .. => ops := pushFixedOp ops encLen
  let labelPcs := Array.replicate labelNames.size 0
  let branchPcs := Array.replicate branchTargets.size 0
  let brNear := Array.replicate branchTargets.size false
  let (finalBrNear, finalLabelPcs, codeEnd) ←
    relaxAux fuel ops branchTargets labelPcs branchPcs brNear
  let mut outNear := initNear
  for brIdx in [0:branchItemIdxs.size] do
    if finalBrNear[brIdx]! then
      outNear := outNear.set! branchItemIdxs[brIdx]! true
  let shortBranches := allBranchItemIdxs.map fun idx => !(outNear.getD idx true)
  let mut labelsMap : Std.HashMap String Nat := {}
  for lblIdx in [0:labelNames.size] do
    labelsMap := labelsMap.insert labelNames[lblIdx]! finalLabelPcs[lblIdx]!
  pure (outNear, shortBranches, labelsMap, codeEnd)

@[expose] public def lowerNonLabelItem (labelsMap : Std.HashMap String Nat)
    (curPc : Nat) (it : LowerAsmItem) (near : Bool) :
    Except String (List UInt8 × Option ElfReloc) := do
  match it with
  | .label _ => .error "internal error: unexpected label in lowerNonLabelItem"
  | .fixed bs => .ok (bs, none)
  | .relBranch isJcc cc sym isExt =>
    if isExt then
      let pkt ← resolveBranchPacket isJcc false cc 0
      let opOff := if isJcc then 2 else 1
      let r : ElfReloc := { offset := curPc + opOff, sym, kind := .x86_64Plt32, addend := -4 }
      .ok (encodePacket pkt, some r)
    else
      let some tpc := labelsMap.get? sym | .error s!"undefined local label '{sym}'"
      let len := branchLen isJcc near
      let delta : Int := (tpc : Int) - ((curPc + len : Nat) : Int)
      let pkt ← resolveBranchPacket isJcc (not near) cc delta
      .ok (encodePacket pkt, none)
  | .relImmBranch isJcc cc delta =>
    let pkt ← resolveBranchPacket isJcc (not near) cc delta
    .ok (encodePacket pkt, none)
  | .callSym sym isExt =>
    if isExt then
      let pkt : EncPacket :=
        { iclass := "CALL_NEAR", spine := .legacy false false none,
          opcodes := [0xE8], imm := .u32 0#32 }
      let r : ElfReloc := { offset := curPc + 1, sym, kind := .x86_64Plt32, addend := -4 }
      .ok (encodePacket pkt, some r)
    else
      let some tpc := labelsMap.get? sym | .error s!"undefined local call '{sym}'"
      let delta : Int := (tpc : Int) - ((curPc + 5 : Nat) : Int)
      let d32 ← checkSignedBits "call rel32" 32 delta
      let pkt : EncPacket :=
        { iclass := "CALL_NEAR", spine := .legacy false false none,
          opcodes := [0xE8], imm := .u32 d32 }
      .ok (encodePacket pkt, none)
  | .callImm delta =>
    let d32 ← checkSignedBits "call rel32" 32 delta
    let pkt : EncPacket :=
      { iclass := "CALL_NEAR", spine := .legacy false false none,
        opcodes := [0xE8], imm := .u32 d32 }
    .ok (encodePacket pkt, none)
  | .ripInstr ins _ ripTarget? isExt dummyPkt =>
    match isExt, ripTarget? with
    | true, some sym =>
      let bs := encodePacket dummyPkt
      let tlen := (encodeImm dummyPkt.imm).length
      if bs.length < 4 + tlen then
        .error "internal error: invalid RIP-relative encoding length"
      else
        let dispOff := bs.length - 4 - tlen
        if (bs.drop dispOff).take 4 != [0, 0, 0, 0] then
          .error "internal error: non-zero RIP relocation slot"
        else
          let addend : Int64 := Int64.ofInt (-((4 + tlen : Nat) : Int))
          let r : ElfReloc := { offset := curPc + dispOff, sym, kind := .x86_64Pc32, addend }
          .ok (bs, some r)
    | true, none => .error "internal error: external RIP-relative missing target"
    | false, _ =>
      let resRip : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
        match extractRelLabel? disp with
        | some sym =>
          match labelsMap.get? sym with
          | some tpc =>
            checkSignedBits "ripRel32" 32 ((tpc : Int) - ((curPc + len : Nat) : Int))
          | none => .error s!"undefined RIP-relative target '{sym}'"
        | none => do checkSignedBits "ripRel32" 32 (← evalConstInt disp)
      let pkt ← encodeNonBranchPacket resRip ins
      .ok (encodePacket pkt, none)

@[expose] public def lowerItemsAux
    (isLoopHdr isGlobal : String → Bool) (labelsMap : Std.HashMap String Nat)
    (codeEnd : Nat) (buf : ByteArray)
    (lblAcc : List ElfLabel) (relAcc : List ElfReloc) :
    List (LowerAsmItem × Bool) →
    Except String (ByteArray × List ElfLabel × List ElfReloc)
  | [] =>
    if buf.size == codeEnd then .ok (buf, lblAcc.reverse, relAcc.reverse)
    else .error "internal error: Pass 1 / Pass 2 code size mismatch"
  | (it, near) :: rest => do
    match it with
    | .label l =>
      let pad :=
        if isLoopHdr l then
          if LeanQbe.T.PrintAlignCommon.isLocalLabel l then alignPadLen buf.size
          else entryAlignPadLen buf.size
        else 0
      let nopBytes := encodeNop pad
      let buf' := pushBytes buf nopBytes
      let lbl : ElfLabel := {
        name := l, offset := buf'.size, isGlobal := isGlobal l,
        isLocalBlock := !isGlobal l && LeanQbe.T.PrintAlignCommon.isLocalLabel l
      }
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' (lbl :: lblAcc) relAcc rest
    | _ =>
      let (bs, rel?) ← lowerNonLabelItem labelsMap buf.size it near
      let buf' := pushBytes buf bs
      let relAcc' := match rel? with | some r => r :: relAcc | none => relAcc
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' lblAcc relAcc' rest

@[expose] public def collectLabelsFromDirs (isGlobal : String → Bool)
    (labelsMap : Std.HashMap String Nat) : List Directive → Except String (List ElfLabel)
  | [] => .ok []
  | .label l :: rest => do
    let some off := labelsMap.get? l | throw s!"internal error: missing label '{l}'"
    let tail ← collectLabelsFromDirs isGlobal labelsMap rest
    .ok ({
      name := l, offset := off, isGlobal := isGlobal l,
      isLocalBlock := !isGlobal l && LeanQbe.T.PrintAlignCommon.isLocalLabel l
    } :: tail)
  | _ :: rest => collectLabelsFromDirs isGlobal labelsMap rest

/-- Lower `dirs` with exported `.globl` names `globals` into an `ElfLoweredModule` via
`Amd64/AsmV2`. When `loopAlign = false` and no external relocations are needed, invokes
`Codec.assembleX64With` directly so the `.text` bytes are identical to `AsmV2/Sound`. -/
@[expose] public def lowerDirectives (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String ElfLoweredModule := do
  let definedLabels ← scanDefinedLabels dirs
  let globalSet ← buildGlobalSet globals definedLabels
  let loopHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Amd64.detectLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  let isExtSym : String → Bool := fun sym =>
    (!bindDefinedGlobalsLocally && globalSet.contains sym) || !definedLabels.contains sym
  let itemsList ← buildItemsAux isExtSym [] dirs
  let items := itemsList.toArray
  let initNear := items.map fun
    | .relBranch _ _ _ isExt => isExt
    | .relImmBranch _ _ delta => delta < -128 || delta > 127
    | _ => false
  let (isNear, shortBranches, labelsMap, codeEnd) ←
    relaxLoop (items.size + 2) loopAlign loopHdrs items initNear
  if isNear.size != itemsList.length then
    throw "internal error: branch mode array size mismatch"
  let isGlobal : String → Bool := fun l => globalSet.contains l
  let hasExt := itemsList.any LowerAsmItem.isExtReloc
  if !hasExt then
    let rc : RelaxChoices := { shortBranches, alignLoopHeaders := false }
    if !loopAlign then
      let blob ← assembleX64With rc dirs none
      let labels ← collectLabelsFromDirs isGlobal labelsMap dirs
      pure { bytes := blob.bytes, labels, relocs := [], globals, loopAlign := false }
    else
      let isLoopHdr : String → Bool :=
        fun l => !LeanQbe.T.PrintAlignCommon.isLocalLabel l || loopHdrs.contains l
      let dirsAligned ← insertAlignPads rc isLoopHdr 0 0 dirs
      let blob ← assembleX64With rc dirsAligned none
      let labels ← collectLabelsFromDirs isGlobal labelsMap dirs
      pure { bytes := blob.bytes, labels, relocs := [], globals, loopAlign := true }
  else
    let isLoopHdr : String → Bool :=
      fun l => loopAlign && (!LeanQbe.T.PrintAlignCommon.isLocalLabel l || loopHdrs.contains l)
    let (bytes, labels, relocs) ←
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd
        (ByteArray.emptyWithCapacity codeEnd) [] [] (itemsList.zip isNear.toList)
    pure { bytes, labels, relocs, globals, loopAlign }

/-- Convert a lowered x86-64 `ElfLoweredModule` into an `Elf64Input` specification. -/
@[expose] public def toElf64Input (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  mkElf64Input .x86_64 lm.bytes (if lm.loopAlign then 32 else 16)
    lm.bytes.size lm.labels lm.relocs [] exportSyms?

/-- Serialize a lowered x86-64 `ElfLoweredModule` into a relocatable ELF64 `.o` `ByteArray`. -/
public def emitElf64 (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  serializeElf64 (toElf64Input lm exportSyms?)

/-- Lower `dirs` with exported `.globl` symbols `globals` and emit an ELF64 `.o` object. -/
public def assembleDirectivesToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-! ## Constructive Soundness Theorems (`<= std3`) -/

private theorem lowerNonLabelItem_reloc_wf (labelsMap : Std.HashMap String Nat)
    (curPc : Nat) (it : LowerAsmItem) (near : Bool)
    (bs : List UInt8) (r : ElfReloc)
    (h : lowerNonLabelItem labelsMap curPc it near = .ok (bs, some r)) :
    curPc ≤ r.offset ∧ r.offset + 4 ≤ curPc + bs.length ∧
    (bs.drop (r.offset - curPc)).take 4 = [0, 0, 0, 0] := by
  unfold lowerNonLabelItem at h
  cases it with
  | label _ => simp at h
  | fixed _ => simp at h
  | relImmBranch _ _ _ =>
    simp only [bind, Except.bind] at h
    split at h <;> simp at h
  | callImm _ =>
    simp only [bind, Except.bind] at h
    split at h <;> simp at h
  | relBranch isJcc cc sym isExt =>
    cases isExt with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      split at h
      · split at h <;> simp at h
      · simp at h
    | true =>
      simp only [↓reduceIte, resolveBranchPacket, checkSignedBits, bind, Except.bind,
        pure, Except.pure] at h
      cases h with
      | refl =>
        cases isJcc <;>
          simp [encodePacket, encodeSpine, encodeImm, u32LE, Nat.add_sub_cancel_left]
  | callSym sym isExt =>
    cases isExt with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      split at h
      · split at h <;> simp at h
      · simp at h
    | true =>
      simp only [↓reduceIte] at h
      cases h
      simp [encodePacket, encodeSpine, encodeImm, u32LE, Nat.add_sub_cancel_left]
  | ripInstr ins encLen ripTarget? isExt dummyPkt =>
    cases isExt with
    | false =>
      simp only [bind, Except.bind] at h
      split at h <;> simp at h
    | true =>
      cases ripTarget? with
      | none => simp at h
      | some sym =>
        dsimp only at h
        split at h
        · contradiction
        · rename_i hge
          split at h
          · contradiction
          · rename_i heq
            simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            dsimp only
            have hbe : ((encodePacket dummyPkt).drop
                ((encodePacket dummyPkt).length - 4 -
                  (encodeImm dummyPkt.imm).length)).take 4 = [0, 0, 0, 0] := by
              simpa [beq_iff_eq] using heq
            refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
            · have hlt : 4 + (encodeImm dummyPkt.imm).length ≤
                  (encodePacket dummyPkt).length := by omega
              omega
            · simpa [Nat.add_sub_cancel_left] using hbe

private theorem lowerItemsAux_relocs_wf
    (isLoopHdr isGlobal : String → Bool) (labelsMap : Std.HashMap String Nat)
    (codeEnd : Nat) :
    ∀ (pairs : List (LowerAsmItem × Bool)) (buf : ByteArray)
      (lblAcc : List ElfLabel) (relAcc : List ElfReloc)
      (outBuf : ByteArray) (outLbls : List ElfLabel) (outRelocs : List ElfReloc),
      (∀ r ∈ relAcc, r.offset + 4 ≤ buf.size ∧
        (buf.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) →
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf lblAcc relAcc pairs =
        .ok (outBuf, outLbls, outRelocs) →
      (buf.size ≤ outBuf.size ∧
        (∃ tail, outBuf.data.toList = buf.data.toList ++ tail)) ∧
      (∀ r ∈ outRelocs, r.offset + 4 ≤ outBuf.size ∧
        (outBuf.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) := by
  intro pairs
  induction pairs with
  | nil =>
    intro buf lblAcc relAcc outBuf outLbls outRelocs hacc h
    simp only [lowerItemsAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨Nat.le_refl _, ⟨[], by simp⟩⟩, fun r hr => hacc r (List.mem_reverse.mp hr)⟩
    · contradiction
  | cons p rest ih =>
    intro buf lblAcc relAcc outBuf outLbls outRelocs hacc h
    rcases p with ⟨it, near⟩
    cases it with
    | label l =>
      simp only [lowerItemsAux] at h
      let pad := if isLoopHdr l then
        if LeanQbe.T.PrintAlignCommon.isLocalLabel l then alignPadLen buf.size
        else entryAlignPadLen buf.size else 0
      let nopBytes := encodeNop pad
      let buf' := pushBytes buf nopBytes
      have hsz' : buf'.size = buf.size + nopBytes.length := pushBytes_size buf nopBytes
      have hlist' : buf'.data.toList = buf.data.toList ++ nopBytes :=
        pushBytes_data_toList buf nopBytes
      have hlen_buf : buf.data.toList.length = buf.size := Array.length_toList
      have hacc' : ∀ r ∈ relAcc, r.offset + 4 ≤ buf'.size ∧
          (buf'.data.toList.drop r.offset).take 4 = [0, 0, 0, 0] := by
        intro r hr
        have ⟨hle, htk⟩ := hacc r hr
        refine ⟨by omega, ?_⟩
        rw [hlist', List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        exact htk
      have ⟨⟨hle_rest, tail, htail⟩, hrel⟩ :=
        ih buf' _ relAcc outBuf outLbls outRelocs hacc' h
      refine ⟨⟨by omega, ⟨nopBytes ++ tail, ?_⟩⟩, hrel⟩
      rw [htail, hlist', List.append_assoc]
    | _ =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        let buf' := pushBytes buf bs
        have hsz' : buf'.size = buf.size + bs.length := pushBytes_size buf bs
        have hlist' : buf'.data.toList = buf.data.toList ++ bs := pushBytes_data_toList buf bs
        have hlen_buf : buf.data.toList.length = buf.size := Array.length_toList
        have hacc' : ∀ r ∈ (match rel? with | some r => r :: relAcc | none => relAcc),
            r.offset + 4 ≤ buf'.size ∧
            (buf'.data.toList.drop r.offset).take 4 = [0, 0, 0, 0] := by
          intro r hr
          cases rel? with
          | none =>
            have ⟨hle, htk⟩ := hacc r hr
            refine ⟨by omega, ?_⟩
            rw [hlist', List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            exact htk
          | some r0 =>
            rcases List.mem_cons.mp hr with rfl | hr'
            · have ⟨hle0, hbound0, htk0⟩ := lowerNonLabelItem_reloc_wf _ _ _ _ _ _ hnl
              refine ⟨by omega, ?_⟩
              rw [hlist', List.drop_append]
              have hd : buf.data.toList.drop r.offset = [] :=
                List.drop_eq_nil_of_le (by omega)
              simp [hd, hlen_buf, htk0]
            · have ⟨hle, htk⟩ := hacc r hr'
              refine ⟨by omega, ?_⟩
              rw [hlist', List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by rw [List.length_drop]; omega)]
              exact htk
        have ⟨⟨hle_rest, tail, htail⟩, hrel⟩ := ih buf' _ _ outBuf outLbls outRelocs hacc' h
        refine ⟨⟨by omega, ⟨bs ++ tail, ?_⟩⟩, hrel⟩
        rw [htail, hlist', List.append_assoc]

private theorem lowerItemsAux_hasExt_nonempty
    (isLoopHdr isGlobal : String → Bool) (labelsMap : Std.HashMap String Nat)
    (codeEnd : Nat) :
    ∀ (pairs : List (LowerAsmItem × Bool)) (buf : ByteArray)
      (lblAcc : List ElfLabel) (relAcc : List ElfReloc)
      (outBuf : ByteArray) (outLbls : List ElfLabel) (outRelocs : List ElfReloc),
      (relAcc ≠ [] ∨ ∃ p ∈ pairs, p.1.isExtReloc = true) →
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf lblAcc relAcc pairs =
        .ok (outBuf, outLbls, outRelocs) →
      outRelocs ≠ [] := by
  intro pairs
  induction pairs with
  | nil =>
    intro buf lblAcc relAcc outBuf outLbls outRelocs hne h
    simp only [lowerItemsAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl⟩
      rcases hne with hne | ⟨_, hm, _⟩
      · intro hrev
        exact hne (List.reverse_eq_nil_iff.mp hrev)
      · cases hm
    · contradiction
  | cons p rest ih =>
    intro buf lblAcc relAcc outBuf outLbls outRelocs hne h
    rcases p with ⟨it, near⟩
    cases it with
    | label l =>
      simp only [lowerItemsAux] at h
      refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
      rcases hne with hne | ⟨q, hq, hqe⟩
      · exact Or.inl hne
      · rcases List.mem_cons.mp hq with rfl | hqr
        · simp [LowerAsmItem.isExtReloc] at hqe
        · exact Or.inr ⟨q, hqr, hqe⟩
    | fixed bs =>
      simp only [lowerItemsAux, lowerNonLabelItem, bind, Except.bind] at h
      refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
      rcases hne with hne | ⟨q, hq, hqe⟩
      · exact Or.inl hne
      · rcases List.mem_cons.mp hq with rfl | hqr
        · simp [LowerAsmItem.isExtReloc] at hqe
        · exact Or.inr ⟨q, hqr, hqe⟩
    | relImmBranch isJcc cc delta =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        have hnone : rel? = none := by
          unfold lowerNonLabelItem at hnl; simp only [bind, Except.bind] at hnl
          split at hnl <;> simp at hnl
          exact hnl.2.symm
        subst hnone
        refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
        rcases hne with hne | ⟨q, hq, hqe⟩
        · exact Or.inl hne
        · rcases List.mem_cons.mp hq with rfl | hqr
          · simp [LowerAsmItem.isExtReloc] at hqe
          · exact Or.inr ⟨q, hqr, hqe⟩
    | callImm delta =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        have hnone : rel? = none := by
          unfold lowerNonLabelItem at hnl; simp only [bind, Except.bind] at hnl
          split at hnl <;> simp at hnl
          exact hnl.2.symm
        subst hnone
        refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
        rcases hne with hne | ⟨q, hq, hqe⟩
        · exact Or.inl hne
        · rcases List.mem_cons.mp hq with rfl | hqr
          · simp [LowerAsmItem.isExtReloc] at hqe
          · exact Or.inr ⟨q, hqr, hqe⟩
    | relBranch isJcc cc sym isExt =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        cases rel? with
        | some r => exact ih _ _ (r :: relAcc) outBuf outLbls outRelocs (Or.inl (by simp)) h
        | none =>
          have his : isExt = false := by
            cases isExt with
            | false => rfl
            | true =>
              simp only [lowerNonLabelItem, ↓reduceIte, resolveBranchPacket, checkSignedBits,
                bind, Except.bind, pure, Except.pure] at hnl
              cases hnl
          refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
          rcases hne with hne | ⟨q, hq, hqe⟩
          · exact Or.inl hne
          · rcases List.mem_cons.mp hq with rfl | hqr
            · simp [LowerAsmItem.isExtReloc, his] at hqe
            · exact Or.inr ⟨q, hqr, hqe⟩
    | callSym sym isExt =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        cases rel? with
        | some r => exact ih _ _ (r :: relAcc) outBuf outLbls outRelocs (Or.inl (by simp)) h
        | none =>
          have his : isExt = false := by
            cases isExt with
            | false => rfl
            | true => simp [lowerNonLabelItem] at hnl
          refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
          rcases hne with hne | ⟨q, hq, hqe⟩
          · exact Or.inl hne
          · rcases List.mem_cons.mp hq with rfl | hqr
            · simp [LowerAsmItem.isExtReloc, his] at hqe
            · exact Or.inr ⟨q, hqr, hqe⟩
    | ripInstr ins encLen ripTarget? isExt dummyPkt =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        cases rel? with
        | some r => exact ih _ _ (r :: relAcc) outBuf outLbls outRelocs (Or.inl (by simp)) h
        | none =>
          have hnot : (LowerAsmItem.ripInstr ins encLen ripTarget? isExt dummyPkt).isExtReloc =
              false := by
            cases isExt with
            | false => cases ripTarget? <;> rfl
            | true =>
              cases ripTarget? with
              | none => rfl
              | some sym =>
                unfold lowerNonLabelItem at hnl; dsimp only at hnl
                split at hnl
                · contradiction
                · split at hnl
                  · contradiction
                  · simp only [Except.ok.injEq, Prod.mk.injEq] at hnl
                    cases hnl.2
          refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
          rcases hne with hne | ⟨q, hq, hqe⟩
          · exact Or.inl hne
          · rcases List.mem_cons.mp hq with rfl | hqr
            · simp [hqe] at hnot
            · exact Or.inr ⟨q, hqr, hqe⟩

private theorem hasExt_relocs_nonempty_absurd
    {isLoopHdr isGlobal : String → Bool} {labelsMap : Std.HashMap String Nat}
    {codeEnd : Nat} {itemsList : List LowerAsmItem} {isNear : Array Bool}
    {bytes : ByteArray} {lbls : List ElfLabel} {rels : List ElfReloc}
    (hExt : itemsList.any LowerAsmItem.isExtReloc = true)
    (hsz : ¬((isNear.size != itemsList.length) = true))
    (hl : lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd
      (ByteArray.emptyWithCapacity codeEnd) [] [] (itemsList.zip isNear.toList) =
      .ok (bytes, lbls, rels))
    (hno : rels = []) : False := by
  obtain ⟨it, hitMem, hitExt⟩ := List.any_eq_true.mp hExt
  have hlenEq : isNear.toList.length = itemsList.length := by
    have heqSz : isNear.size = itemsList.length := by
      simpa [bne_iff_ne] using Bool.eq_false_iff.mpr hsz
    simpa [Array.length_toList] using heqSz
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hitMem
  have hiZip : i < (itemsList.zip isNear.toList).length := by
    simp [List.length_zip, hi, hlenEq]
  have hpMem : (itemsList[i], isNear.toList[i]'(by omega)) ∈
      itemsList.zip isNear.toList := by
    have := List.getElem_mem hiZip
    simpa [List.getElem_zip] using this
  have hne := lowerItemsAux_hasExt_nonempty _ _ _ _ _ _ _ _ _ _ _
    (Or.inr ⟨_, hpMem, by simpa [hget] using hitExt⟩) hl
  exact hne hno

private theorem insertAlignPads_dirsNopPadded (rc : RelaxChoices) (isLoopHdr : String → Bool) :
    ∀ (pc brIdx : Nat) (dirs dirsAligned : List Directive),
      insertAlignPads rc isLoopHdr pc brIdx dirs = .ok dirsAligned →
      DirsNopPadded dirs dirsAligned
  | _, _, [], dirsAligned, h => by
    simp only [insertAlignPads, Except.ok.injEq] at h; subst h; exact .nil
  | pc, brIdx, .label l :: rest, dirsAligned, h => by
    simp only [insertAlignPads, bind, Except.bind] at h
    split at h; · contradiction
    rename_i tail htail
    simp only [Except.ok.injEq] at h; subst h
    exact .label l _ (fun k hk => splitNopPad_bounds _ k hk)
      (insertAlignPads_dirsNopPadded rc isLoopHdr _ brIdx rest tail htail)
  | pc, brIdx, .byteArray arr :: rest, dirsAligned, h => by
    simp only [insertAlignPads, bind, Except.bind] at h
    split at h; · contradiction
    split at h; · contradiction
    rename_i tail htail
    simp only [Except.ok.injEq] at h; subst h
    exact .cons _ (insertAlignPads_dirsNopPadded rc isLoopHdr _ _ rest tail htail)
  | pc, brIdx, .word n e :: rest, dirsAligned, h => by
    simp only [insertAlignPads, bind, Except.bind] at h
    split at h; · contradiction
    split at h; · contradiction
    rename_i tail htail
    simp only [Except.ok.injEq] at h; subst h
    exact .cons _ (insertAlignPads_dirsNopPadded rc isLoopHdr _ _ rest tail htail)
  | pc, brIdx, .instr ins :: rest, dirsAligned, h => by
    simp only [insertAlignPads, bind, Except.bind] at h
    split at h; · contradiction
    split at h; · contradiction
    rename_i tail htail
    simp only [Except.ok.injEq] at h; subst h
    exact .cons _ (insertAlignPads_dirsNopPadded rc isLoopHdr _ _ rest tail htail)

/-- General structural soundness of `lowerDirectives`: exposes the `Elf64Input` relocation
well-formedness (`offset + 4 ≤ text.size` and 4-byte zero placeholder slot in `.text`) and,
when `loopAlign = false` and `lm.relocs = []`, the exact `assembleX64With` witness. -/
public theorem lowerDirectives_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm) :
    (loopAlign = false → lm.relocs = [] →
      ∃ rc : RelaxChoices,
        assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes)) ∧
    lm.loopAlign = loopAlign ∧
    (∀ r ∈ lm.relocs, r.offset + 4 ≤ lm.bytes.size ∧
      (lm.bytes.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · contradiction
  split at h; · contradiction
  split at h; · contradiction
  rename_i itemsList _
  split at h; · contradiction
  rename_i rres _
  rcases rres with ⟨isNear, shortBranches, labelsMap, codeEnd⟩
  split at h; · contradiction
  rename_i hsz
  split at h
  · split at h
    · rename_i hnoAlign
      split at h; · contradiction
      rename_i blob ha
      split at h; · contradiction
      simp only [Except.ok.injEq] at h
      subst h
      have hloop : loopAlign = false := by
        cases loopAlign <;> simp at hnoAlign ⊢
      rcases assembleX64With_refines ha 0 with ⟨_, _, _, _, har, hdig, _, _⟩
      have heq : CodeBlob.mkChecked .x86_64 blob.bytes = blob :=
        CodeBlob.eq_of_parts (CodeBlob.verifyDigest_mkChecked .x86_64 blob.bytes)
          hdig har.symm rfl
      refine ⟨fun _ _ => ⟨{ shortBranches, alignLoopHeaders := false }, heq ▸ ha⟩,
        hloop.symm, fun _ hm => nomatch hm⟩
    · rename_i hAlign
      split at h; · contradiction
      split at h; · contradiction
      split at h; · contradiction
      simp only [Except.ok.injEq] at h
      subst h
      have hloop : loopAlign = true := by
        cases loopAlign <;> simp at hAlign ⊢
      exact ⟨fun hnf => by simp [hnf] at hloop, hloop.symm, fun _ hm => nomatch hm⟩
  · rename_i hfast
    split at h; · contradiction
    rename_i lres hl
    rcases lres with ⟨bytes, lbls, rels⟩
    simp only [Except.ok.injEq] at h
    subst h
    have hrel := (lowerItemsAux_relocs_wf _ _ _ _ _ _ [] [] _ _ _
      (fun _ hm => nomatch hm) hl).2
    refine ⟨fun _ hno => ?_, rfl, hrel⟩
    exfalso
    have hAny : itemsList.any LowerAsmItem.isExtReloc = true := by
      cases ha : itemsList.any LowerAsmItem.isExtReloc <;> simp [ha] at hfast ⊢
    exact hasExt_relocs_nonempty_absurd hAny hsz hl hno

/-- Closed-module (`loopAlign = false`, `lm.relocs = []`) soundness of `lowerDirectives`
grounded directly in `Amd64/AsmV2.Sound.assembleX64With_refines` (`XedKrakenDecodeRel`
over `292` verbatim Intel XED blocks). -/
public theorem lowerDirectives_closed_sound (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs false bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirs baseAddr
      let exe := Kraken.Layout.apply layout dirs
      (∃ hsmall : exe.sizeBefore dirs.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirs layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirs layout blob := by
  have hs := lowerDirectives_sound globals dirs false bindLocal lm h
  obtain ⟨rc, ha⟩ := hs.1 rfl hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · exact ⟨rc, ha, hu, hrefProg⟩
  · cases hne

/-- Closed-module (`loopAlign = true`, `lm.relocs = []`) soundness of `lowerDirectives`:
exposes `DirsNopPadded dirs dirsAligned` (Option-A `1..9`-byte `.nop` pads) and full
`CodeBlobRefinesProg XedKrakenDecodeRel` refinement for the loop-aligned `.text` bytes. -/
public theorem lowerDirectives_closed_sound_aligned (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs true bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded dirs dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := Kraken.Layout.apply layout dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · contradiction
  split at h; · contradiction
  split at h; · contradiction
  rename_i itemsList _
  split at h; · contradiction
  rename_i rres _
  rcases rres with ⟨isNear, shortBranches, labelsMap, codeEnd⟩
  split at h; · contradiction
  rename_i hsz
  split at h
  · split at h
    · rename_i hnoAlign; simp at hnoAlign
    · split at h; · contradiction
      rename_i dirsAligned hins
      split at h; · contradiction
      rename_i blob ha
      split at h; · contradiction
      simp only [Except.ok.injEq] at h
      subst h
      have hpad := insertAlignPads_dirsNopPadded _ _ _ _ _ _ hins
      have href := assembleX64With_refines ha baseAddr
      rcases href with ⟨effProg, k₀, hpl, _, har, hdig, hu, hrefProg⟩
      have heq : CodeBlob.mkChecked .x86_64 blob.bytes = blob :=
        CodeBlob.eq_of_parts (CodeBlob.verifyDigest_mkChecked .x86_64 blob.bytes)
          hdig har.symm rfl
      rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
      · exact ⟨{ shortBranches, alignLoopHeaders := false }, _, hpad, heq ▸ ha, hu,
          heq ▸ hrefProg⟩
      · cases hne
  · rename_i hfast
    split at h; · contradiction
    rename_i lres hl
    rcases lres with ⟨bytes, lbls, rels⟩
    simp only [Except.ok.injEq] at h
    subst h
    have hAny : itemsList.any LowerAsmItem.isExtReloc = true := by
      cases ha : itemsList.any LowerAsmItem.isExtReloc <;> simp [ha] at hfast ⊢
    exact False.elim (hasExt_relocs_nonempty_absurd hAny hsz hl hno)

/-- ELF64 input well-formedness for `toElf64Input lm exportSyms?`: targets `EM_X86_64`,
sets `.text` alignment (`32` when `loopAlign = true`, else `16`), and guarantees every
relocation lies strictly within `.text` over a 4-byte zero placeholder slot. -/
public theorem toElf64Input_wf (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (exportSyms? : Option (List String) := none) :
    let inp := toElf64Input lm exportSyms?
    inp.mach = .x86_64 ∧ inp.text = lm.bytes ∧
    inp.textAlign = (if loopAlign then 32 else 16) ∧
    (∀ r ∈ inp.relocs, r.offset + 4 ≤ inp.text.size ∧
      (inp.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) := by
  have hs := lowerDirectives_sound globals dirs loopAlign bindLocal lm h
  dsimp only [toElf64Input, mkElf64Input]
  exact ⟨rfl, rfl, by simp [hs.2.1], hs.2.2⟩

/-- Every defined symbol in `toElf64Input lm exportSyms?` is marked `STT_FUNC` (`isFunc = true`). -/
public theorem toElf64Input_syms_func (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) :
    ∀ s ∈ (toElf64Input lm exportSyms?).syms, s.isDefined = true → s.isFunc = true := by
  intro s hs hdef
  dsimp only [toElf64Input, mkElf64Input] at hs
  rcases List.mem_append.mp hs with hMem | hMem
  · clear hdef; dsimp only [collectDefinedSyms] at hMem
    suffices hAux : ∀ (isH : String → Bool) (ls : List ElfLabel),
        s ∈ computeDefinedSymsAux lm.bytes.size isH ls → s.isFunc = true from
      hAux _ _ hMem
    intro isH ls hM
    induction ls with
    | nil => cases hM
    | cons lbl rest ih =>
      simp only [computeDefinedSymsAux, List.mem_cons] at hM
      rcases hM with rfl | hR; · rfl
      · exact ih hR
  · exfalso
    suffices hAux : ∀ (seen : Std.HashSet String) (acc : List ElfSymDef)
        (rs : List ElfReloc), (∀ a ∈ acc, a.isDefined = false) →
        s ∈ collectExternSymsAux seen acc rs → s.isDefined = false by
      have hf := hAux _ _ _ (fun _ h0 => by cases h0) hMem
      rw [hdef] at hf; cases hf
    intro seen acc rs hacc hM
    induction rs generalizing seen acc with
    | nil => exact hacc s (List.mem_reverse.mp hM)
    | cons r rest ih =>
      simp only [collectExternSymsAux] at hM
      split at hM
      · exact ih seen acc hacc hM
      · exact ih _ _ (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · exact hacc a ha') hM

end LeanQbe.T.Amd64.AsmV2