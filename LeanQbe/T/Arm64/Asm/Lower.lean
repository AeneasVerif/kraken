module

public import LeanQbe.T.Arm64.Asm.Encode
public import LeanQbe.T.Arm64.PrintAlign
public import LeanQbe.T.Asm.Elf64
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# AArch64 M1 Program Lowering (`Lower`)

Lowers AArch64 assembly directives (`List Kraken.AArch64.Directive`) or named function modules
(`List (String × List Directive)` / `List (String × List Kraken.AArch64.Instr)`) into a
structured `LoweredModule` containing:
1. Resolved 32-bit instruction stream (`LoweredInsn` wrapping `ResolvedInstr`) with `.p2align 4`
   loop-header NOP padding, internal `STB_LOCAL` branch resolution (`imm26`/`imm19`/`imm14`),
   and external/global `STB_GLOBAL` `R_AARCH64_CALL26` / `R_AARCH64_JUMP26` relocations.
2. Deduplicated, 8-byte aligned inline literal pools for `LDR`/`LDRSW` `.lit (.pool ...)`.
3. Pure `ByteArray` serialization (`emitText`) ready for ELF64 emission (`EmitElf`) and
   constructive soundness proofs (`LowerSound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Asm

open Kraken.AArch64
open LeanQbe.T.Asm

/-- A single lowered 4-byte AArch64 instruction slot in `.text`. -/
public structure LoweredInsn where
  offset : Nat
  resolved : ResolvedInstr
  isAlignNop : Bool := false
  reloc? : Option ElfReloc := none
  poolSlot? : Option Nat := none
  deriving Repr, BEq

/-- A defined label or function symbol recorded during Pass 1 layout. -/
public structure LoweredLabel where
  name : String
  offset : Nat
  isGlobal : Bool
  isLocalBlock : Bool
  deriving Repr, BEq, DecidableEq

/-- Complete lowered AArch64 module ready for serialization and ELF64 object emission. -/
public structure LoweredModule where
  insns : List LoweredInsn
  codeEnd : Nat
  poolStart : Nat
  needPadWord : Bool
  poolEntries : List UInt64
  labels : List LoweredLabel
  globals : List String
  deriving Repr, BEq

/-- All `.rela.text` relocations emitted by `lm`, in instruction offset order. -/
@[expose] public def LoweredModule.relocs (lm : LoweredModule) : List ElfReloc :=
  lm.insns.filterMap (·.reloc?)

/-- Lower one `Kraken.AArch64.Instr` at byte offset `curPc` into a `LoweredInsn`.
Global and external `B`/`BL` targets emit zero-displacement instructions with relocations;
internal targets and literal-pool loads resolve their PC-relative word offsets directly. -/
@[expose] public def lowerOneInsn
    (isGlobalOrExt : String → Bool)
    (resolveLabel : String → Except String Int)
    (lookupPool : UInt64 → Option Nat)
    (poolVals : Array UInt64)
    (poolStart curPc : Nat)
    (ins : Instr) : Except String LoweredInsn := do
  match ins with
  | ⟨_, .B (.label sym)⟩ =>
    if sym.isEmpty then
      throw "B: empty branch target symbol"
    if isGlobalOrExt sym then
      let r : ElfReloc := { offset := curPc, sym, kind := .aarch64Jump26, addend := 0 }
      .ok { offset := curPc, resolved := .b 0#26, reloc? := some r }
    else
      let ri ← resolveInstr resolveLabel (fun _ => .error "unexpected pool expr") ins
      .ok { offset := curPc, resolved := ri }
  | ⟨_, .BL (.label sym)⟩ =>
    if sym.isEmpty then
      throw "BL: empty call target symbol"
    if isGlobalOrExt sym then
      let r : ElfReloc := { offset := curPc, sym, kind := .aarch64Call26, addend := 0 }
      .ok { offset := curPc, resolved := .bl 0#26, reloc? := some r }
    else
      let ri ← resolveInstr resolveLabel (fun _ => .error "unexpected pool expr") ins
      .ok { offset := curPc, resolved := ri }
  | _ =>
    match isPoolLoad ins with
    | some expr =>
      let v ← evalConstInt expr
      let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
      match lookupPool u with
      | none => .error "internal error: missing literal pool entry"
      | some slot =>
        if h : slot < poolVals.size then
          if poolVals[slot] == u then
            let targetPc := poolStart + slot * 8
            let delta : Int := (targetPc : Int) - (curPc : Int)
            let resPool : ConstExpr → Except String Int := fun _ => .ok delta
            let ri ← resolveInstr resolveLabel resPool ins
            .ok { offset := curPc, resolved := ri, poolSlot? := some slot }
          else
            .error "internal error: literal pool value mismatch"
        else
          .error "internal error: literal pool slot out of bounds"
    | none =>
      let ri ← resolveInstr resolveLabel (fun _ => .error "unexpected pool expr") ins
      .ok { offset := curPc, resolved := ri }

/-- Construct `count` consecutive 4-byte alignment `NOP` slots starting at `curPc`. -/
@[expose] public def mkAlignNops (curPc count : Nat) : List LoweredInsn :=
  match count with
  | 0 => []
  | k + 1 =>
    { offset := curPc, resolved := .nop, isAlignNop := true } ::
      mkAlignNops (curPc + 4) k

/-- Pass 2 tail-recursive directive lowering into `LoweredInsn` slots. -/
@[expose] public def lowerDirsAux
    (isLoopHdr : String → Bool)
    (isGlobalOrExt : String → Bool)
    (resolveLabelAt : Nat → String → Except String Int)
    (lookupPool : UInt64 → Option Nat)
    (poolVals : Array UInt64)
    (poolStart codeEnd curPc : Nat)
    (acc : List LoweredInsn) :
    List Directive → Except String (List LoweredInsn)
  | [] =>
    if curPc == codeEnd then .ok acc.reverse
    else .error "internal error: Pass 1 / Pass 2 code size mismatch"
  | d :: rest => do
    match d with
    | .label l =>
      let rem := curPc % 16
      if isLoopHdr l && rem != 0 then
        let nNops := (16 - rem) / 4
        let nops := mkAlignNops curPc nNops
        lowerDirsAux isLoopHdr isGlobalOrExt resolveLabelAt lookupPool poolVals
          poolStart codeEnd (curPc + 4 * nNops) (nops.reverse ++ acc) rest
      else
        lowerDirsAux isLoopHdr isGlobalOrExt resolveLabelAt lookupPool poolVals
          poolStart codeEnd curPc acc rest
    | .instr ins =>
      let li ← lowerOneInsn isGlobalOrExt (resolveLabelAt curPc) lookupPool poolVals
        poolStart curPc ins
      lowerDirsAux isLoopHdr isGlobalOrExt resolveLabelAt lookupPool poolVals
        poolStart codeEnd (curPc + 4) (li :: acc) rest
    | .byteArray _ =>
      .error "Lower: .byteArray directive is not supported in AArch64 code stream"
    | .word _ _ =>
      .error "Lower: .word directive is not supported in AArch64 code stream"

public structure Pass1State where
  pc : Nat := 0
  labelsMap : Std.HashMap String Nat := {}
  labelsRev : List (String × Nat) := []
  poolMap : Std.HashMap UInt64 Nat := {}
  poolVals : Array UInt64 := #[]

@[expose] public def runPass1 (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (dirs : List Directive) : Except String Pass1State := do
  let mut st : Pass1State := {}
  for d in dirs do
    match d with
    | .label l =>
      if l.isEmpty then
        throw "Lower: empty label name"
      if st.labelsMap.contains l then
        throw s!"duplicate label '{l}'"
      let pc' :=
        if loopAlign && loopHdrs.contains l then
          let rem := st.pc % 16
          if rem != 0 then st.pc + (16 - rem) else st.pc
        else
          st.pc
      st := {
        st with
        pc := pc'
        labelsMap := st.labelsMap.insert l pc'
        labelsRev := (l, pc') :: st.labelsRev
      }
    | .instr ins =>
      if let some expr := isPoolLoad ins then
        let v ← evalConstInt expr
        let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
        if !st.poolMap.contains u then
          let idx := st.poolVals.size
          st := {
            st with
            poolMap := st.poolMap.insert u idx
            poolVals := st.poolVals.push u
          }
      st := { st with pc := st.pc + 4 }
    | .byteArray _ =>
      throw "Lower: .byteArray directive is not supported in AArch64 code stream"
    | .word _ _ =>
      throw "Lower: .word directive is not supported in AArch64 code stream"
  pure st

@[expose] public def buildGlobalSet (globals : List String)
    (labelsMap : Std.HashMap String Nat) : Except String (Std.HashSet String) := do
  let mut gset : Std.HashSet String := {}
  for g in globals do
    if g.isEmpty then
      throw "Lower: empty global symbol name"
    if gset.contains g then
      throw s!"Lower: duplicate global symbol '{g}'"
    if !labelsMap.contains g then
      throw s!"global symbol '{g}' not defined in directives"
    gset := gset.insert g
  pure gset

/-- Lower `dirs : List Kraken.AArch64.Directive` with exported `.globl` names `globals`
into a `LoweredModule`. When `loopAlign = true`, backward-branch loop headers are padded
with `.p2align 4` `NOP` words. When `bindDefinedGlobalsLocally = true`, intra-module `B`/`BL`
calls/jumps to defined globals resolve directly to PC-relative offsets with zero relocations. -/
@[expose] public def lowerDirectives (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String LoweredModule := do
  let loopHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Arm64.detectLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  let st ← runPass1 loopAlign loopHdrs dirs
  let globalSet ← buildGlobalSet globals st.labelsMap
  let codeEnd := st.pc
  let hasPool := !st.poolVals.isEmpty
  let needPadWord := hasPool && (codeEnd % 8 != 0)
  let poolStart := if needPadWord then codeEnd + 4 else codeEnd
  let isLoopHdr : String → Bool := fun l => loopAlign && loopHdrs.contains l
  let isGlobalOrExt : String → Bool := fun sym =>
    (!bindDefinedGlobalsLocally && globalSet.contains sym) || !st.labelsMap.contains sym
  let resolveLabelAt : Nat → String → Except String Int := fun insPc sym =>
    match st.labelsMap.get? sym with
    | some targetPc => .ok ((targetPc : Int) - (insPc : Int))
    | none => .error s!"undefined local branch target '{sym}'"
  let insns ← lowerDirsAux isLoopHdr isGlobalOrExt resolveLabelAt
    (st.poolMap.get? ·) st.poolVals poolStart codeEnd 0 [] dirs
  if insns.length * 4 != codeEnd then
    throw "internal error: lowered instruction count mismatch"
  let labels := st.labelsRev.reverse.map fun (nm, off) =>
    { name := nm
      offset := off
      isGlobal := globalSet.contains nm
      isLocalBlock := !globalSet.contains nm &&
        LeanQbe.T.PrintAlignCommon.isLocalLabel nm }
  pure {
    insns
    codeEnd
    poolStart
    needPadWord
    poolEntries := st.poolVals.toList
    labels
    globals
  }

/-- Lower a single named AArch64 function (`name`, `dirs`) into a `LoweredModule`. -/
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

/-- Lower a module of named AArch64 functions (`List (String × List Directive)`) into a
single `LoweredModule`. -/
@[expose] public def lowerDirModule (fns : List (String × List Directive))
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String LoweredModule :=
  let (globals, dirs) := flattenDirModule fns
  lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally

/-- Lower a module of named AArch64 instruction lists (`List (String × List Instr)`)
into a `LoweredModule`. -/
@[expose] public def lowerInstrModule (fns : List (String × List Instr))
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String LoweredModule :=
  lowerDirModule (fns.map fun (nm, is) => (nm, is.map Kraken.Directive.instr))
    loopAlign bindDefinedGlobalsLocally

/-- Append little-endian encoded 32-bit machine words for `insns` onto `buf`. -/
@[expose] public def emitInsns (insns : List LoweredInsn)
    (buf : ByteArray := ByteArray.empty) : ByteArray :=
  match insns with
  | [] => buf
  | li :: rest => emitInsns rest (pushU32LE buf (encodeResolved li.resolved))

/-- Append little-endian 64-bit literal pool entries onto `buf`. -/
@[expose] public def emitPool (vals : List UInt64) (buf : ByteArray) : ByteArray :=
  match vals with
  | [] => buf
  | v :: rest => emitPool rest (pushU64LE buf v)

/-- Serialize the complete `.text` section bytes of `lm` (instructions, optional 4-byte
alignment pad word, and deduplicated 8-byte aligned literal pool). -/
@[expose] public def emitText (lm : LoweredModule) : ByteArray :=
  let codeBuf := emitInsns lm.insns ByteArray.empty
  let padBuf := if lm.needPadWord then pushU32LE codeBuf 0#32 else codeBuf
  emitPool lm.poolEntries padBuf

end LeanQbe.T.Arm64.Asm
