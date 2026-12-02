module

public import LeanQbe.T.Amd64.Asm.Resolved
public import LeanQbe.T.Amd64.PrintATTAlign
public import LeanQbe.T.Asm.Elf64
import Kraken.X64.PrintATT
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# x86-64 M0 Binary Encoder, Monotone Branch Relaxer & ELF64 Object Builder

Implements:
1. `encodeResolved : ResolvedInstr → List UInt8` across all 46 reachable
   `Kraken.X64.Operation` constructors + 1..12-byte `.p2align 5,,12` NOPs (matching `llvm-mc`).
2. `resolveInstr` converting `Kraken.X64.Instr` to `ResolvedInstr`, normalizing `imm8`/`imm16`/
   `imm32`/`imm64`, `rbp`/`r13` zero-disp (`disp8 = 0`), `rsp`/`r12` SIB, base-less SIB, and
   8-bit `REX` (`spl`/`bpl`/`sil`/`dil`).
3. Monotone `short`->`near` branch relaxation (`jcc`/`jmp`), `.p2align 5,,12` multi-byte NOPs,
   and ELF64 `ET_REL` serialization with `R_X86_64_PLT32` relocations.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64.Asm

open LeanQbe.T.Asm

/-! ## 1. Low-Level Byte & ModR/M / SIB Encoders -/

@[inline] def u8 (v : BitVec 8) : UInt8 :=
  UInt8.ofNat v.toNat

def u16LE (v : BitVec 16) : List UInt8 :=
  let n := v.toNat
  [UInt8.ofNat (n &&& 0xff), UInt8.ofNat ((n >>> 8) &&& 0xff)]

def u32LE (v : BitVec 32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n &&& 0xff)
  , UInt8.ofNat ((n >>> 8) &&& 0xff)
  , UInt8.ofNat ((n >>> 16) &&& 0xff)
  , UInt8.ofNat ((n >>> 24) &&& 0xff) ]

def u64LE (v : BitVec 64) : List UInt8 :=
  let n := v.toNat
  u32LE (BitVec.ofNat 32 (n &&& 0xffffffff)) ++ u32LE (BitVec.ofNat 32 (n >>> 32))

def emitImmWidth (w : Width) (v : BitVec 32) : List UInt8 :=
  match w with
  | .W8 => [u8 (v.truncate 8)]
  | .W16 => u16LE (v.truncate 16)
  | .W32 | .W64 => u32LE v

@[inline] def mkModRM (mod : BitVec 2) (reg rm : BitVec 3) : UInt8 :=
  u8 (mod ++ reg ++ rm)

@[inline] def mkSIB (ss : BitVec 2) (idx base : BitVec 3) : UInt8 :=
  u8 (ss ++ idx ++ base)

def dispMod : ResolvedDisp → BitVec 2
  | .none => 0#2
  | .disp8 _ => 1#2
  | .disp32 _ => 2#2

def dispBytes : ResolvedDisp → List UInt8
  | .none => []
  | .disp8 d => [u8 d]
  | .disp32 d => u32LE d

def encodeMemAddr (reg3 : BitVec 3) : ResolvedMemAddr → List UInt8
  | .baseDisp base disp =>
    if base == .rsp || base == .r12 then
      [mkModRM (dispMod disp) reg3 4#3, mkSIB 0#2 4#3 4#3] ++ dispBytes disp
    else
      [mkModRM (dispMod disp) reg3 (regLo3 base)] ++ dispBytes disp
  | .sib base idx sc disp =>
    [mkModRM (dispMod disp) reg3 4#3,
     mkSIB (encScale sc) (regLo3 idx) (regLo3 base)] ++ dispBytes disp
  | .idxOnly idx sc disp32 =>
    [mkModRM 0#2 reg3 4#3, mkSIB (encScale sc) (regLo3 idx) 5#3] ++ u32LE disp32
  | .ripRel disp32 =>
    [mkModRM 0#2 reg3 5#3] ++ u32LE disp32

def encodeRm (reg3 : BitVec 3) : ResolvedRm → List UInt8
  | .reg r => [mkModRM 3#2 reg3 (regLo3 r)]
  | .mem a => encodeMemAddr reg3 a

/-! ## 2. Prefix, VEX3, NOP & Instruction Encoders -/

def has66 : ResolvedInstr → Bool
  | .adcCarry .adcx .. => true
  | .alu _ .W16 .. | .unary _ .W16 .. | .incDec _ .W16 .. | .shift _ .W16 ..
  | .doubleShift _ .W16 .. | .bitcnt _ .W16 .. | .mov .W16 .. | .movsx .W16 ..
  | .movzx .W16 .. | .cmovcc .W16 .. | .lea .W16 .. | .test .W16 ..
  | .imul2 .W16 .. => true
  | _ => false

def hasF3 : ResolvedInstr → Bool
  | .bitcnt .. | .adcCarry .adox .. => true
  | _ => false

def emitLegacyPrefixes (h66 hF3 : Bool) (rex? : Option UInt8) : List UInt8 :=
  (if h66 then [0x66] else []) ++
  (if hF3 then [0xF3] else []) ++
  (match rex? with | none => [] | some r => [r])

def encodeVex3 (rBit xBit bBit : Bool) (mmmmm : BitVec 5) (wBit : Bool)
    (vvvv : BitVec 4) (pp : BitVec 2) : List UInt8 :=
  let r' : BitVec 1 := if rBit then 0#1 else 1#1
  let x' : BitVec 1 := if xBit then 0#1 else 1#1
  let b' : BitVec 1 := if bBit then 0#1 else 1#1
  let w' : BitVec 1 := if wBit then 1#1 else 0#1
  let b1 := u8 (r' ++ x' ++ b' ++ mmmmm)
  let b2 := u8 (w' ++ (~~~vvvv) ++ 0#1 ++ pp)
  [0xC4, b1, b2]

def encodeNop : NopLen → List UInt8
  | .n1  => [0x90]
  | .n2  => [0x66, 0x90]
  | .n3  => [0x0f, 0x1f, 0x00]
  | .n4  => [0x0f, 0x1f, 0x40, 0x00]
  | .n5  => [0x0f, 0x1f, 0x44, 0x00, 0x00]
  | .n6  => [0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00]
  | .n7  => [0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00]
  | .n8  => [0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .n9  => [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .n10 => [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .n11 => [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .n12 => [0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .n13 =>
    [0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .n14 =>
    [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .n15 =>
    [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Encode the opcode + ModR/M + SIB + disp + imm body of a legacy `ResolvedInstr`. -/
def encodeLegacyBody : ResolvedInstr → List UInt8
  | .alu k w dst (.imm v) =>
    let grp := encAluKind k
    let base : Nat := grp.toNat * 8
    if w == .W8 then
      if dst == .reg .rax then [UInt8.ofNat (base + 4), u8 (v.truncate 8)]
      else [0x80] ++ encodeRm grp dst ++ [u8 (v.truncate 8)]
    else if fitsImm8 w v then
      [0x83] ++ encodeRm grp dst ++ [u8 (v.truncate 8)]
    else if dst == .reg .rax then
      [UInt8.ofNat (base + 5)] ++ emitImmWidth w v
    else
      [0x81] ++ encodeRm grp dst ++ emitImmWidth w v
  | .alu k w dst (.reg r) =>
    let base : Nat := (encAluKind k).toNat * 8
    let op := UInt8.ofNat (if w == .W8 then base else base + 1)
    [op] ++ encodeRm (regLo3 r) dst
  | .alu k w (.reg d) (.mem a) =>
    let base : Nat := (encAluKind k).toNat * 8
    let op := UInt8.ofNat (if w == .W8 then base + 2 else base + 3)
    [op] ++ encodeMemAddr (regLo3 d) a
  | .alu .. => []
  | .unary k w dst =>
    let op : UInt8 := if w == .W8 then 0xF6 else 0xF7
    [op] ++ encodeRm (encUnaryKind k) dst
  | .incDec k w dst =>
    let op : UInt8 := if w == .W8 then 0xFE else 0xFF
    [op] ++ encodeRm (encIncDecKind k) dst
  | .shift k w dst .cl =>
    let op : UInt8 := if w == .W8 then 0xD2 else 0xD3
    [op] ++ encodeRm (encShiftKind k) dst
  | .shift k w dst (.imm8 c) =>
    if c == 1#8 then
      let op : UInt8 := if w == .W8 then 0xD0 else 0xD1
      [op] ++ encodeRm (encShiftKind k) dst
    else
      let op : UInt8 := if w == .W8 then 0xC0 else 0xC1
      [op] ++ encodeRm (encShiftKind k) dst ++ [u8 c]
  | .doubleShift k _ dst src .cl =>
    let op2 : UInt8 := match k with | .shld => 0xA5 | .shrd => 0xAD
    [0x0F, op2] ++ encodeRm (regLo3 src) dst
  | .doubleShift k _ dst src (.imm8 c) =>
    let op2 : UInt8 := match k with | .shld => 0xA4 | .shrd => 0xAC
    [0x0F, op2] ++ encodeRm (regLo3 src) dst ++ [u8 c]
  | .bitcnt k _ dst src =>
    let op2 : UInt8 := match k with | .popcnt => 0xB8 | .tzcnt => 0xBC | .lzcnt => 0xBD
    [0x0F, op2] ++ encodeRm (regLo3 dst) src
  | .adcCarry _ _ dst src =>
    [0x0F, 0x38, 0xF6] ++ encodeRm (regLo3 dst) src
  | .mov w dst (.imm v) =>
    match dst with
    | .reg r =>
      if w == .W64 then [0xC7] ++ encodeRm 0#3 (.reg r) ++ u32LE v
      else
        let op := UInt8.ofNat ((if w == .W8 then 0xB0 else 0xB8) + (regLo3 r).toNat)
        [op] ++ emitImmWidth w v
    | .mem a =>
      let op : UInt8 := if w == .W8 then 0xC6 else 0xC7
      [op] ++ encodeMemAddr 0#3 a ++ emitImmWidth w v
  | .mov w dst (.reg r) =>
    let op : UInt8 := if w == .W8 then 0x88 else 0x89
    [op] ++ encodeRm (regLo3 r) dst
  | .mov w (.reg d) (.mem a) =>
    let op : UInt8 := if w == .W8 then 0x8A else 0x8B
    [op] ++ encodeMemAddr (regLo3 d) a
  | .mov .. => []
  | .movAbs dst imm =>
    [UInt8.ofNat (0xB8 + (regLo3 dst).toNat)] ++ u64LE imm
  | .movsx _ wSrc dst src =>
    match wSrc with
    | .W8 => [0x0F, 0xBE] ++ encodeRm (regLo3 dst) src
    | .W16 => [0x0F, 0xBF] ++ encodeRm (regLo3 dst) src
    | .W32 | .W64 => [0x63] ++ encodeRm (regLo3 dst) src
  | .movzx _ wSrc dst src =>
    let op2 : UInt8 := match wSrc with | .W8 => 0xB6 | _ => 0xB7
    [0x0F, op2] ++ encodeRm (regLo3 dst) src
  | .setcc cc dst =>
    [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)] ++ encodeRm 0#3 dst
  | .cmovcc _ cc dst src =>
    [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)] ++ encodeRm (regLo3 dst) src
  | .lea _ dst src =>
    [0x8D] ++ encodeMemAddr (regLo3 dst) src
  | .test w a (.imm v) =>
    if a == .reg .rax then
      [if w == .W8 then 0xA8 else 0xA9] ++ emitImmWidth w v
    else
      [if w == .W8 then 0xF6 else 0xF7] ++ encodeRm 0#3 a ++ emitImmWidth w v
  | .test w a (.reg r) =>
    [if w == .W8 then 0x84 else 0x85] ++ encodeRm (regLo3 r) a
  | .test .. => []
  | .imul2 w dst (.imm v) =>
    if fitsImm8 w v then
      [0x6B] ++ encodeRm (regLo3 dst) (.reg dst) ++ [u8 (v.truncate 8)]
    else
      [0x69] ++ encodeRm (regLo3 dst) (.reg dst) ++ emitImmWidth w v
  | .imul2 _ dst (.reg r) => [0x0F, 0xAF] ++ encodeRm (regLo3 dst) (.reg r)
  | .imul2 _ dst (.mem a) => [0x0F, 0xAF] ++ encodeMemAddr (regLo3 dst) a
  | .bswap _ dst => [0x0F, UInt8.ofNat (0xC8 + (regLo3 dst).toNat)]
  | .jcc8 cc rel => [UInt8.ofNat (0x70 + (encCond cc).toNat), u8 rel]
  | .jcc32 cc rel => [0x0F, UInt8.ofNat (0x80 + (encCond cc).toNat)] ++ u32LE rel
  | .jmp8 rel => [0xEB, u8 rel]
  | .jmp32 rel => [0xE9] ++ u32LE rel
  | .jmpInd target => [0xFF] ++ encodeRm 4#3 target
  | .call32 rel => [0xE8] ++ u32LE rel
  | .callInd target => [0xFF] ++ encodeRm 2#3 target
  | .push r => [UInt8.ofNat (0x50 + (regLo3 r).toNat)]
  | .pop r => [UInt8.ofNat (0x58 + (regLo3 r).toNat)]
  | .ret => [0xC3]
  | _ => []

/-- Encode any `ResolvedInstr` to its exact x86-64 machine byte sequence. -/
def encodeResolved : ResolvedInstr → List UInt8
  | .nop len => encodeNop len
  | .bmi2Shift k w dst src1 src2 =>
    let (xBit, bBit) := rmRexXB src1
    let pp : BitVec 2 := match k with | .shlx => 1#2 | .sarx => 2#2 | .shrx => 3#2
    encodeVex3 (regHi1 dst) xBit bBit 2#5 (w == .W64) (encReg64 src2) pp ++
      [0xF7] ++ encodeRm (regLo3 dst) src1
  | .rorx w dst src imm =>
    let (xBit, bBit) := rmRexXB src
    encodeVex3 (regHi1 dst) xBit bBit 3#5 (w == .W64) 0#4 3#2 ++
      [0xF0] ++ encodeRm (regLo3 dst) src ++ [u8 imm]
  | .mulx w hi lo src =>
    let (xBit, bBit) := rmRexXB src
    encodeVex3 (regHi1 hi) xBit bBit 2#5 (w == .W64) (encReg64 lo) 3#2 ++
      [0xF6] ++ encodeRm (regLo3 hi) src
  | i =>
    emitLegacyPrefixes (has66 i) (hasF3 i) (expectedRex? i) ++ encodeLegacyBody i

/-! ## 3. `Kraken.X64.Instr` -> `ResolvedInstr` Normalization & Checking -/

def evalConstInt : ConstExpr → Except String Int
  | .int64 i => .ok i.toInt
  | .add a b => do .ok ((← evalConstInt a) + (← evalConstInt b))
  | .sub a b => do .ok ((← evalConstInt a) - (← evalConstInt b))
  | _ => .error "expected constant integer expression"

def checkSignedBits (name : String) (bits : Nat) (val : Int) : Except String (BitVec bits) :=
  let lo : Int := -(Int.ofNat (1 <<< (bits - 1)))
  let hi : Int := Int.ofNat ((1 <<< (bits - 1)) - 1)
  if val < lo || val > hi then
    .error s!"{name}: signed offset {val} out of {bits}-bit range [{lo}, {hi}]"
  else
    .ok (BitVec.ofInt bits val)

def resolveReg64 {w : Width} : Reg w → Except String Reg64
  | .low r _ => .ok r
  | _ => .error "high 8-bit registers (%ah/%bh/%ch/%dh) not supported in M0"

def resolveDisp (base : Reg64) (disp : ConstExpr) : Except String ResolvedDisp := do
  let v ← evalConstInt disp
  let d32 ← checkSignedBits "disp32" 32 v
  if d32 == 0#32 then
    if base == .rbp || base == .r13 then .ok (.disp8 0#8)
    else .ok .none
  else if -128 <= v && v <= 127 then
    .ok (.disp8 (BitVec.ofInt 8 v))
  else
    .ok (.disp32 d32)

def resolveMemAddr (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (insLenForRip : Nat) (a : AddrExpr) : Except String ResolvedMemAddr := do
  match a.base, a.idx with
  | none, none => .error "pure absolute memory address [disp] not supported in M0"
  | some .rip, some _ => .error "RIP-relative address cannot have index"
  | some .rip, none => .ok (.ripRel (← resolveRip insLenForRip a.disp))
  | some (.reg rb), none => .ok (.baseDisp rb (← resolveDisp rb a.disp))
  | some (.reg rb), some ⟨ri, sc⟩ =>
    if ri == .rsp then .error "%rsp cannot be a SIB index"
    .ok (.sib rb ri sc (← resolveDisp rb a.disp))
  | none, some ⟨ri, sc⟩ =>
    if ri == .rsp then .error "%rsp cannot be a SIB index"
    let v ← evalConstInt a.disp
    .ok (.idxOnly ri sc (← checkSignedBits "idxOnly disp32" 32 v))

def resolveRm (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (insLenForRip : Nat) {w : Width} : RegOrMem w → Except String ResolvedRm
  | .reg r => do .ok (.reg (← resolveReg64 r))
  | .mem a => do .ok (.mem (← resolveMemAddr resolveRip insLenForRip a))

def resolveImmVal (w : Width) (c : ConstExpr) : Except String (BitVec 32) := do
  let v ← evalConstInt c
  let bv64 := BitVec.ofInt 64 v
  match w with
  | .W8 => .ok ((bv64.setWidth 8).setWidth 32)
  | .W16 => .ok ((bv64.setWidth 16).setWidth 32)
  | .W32 => .ok (bv64.setWidth 32)
  | .W64 =>
    if fitsImm32 bv64 then .ok (bv64.setWidth 32)
    else .error s!"64-bit immediate {v} does not fit in signed 32-bit"

def resolveOpd (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (insLenForRip : Nat) (w : Width) : Operand w → Except String ResolvedOperand
  | .regOrMem rm => do
    match ← resolveRm resolveRip insLenForRip rm with
    | .reg r => .ok (.reg r)
    | .mem a => .ok (.mem a)
  | .imm c => do .ok (.imm (← resolveImmVal w c))

def resolveImm8Const (name : String) (c : ConstExpr) : Except String (BitVec 8) := do
  let v ← evalConstInt c
  if v < 0 || v >= 256 then
    .error s!"{name}: imm8 {v} out of range [0, 255]"
  .ok (BitVec.ofNat 8 v.toNat)

def resolveShiftCount : ShiftCountExpr → Except String ResolvedShiftCount
  | .cl => .ok .cl
  | .imm8 c => do .ok (.imm8 (← resolveImm8Const "shift count" c))

def resolveAlu (k : AluKind) (w : Width) (dst : Dst w) (src : Operand w)
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32)) :
    Except String ResolvedInstr := do
  -- Estimate RIP instruction length by trying dummy 0#32 first.
  let d0 ← resolveRm (fun _ _ => .ok 0#32) 0 dst
  let s0 ← resolveOpd (fun _ _ => .ok 0#32) 0 w src
  if d0.isMem && s0.isMem then
    throw "ALU instruction cannot have two memory operands"
  let estLen := (encodeResolved (.alu k w d0 s0)).length
  let d ← resolveRm resolveRip estLen dst
  let s ← resolveOpd resolveRip estLen w src
  .ok (.alu k w d s)

def resolveRmOp (mk : ResolvedRm → ResolvedInstr) {w : Width} (rm : RegOrMem w)
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32)) :
    Except String ResolvedInstr := do
  let r0 ← resolveRm (fun _ _ => .ok 0#32) 0 rm
  let estLen := (encodeResolved (mk r0)).length
  let r ← resolveRm resolveRip estLen rm
  .ok (mk r)

def resolveRegRmOp (mk : Reg64 → ResolvedRm → ResolvedInstr) {w1 w2 : Width}
    (dst : Reg w1) (src : RegOrMem w2)
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32)) :
    Except String ResolvedInstr := do
  let rd ← resolveReg64 dst
  let s0 ← resolveRm (fun _ _ => .ok 0#32) 0 src
  let estLen := (encodeResolved (mk rd s0)).length
  let s ← resolveRm resolveRip estLen src
  .ok (mk rd s)

/-- Resolve a `Kraken.X64.Instr` (except `.jcc`/`.jmp`/`.call` label branches) into
`ResolvedInstr`. -/
def resolveNonBranchInstr (resolveRip : Nat → ConstExpr → Except String (BitVec 32)) :
    Instr → Except String ResolvedInstr
  | .regular .W64 w op =>
    match op with
    | .add d s => resolveAlu .add w d s resolveRip
    | .or  d s => resolveAlu .or  w d s resolveRip
    | .adc d s => resolveAlu .adc w d s resolveRip
    | .sbb d s => resolveAlu .sbb w d s resolveRip
    | .and d s => resolveAlu .and w d s resolveRip
    | .sub d s => resolveAlu .sub w d s resolveRip
    | .xor d s => resolveAlu .xor w d s resolveRip
    | .cmp a b => resolveAlu .cmp w a b resolveRip
    | .not d => resolveRmOp (.unary .not w) d resolveRip
    | .neg d => resolveRmOp (.unary .neg w) d resolveRip
    | .mul d => resolveRmOp (.unary .mul w) d resolveRip
    | .imul1 d => resolveRmOp (.unary .imul1 w) d resolveRip
    | .div d => resolveRmOp (.unary .div w) d resolveRip
    | .idiv d => resolveRmOp (.unary .idiv w) d resolveRip
    | .inc d => resolveRmOp (.incDec .inc w) d resolveRip
    | .dec d => resolveRmOp (.incDec .dec w) d resolveRip
    | .rol d c => do
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .shift .rol w rm cnt) d resolveRip
    | .ror d c => do
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .shift .ror w rm cnt) d resolveRip
    | .shl d c => do
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .shift .shl w rm cnt) d resolveRip
    | .shr d c => do
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .shift .shr w rm cnt) d resolveRip
    | .sar d c => do
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .shift .sar w rm cnt) d resolveRip
    | .shld d s c => do
      if w == .W8 then throw "shld does not support W8"
      let rs ← resolveReg64 s
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .doubleShift .shld w rm rs cnt) d resolveRip
    | .shrd d s c => do
      if w == .W8 then throw "shrd does not support W8"
      let rs ← resolveReg64 s
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .doubleShift .shrd w rm rs cnt) d resolveRip
    | .shlx d s1 s2 => do
      if w != .W32 && w != .W64 then throw "shlx requires W32/W64"
      let rd ← resolveReg64 d; let r2 ← resolveReg64 s2
      resolveRmOp (fun rm => .bmi2Shift .shlx w rd rm r2) s1 resolveRip
    | .sarx d s1 s2 => do
      if w != .W32 && w != .W64 then throw "sarx requires W32/W64"
      let rd ← resolveReg64 d; let r2 ← resolveReg64 s2
      resolveRmOp (fun rm => .bmi2Shift .sarx w rd rm r2) s1 resolveRip
    | .shrx d s1 s2 => do
      if w != .W32 && w != .W64 then throw "shrx requires W32/W64"
      let rd ← resolveReg64 d; let r2 ← resolveReg64 s2
      resolveRmOp (fun rm => .bmi2Shift .shrx w rd rm r2) s1 resolveRip
    | .popcnt d s => do
      if w == .W8 then throw "popcnt does not support W8"
      resolveRegRmOp (.bitcnt .popcnt w) d s resolveRip
    | .tzcnt d s => do
      if w == .W8 then throw "tzcnt does not support W8"
      resolveRegRmOp (.bitcnt .tzcnt w) d s resolveRip
    | .lzcnt d s => do
      if w == .W8 then throw "lzcnt does not support W8"
      resolveRegRmOp (.bitcnt .lzcnt w) d s resolveRip
    | .adcx d s => do
      if w != .W32 && w != .W64 then throw "adcx requires W32/W64"
      resolveRegRmOp (.adcCarry .adcx w) d s resolveRip
    | .adox d s => do
      if w != .W32 && w != .W64 then throw "adox requires W32/W64"
      resolveRegRmOp (.adcCarry .adox w) d s resolveRip
    | .mov d (.imm c) => do
      let v ← evalConstInt c
      let bv64 := BitVec.ofInt 64 v
      match d with
      | .reg rd =>
        let r ← resolveReg64 rd
        if w == .W64 && !fitsImm32 bv64 then .ok (.movAbs r bv64)
        else .ok (.mov w (.reg r) (.imm (← resolveImmVal w c)))
      | .mem a =>
        let imm32 ← resolveImmVal w c
        let a0 ← resolveMemAddr (fun _ _ => .ok 0#32) 0 a
        let estLen := (encodeResolved (.mov w (.mem a0) (.imm imm32))).length
        let a' ← resolveMemAddr resolveRip estLen a
        .ok (.mov w (.mem a') (.imm imm32))
    | .mov d s => do
      let d0 ← resolveRm (fun _ _ => .ok 0#32) 0 d
      let s0 ← resolveOpd (fun _ _ => .ok 0#32) 0 w s
      if d0.isMem && s0.isMem then throw "mov cannot have two memory operands"
      let estLen := (encodeResolved (.mov w d0 s0)).length
      let d' ← resolveRm resolveRip estLen d
      let s' ← resolveOpd resolveRip estLen w s
      .ok (.mov w d' s')
    | .movsx (w' := wSrc) d s => do
      let rd ← match d with | .reg r => resolveReg64 r | .mem _ => throw "movsx dst must be reg"
      let ok := (wSrc == .W8 && w != .W8) ||
        (wSrc == .W16 && (w == .W32 || w == .W64)) || (wSrc == .W32 && w == .W64)
      if !ok then throw "invalid movsx width pair"
      let s0 ← resolveRm (fun _ _ => .ok 0#32) 0 s
      let estLen := (encodeResolved (.movsx w wSrc rd s0)).length
      let s' ← resolveRm resolveRip estLen s
      .ok (.movsx w wSrc rd s')
    | .movzx (w' := wSrc) d s => do
      let rd ← match d with | .reg r => resolveReg64 r | .mem _ => throw "movzx dst must be reg"
      let ok := (wSrc == .W8 && w != .W8) || (wSrc == .W16 && (w == .W32 || w == .W64))
      if !ok then throw "invalid movzx width pair"
      let s0 ← resolveRm (fun _ _ => .ok 0#32) 0 s
      let estLen := (encodeResolved (.movzx w wSrc rd s0)).length
      let s' ← resolveRm resolveRip estLen s
      .ok (.movzx w wSrc rd s')
    | .setcc cc d => do
      if w != .W8 then throw "setcc requires W8"
      resolveRmOp (.setcc cc) d resolveRip
    | .cmovcc cc d s => do
      if w == .W8 then throw "cmovcc does not support W8"
      resolveRegRmOp (.cmovcc w cc) d s resolveRip
    | .lea d a => do
      if w == .W8 then throw "lea does not support W8"
      let rd ← resolveReg64 d
      let a0 ← resolveMemAddr (fun _ _ => .ok 0#32) 0 a
      let estLen := (encodeResolved (.lea w rd a0)).length
      let a' ← resolveMemAddr resolveRip estLen a
      .ok (.lea w rd a')
    | .test a b => do
      let a0 ← resolveRm (fun _ _ => .ok 0#32) 0 a
      let b0 ← resolveOpd (fun _ _ => .ok 0#32) 0 w b
      if b0.isMem then throw "test second operand cannot be memory"
      let estLen := (encodeResolved (.test w a0 b0)).length
      let a' ← resolveRm resolveRip estLen a
      let b' ← resolveOpd resolveRip estLen w b
      .ok (.test w a' b')
    | .imul none (.reg d) s => do
      if w == .W8 then throw "2-op imul does not support W8"
      let rd ← resolveReg64 d
      let s0 ← resolveOpd (fun _ _ => .ok 0#32) 0 w s
      let estLen := (encodeResolved (.imul2 w rd s0)).length
      let s' ← resolveOpd resolveRip estLen w s
      .ok (.imul2 w rd s')
    | .imul .. => throw "only 2-op reg-dst imul supported in M0"
    | .bswap d => do
      if w != .W32 && w != .W64 then throw "bswap requires W32/W64"
      .ok (.bswap w (← resolveReg64 d))
    | .rorx d s c => do
      if w != .W32 && w != .W64 then throw "rorx requires W32/W64"
      let rd ← resolveReg64 d
      let imm ← resolveImm8Const "rorx" c
      resolveRmOp (fun rm => .rorx w rd rm imm) s resolveRip
    | .mulx hi lo s => do
      if w != .W32 && w != .W64 then throw "mulx requires W32/W64"
      let rhi ← resolveReg64 hi; let rlo ← resolveReg64 lo
      resolveRmOp (fun rm => .mulx w rhi rlo rm) s resolveRip
    | .jmp (.reg r) => do .ok (.jmpInd (.reg (← resolveReg64 r)))
    | .jmp (.mem a) => resolveRmOp .jmpInd (RegOrMem.mem a : RegOrMem .W64) resolveRip
    | .call (.reg r) => do .ok (.callInd (.reg (← resolveReg64 r)))
    | .call (.mem a) => resolveRmOp .callInd (RegOrMem.mem a : RegOrMem .W64) resolveRip
    | .push (.regOrMem (.reg r)) => do
      if w != .W64 then throw "push requires W64"
      .ok (.push (← resolveReg64 r))
    | .pop (.reg r) => do
      if w != .W64 then throw "pop requires W64"
      .ok (.pop (← resolveReg64 r))
    | .ret => .ok .ret
    | .nop len =>
      match NopLen.ofNat? len with
      | some nl => .ok (.nop nl)
      | none => .error s!"nop length {len} not in 1..15"
    | _ => .error s!"unsupported Kraken.X64 operation in M0: {Kraken.X64.ATT.operation .W64 op}"
  | ins => .error s!"unsupported Kraken.X64 instruction in M0: {Kraken.X64.ATT.instr ins}"

/-! ## 4. Monotone Branch Relaxation, `.p2align 5,,12` NOPs & ELF64 Builder -/

/-- Assembled `.text` machine code, symbol definitions, and `.rela.text` relocations. -/
structure AsmObject where
  text : ByteArray
  textAlign : Nat
  syms : List ElfSymDef
  relocs : List ElfReloc
  deriving Repr, Inhabited

inductive AsmItem where
  | label (name : String)
  | fixed (bytes : List UInt8)
  | relBranch (isJcc : Bool) (cc : CondCode) (sym : String) (isExternal : Bool)
  | relImmBranch (isJcc : Bool) (cc : CondCode) (delta : Int)
  | callSym (sym : String) (isExternal : Bool)
  | callImm (delta : Int)
  | ripInstr (ins : Instr)
  deriving Inhabited

def extractRelLabel? : ConstExpr → Option String
  | .label l => some l
  | .sub (.label l) .after_current_instruction => some l
  | _ => none

def branchLen (isJcc isNear : Bool) : Nat :=
  if isNear then (if isJcc then 6 else 5) else 2

def alignPadLen (pc : Nat) : Nat :=
  let rem := pc % 32
  if rem == 0 then 0
  else
    let pad := 32 - rem
    if pad <= 12 then pad else 0

/-- Byte count (`0..15`) required to align `pc` to a 16-byte boundary (`.p2align 4`). -/
def entryAlignPadLen (pc : Nat) : Nat :=
  let rem := pc % 16
  if rem == 0 then 0 else 16 - rem

def isRipAddr (a : AddrExpr) : Bool :=
  a.base == some .rip

def isRipRm {w : Width} : RegOrMem w → Bool
  | .mem a => isRipAddr a
  | .reg _ => false

def isRipOpd {w : Width} : Operand w → Bool
  | .regOrMem rm => isRipRm rm
  | .imm _ => false

def isRipMemInstr : Instr → Bool
  | .regular .W64 _ op =>
    match op with
    | .add d s | .or d s | .adc d s | .sbb d s | .and d s | .sub d s | .xor d s | .cmp d s
    | .mov d s => isRipRm d || isRipOpd s
    | .test a b => isRipRm a || isRipOpd b
    | .imul none (.reg _) s => isRipOpd s
    | .not d | .neg d | .mul d | .imul1 d | .div d | .idiv d | .inc d | .dec d
    | .rol d _ | .ror d _ | .shl d _ | .shr d _ | .sar d _ | .shld d _ _ | .shrd d _ _
    | .shlx _ d _ | .sarx _ d _ | .shrx _ d _ | .popcnt _ d | .tzcnt _ d | .lzcnt _ d
    | .adcx _ d | .adox _ d | .setcc _ d | .cmovcc _ _ d | .rorx _ d _ | .mulx _ _ d =>
      isRipRm d
    | .movsx _ d | .movzx _ d => isRipRm d
    | .lea _ a => isRipAddr a
    | .jmp (.mem a) | .call (.mem a) => isRipAddr a
    | _ => false
  | _ => false

/-- Assemble a `List Kraken.X64.Directive` into an `AsmObject` using monotone `short`->`near`
branch relaxation, `.p2align 5,,12` loop-header padding, and `R_X86_64_PLT32` relocations. -/
def assembleProgram (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String AsmObject := do
  let globalSet : Std.HashSet String := globals.foldl (fun s g => s.insert g) {}
  let loopHdrs : Std.HashSet String :=
    if loopAlign then (LeanQbe.T.Amd64.detectLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}

  -- Pre-scan defined labels so we know internal vs external/global targets.
  let mut definedLabels : Std.HashSet String := {}
  for d in dirs do
    match d with
    | .label l =>
      if definedLabels.contains l then throw s!"duplicate label '{l}'"
      definedLabels := definedLabels.insert l
    | _ => pure ()

  let dummyRip : Nat → ConstExpr → Except String (BitVec 32) := fun _ _ => .ok 0#32
  let mut items : Array AsmItem := #[]
  for d in dirs do
    match d with
    | .label l => items := items.push (.label l)
    | .byteArray bs => items := items.push (.fixed bs.toList)
    | .word n e =>
      let v ← evalConstInt e
      let bv := BitVec.ofInt (n * 8) v
      let mut out : List UInt8 := []
      for k in [0:n] do
        out := out ++ [UInt8.ofNat ((bv.toNat >>> (8 * k)) &&& 0xff)]
      items := items.push (.fixed out)
    | .instr ins =>
      match ins with
      | .regular .W64 .W64 (.jcc cc l) =>
        let isExt := globalSet.contains l || !definedLabels.contains l
        items := items.push (.relBranch true cc l isExt)
      | .regular .W64 .W64 (.jmp (.rel c)) =>
        match extractRelLabel? c with
        | some l =>
          let isExt := globalSet.contains l || !definedLabels.contains l
          items := items.push (.relBranch false .o l isExt)
        | none =>
          items := items.push (.relImmBranch false .o (← evalConstInt c))
      | .regular .W64 .W64 (.call (.rel c)) =>
        match extractRelLabel? c with
        | some l =>
          let isExt := globalSet.contains l || !definedLabels.contains l
          items := items.push (.callSym l isExt)
        | none =>
          items := items.push (.callImm (← evalConstInt c))
      | _ =>
        if isRipMemInstr ins then
          items := items.push (.ripInstr ins)
        else
          let ri ← resolveNonBranchInstr dummyRip ins
          items := items.push (.fixed (encodeResolved ri))

  -- Initialize branch-mode array (`true` = near, `false` = short).
  let mut isNear : Array Bool := Array.replicate items.size false
  for idx in [0:items.size] do
    match items[idx]! with
    | .relBranch _ _ _ isExt => if isExt then isNear := isNear.set! idx true
    | .relImmBranch _ _ delta =>
      if delta < -128 || delta > 127 then isNear := isNear.set! idx true
    | _ => pure ()

  -- Monotone short->near relaxation loop.
  let mut labels : Std.HashMap String Nat := {}
  let mut itemPcs : Array Nat := Array.replicate items.size 0
  let mut changed := true
  while changed do
    changed := false
    labels := {}
    let mut pc : Nat := 0
    for idx in [0:items.size] do
      let it := items[idx]!
      match it with
      | .label l =>
        if loopAlign then
          let pad :=
            if LeanQbe.T.PrintAlignCommon.isLocalLabel l then
              if loopHdrs.contains l then alignPadLen pc else 0
            else entryAlignPadLen pc
          pc := pc + pad
        labels := labels.insert l pc
        itemPcs := itemPcs.set! idx pc
      | .fixed bs =>
        itemPcs := itemPcs.set! idx pc
        pc := pc + bs.length
      | .relBranch isJcc _ _ _ =>
        itemPcs := itemPcs.set! idx pc
        pc := pc + branchLen isJcc isNear[idx]!
      | .relImmBranch isJcc _ _ =>
        itemPcs := itemPcs.set! idx pc
        pc := pc + branchLen isJcc isNear[idx]!
      | .callSym .. | .callImm .. =>
        itemPcs := itemPcs.set! idx pc
        pc := pc + 5
      | .ripInstr ins =>
        itemPcs := itemPcs.set! idx pc
        let ri ← resolveNonBranchInstr dummyRip ins
        pc := pc + (encodeResolved ri).length

    for idx in [0:items.size] do
      match items[idx]! with
      | .relBranch _ _ sym false =>
        if !isNear[idx]! then
          let insPc := itemPcs[idx]!
          let some targetPc := labels.get? sym | throw s!"undefined local label '{sym}'"
          let delta : Int := (targetPc : Int) - ((insPc + 2 : Nat) : Int)
          if delta < -128 || delta > 127 then
            isNear := isNear.set! idx true
            changed := true
      | _ => pure ()

  -- Final emission pass.
  let mut text := ByteArray.empty
  let mut relocs : Array ElfReloc := #[]
  for idx in [0:items.size] do
    let insPc := text.size
    match items[idx]! with
    | .label l =>
      if loopAlign then
        let pad :=
          if LeanQbe.T.PrintAlignCommon.isLocalLabel l then
            if loopHdrs.contains l then alignPadLen insPc else 0
          else entryAlignPadLen insPc
        match NopLen.ofNat? pad with
        | some nl =>
          for b in encodeNop nl do text := text.push b
        | none => pure ()
    | .fixed bs =>
      for b in bs do text := text.push b
    | .relBranch isJcc cc sym isExt =>
      let near := isNear[idx]!
      if isExt then
        let opOff := if isJcc then 2 else 1
        relocs := relocs.push { offset := insPc + opOff, sym, kind := .x86_64Plt32, addend := -4 }
        let ri := if isJcc then ResolvedInstr.jcc32 cc 0#32 else ResolvedInstr.jmp32 0#32
        for b in encodeResolved ri do text := text.push b
      else
        let some targetPc := labels.get? sym | throw s!"undefined local label '{sym}'"
        let len := branchLen isJcc near
        let delta : Int := (targetPc : Int) - ((insPc + len : Nat) : Int)
        let ri ←
          if near then
            let d32 ← checkSignedBits "near branch" 32 delta
            pure (if isJcc then ResolvedInstr.jcc32 cc d32 else ResolvedInstr.jmp32 d32)
          else
            let d8 ← checkSignedBits "short branch" 8 delta
            pure (if isJcc then ResolvedInstr.jcc8 cc d8 else ResolvedInstr.jmp8 d8)
        for b in encodeResolved ri do text := text.push b
    | .relImmBranch isJcc cc delta =>
      let near := isNear[idx]!
      let ri ←
        if near then
          let d32 ← checkSignedBits "near branch" 32 delta
          pure (if isJcc then ResolvedInstr.jcc32 cc d32 else ResolvedInstr.jmp32 d32)
        else
          let d8 ← checkSignedBits "short branch" 8 delta
          pure (if isJcc then ResolvedInstr.jcc8 cc d8 else ResolvedInstr.jmp8 d8)
      for b in encodeResolved ri do text := text.push b
    | .callSym sym isExt =>
      if isExt then
        relocs := relocs.push { offset := insPc + 1, sym, kind := .x86_64Plt32, addend := -4 }
        for b in encodeResolved (.call32 0#32) do text := text.push b
      else
        let some targetPc := labels.get? sym | throw s!"undefined local call '{sym}'"
        let delta : Int := (targetPc : Int) - ((insPc + 5 : Nat) : Int)
        let d32 ← checkSignedBits "call rel32" 32 delta
        for b in encodeResolved (.call32 d32) do text := text.push b
    | .callImm delta =>
      let d32 ← checkSignedBits "call rel32" 32 delta
      for b in encodeResolved (.call32 d32) do text := text.push b
    | .ripInstr ins =>
      let resRip : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
        match extractRelLabel? disp with
        | some sym =>
          if globalSet.contains sym || !definedLabels.contains sym then
            .error s!"global/external RIP-relative target '{sym}' requires R_X86_64_PC32"
          else
            match labels.get? sym with
            | some targetPc =>
              checkSignedBits "ripRel32" 32 ((targetPc : Int) - ((insPc + len : Nat) : Int))
            | none => .error s!"undefined RIP-relative target '{sym}'"
        | none => do
          checkSignedBits "ripRel32" 32 (← evalConstInt disp)
      let ri ← resolveNonBranchInstr resRip ins
      for b in encodeResolved ri do text := text.push b

  let mut syms : Array ElfSymDef := #[]
  for g in globals do
    match labels.get? g with
    | some off =>
      syms := syms.push { name := g, textOff := off, isGlobal := true, isDefined := true }
    | none => throw s!"global symbol '{g}' not defined in directives"

  let textAlign := if loopAlign then 32 else 16
  pure { text, textAlign, syms := syms.toList, relocs := relocs.toList }

/-- Assemble `dirs` directly into an ELF64 `ET_REL` x86-64 object `ByteArray`. -/
def assembleToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String ByteArray := do
  let obj ← assembleProgram globals dirs loopAlign
  serializeElf64 {
    mach := .x86_64
    text := obj.text
    textAlign := obj.textAlign
    syms := obj.syms
    relocs := obj.relocs
  }

end LeanQbe.T.Amd64.Asm