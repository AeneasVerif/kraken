module

public import LeanQbe.T.Arm64.Asm.Resolved
public import LeanQbe.T.Arm64.PrintAlign
public import LeanQbe.T.Asm.Elf64
import Kraken.AArch64.Print
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# AArch64 M0 Binary Encoder, Literal Pool Emitter & ELF64 Object Builder

Implements:
1. `encodeResolved : ResolvedInstr → BitVec 32` across all 8 disjoint ARMv8-A classes
   (covering all 68 codegen-reachable plus 3 frame/align `Kraken.AArch64.Operation` ctors).
2. `resolveInstr` converting `Kraken.AArch64.Instr` to `ResolvedInstr`, normalizing all
   5 hardware/AST traps (`TBZ`/`TBNZ` `W32`/`W64`, `LDRB`/`STRB`/`LDRSB` `#0` `S=1`,
   `AND_i`/`ORR_i`/`EOR_i .W32` `u32` masks, `ADD_e`/`_s` dispatch, `SP`/`XZR`).
3. Two-pass `assembleProgram` / `assembleToElf64` emitting `.p2align 4` loop-header NOPs,
   8-byte aligned deduplicated `Literal.pool` constants, `$x`/`$d` mapping symbols, and
   `R_AARCH64_CALL26` / `R_AARCH64_JUMP26` relocations for `.globl`/extern targets.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64.Asm

open LeanQbe.T.Asm

/-! ## 1. Per-Class 32-Bit Word Encoders -/

def encodeAddSubImm (op s : BitVec 1) (w : RegWidth) (rd rn : BitVec 5)
    (imm12 : BitVec 12) (sh : ImmShift) : BitVec 32 :=
  encWidth w ++ op ++ s ++ 0b100010#6 ++ encImmShift sh ++ imm12 ++ rn ++ rd

def encodeLogicalImmWord (opc : BitVec 2) (w : RegWidth) (rd rn : BitVec 5)
    (imm : BitVec 64) : BitVec 32 :=
  let (n, immr, imms) := (encodeLogicalImm w imm).getD (0#1, 0#6, 0#6)
  encWidth w ++ opc ++ 0b100100#6 ++ n ++ immr ++ imms ++ rn ++ rd

def encodeMovWide (opc : BitVec 2) (w : RegWidth) (rd : BitVec 5)
    (imm16 : BitVec 16) (sh : MovShift w) : BitVec 32 :=
  encWidth w ++ opc ++ 0b100101#6 ++ encMovShift sh ++ imm16 ++ rd

def encodeBitfield (opc : BitVec 2) (w : RegWidth) (rd rn : BitVec 5)
    (immr imms : BitVec 6) : BitVec 32 :=
  let sf := encWidth w
  sf ++ opc ++ 0b100110#6 ++ sf ++ immr ++ imms ++ rn ++ rd

def encodeExtr (w : RegWidth) (rd rn rm : BitVec 5) (lsb : BitVec 6) : BitVec 32 :=
  let sf := encWidth w
  sf ++ 0b00100111#8 ++ sf ++ 0#1 ++ rm ++ lsb ++ rn ++ rd

def encodeUncondBranch (op : BitVec 1) (imm26 : BitVec 26) : BitVec 32 :=
  op ++ 0b00101#5 ++ imm26

def encodeCondBranch (cc : CondCode) (imm19 : BitVec 19) : BitVec 32 :=
  0b01010100#8 ++ imm19 ++ 0#1 ++ encCond cc

def encodeCmpBranch (op : BitVec 1) (w : RegWidth) (rt : BitVec 5)
    (imm19 : BitVec 19) : BitVec 32 :=
  encWidth w ++ 0b011010#6 ++ op ++ imm19 ++ rt

def encodeTestBranch (op : BitVec 1) (bit : BitVec 6) (rt : BitVec 5)
    (imm14 : BitVec 14) : BitVec 32 :=
  let b5 : BitVec 1 := bit.extractLsb' 5 1
  let b40 : BitVec 5 := bit.extractLsb' 0 5
  b5 ++ 0b011011#6 ++ op ++ b40 ++ imm14 ++ rt

def encodeRegBranch (opc : BitVec 4) (rn : BitVec 5) : BitVec 32 :=
  0b1101011#7 ++ opc ++ 0b11111000000#11 ++ rn ++ 0b00000#5

def encodeLdrLit (opc : BitVec 2) (imm19 : BitVec 19) (rt : BitVec 5) : BitVec 32 :=
  opc ++ 0b011000#6 ++ imm19 ++ rt

def encodePairMem (opc : BitVec 2) (l : BitVec 1) (imm7 : BitVec 7)
    (rt2 rn rt1 : BitVec 5) : BitVec 32 :=
  opc ++ 0b1010010#7 ++ l ++ imm7 ++ rt2 ++ rn ++ rt1

def encodeUimmMem (size opc : BitVec 2) (imm12 : BitVec 12)
    (rn rt : BitVec 5) : BitVec 32 :=
  size ++ 0b111001#6 ++ opc ++ imm12 ++ rn ++ rt

def encodeRegMem (size opc : BitVec 2) (scale : Nat) (rm : BitVec 5)
    (ext : MemExtend) (rn rt : BitVec 5) : BitVec 32 :=
  size ++ 0b111000#6 ++ opc ++ 1#1 ++ rm ++
    encMemExtendType ext.type ++ encMemExtendS scale ext.amount ++ 0b10#2 ++ rn ++ rt

def encodeMemAddr (size opc : BitVec 2) (scale : Nat) (rt : BitVec 5)
    (addr : ResolvedMemAddr) : BitVec 32 :=
  let rn := encRegOrSp addr.base
  match addr.off with
  | .uimm12 imm12 => encodeUimmMem size opc imm12 rn rt
  | .reg rm ext => encodeRegMem size opc scale (encXRegOrZr rm) ext rn rt

def encodeAddSubExt (op s : BitVec 1) (w : RegWidth) (rd rn rm : BitVec 5)
    (ext : Extend) : BitVec 32 :=
  encWidth w ++ op ++ s ++ 0b01011001#8 ++ rm ++
    encExtendType ext.type ++ encExtendAmount ext.amount ++ rn ++ rd

def encodeAddSubSh (op s : BitVec 1) (w : RegWidth) (rd rn rm : BitVec 5)
    (sh : ShiftType) (amt : BitVec 6) : BitVec 32 :=
  encWidth w ++ op ++ s ++ 0b01011#5 ++ encShiftType sh ++ 0#1 ++ rm ++ amt ++ rn ++ rd

def encodeLogicalSh (opc : BitVec 2) (n : BitVec 1) (w : RegWidth) (rd rn rm : BitVec 5)
    (sh : ShiftType) (amt : BitVec 6) : BitVec 32 :=
  encWidth w ++ opc ++ 0b01010#5 ++ encShiftType sh ++ n ++ rm ++ amt ++ rn ++ rd

def encodeCarry (op : BitVec 1) (w : RegWidth) (rd rn rm : BitVec 5) : BitVec 32 :=
  encWidth w ++ op ++ 0b111010000#9 ++ rm ++ 0b000000#6 ++ rn ++ rd

def encodeCcmpReg (w : RegWidth) (rn rm : BitVec 5) (nzcv : BitVec 4)
    (cc : CondCode) : BitVec 32 :=
  encWidth w ++ 0b1111010010#10 ++ rm ++ encCond cc ++ 0b00#2 ++ rn ++ 0#1 ++ nzcv

def encodeCcmpImm (op : BitVec 1) (w : RegWidth) (rn : BitVec 5) (imm5 : BitVec 5)
    (nzcv : BitVec 4) (cc : CondCode) : BitVec 32 :=
  encWidth w ++ op ++ 0b111010010#9 ++ imm5 ++ encCond cc ++ 0b10#2 ++ rn ++ 0#1 ++ nzcv

def encodeCondSel (op o2 : BitVec 1) (w : RegWidth) (rd rn rm : BitVec 5)
    (cc : CondCode) : BitVec 32 :=
  encWidth w ++ op ++ 0b011010100#9 ++ rm ++ encCond cc ++ 0#1 ++ o2 ++ rn ++ rd

def encodeDp2 (opcode : BitVec 6) (w : RegWidth) (rd rn rm : BitVec 5) : BitVec 32 :=
  encWidth w ++ 0b0011010110#10 ++ rm ++ opcode ++ rn ++ rd

def encodeDp1 (opcode : BitVec 6) (w : RegWidth) (rd rn : BitVec 5) : BitVec 32 :=
  encWidth w ++ 0b101101011000000#15 ++ opcode ++ rn ++ rd

def encodeDp3 (sf : BitVec 1) (op31 : BitVec 3) (o0 : BitVec 1)
    (rd rn rm ra : BitVec 5) : BitVec 32 :=
  sf ++ 0b0011011#7 ++ op31 ++ rm ++ o0 ++ ra ++ rn ++ rd

/-- Encode any `ResolvedInstr` into its 32-bit little-endian AArch64 machine word. -/
def encodeResolved : ResolvedInstr → BitVec 32
  -- Class 1
  | .addImm w rd rn imm12 sh =>
    encodeAddSubImm 0#1 0#1 w (encRegOrSp rd) (encRegOrSp rn) imm12 sh
  | .addsImm w rd rn imm12 sh =>
    encodeAddSubImm 0#1 1#1 w (encRegOrZr rd) (encRegOrSp rn) imm12 sh
  | .subImm w rd rn imm12 sh =>
    encodeAddSubImm 1#1 0#1 w (encRegOrSp rd) (encRegOrSp rn) imm12 sh
  | .subsImm w rd rn imm12 sh =>
    encodeAddSubImm 1#1 1#1 w (encRegOrZr rd) (encRegOrSp rn) imm12 sh
  | .andImm w rd rn imm => encodeLogicalImmWord 0#2 w (encRegOrSp rd) (encRegOrZr rn) imm
  | .orrImm w rd rn imm => encodeLogicalImmWord 1#2 w (encRegOrSp rd) (encRegOrZr rn) imm
  | .eorImm w rd rn imm => encodeLogicalImmWord 2#2 w (encRegOrSp rd) (encRegOrZr rn) imm
  | .andsImm w rd rn imm => encodeLogicalImmWord 3#2 w (encRegOrZr rd) (encRegOrZr rn) imm
  | .movn w rd imm16 sh => encodeMovWide 0#2 w (encRegOrZr rd) imm16 sh
  | .movz w rd imm16 sh => encodeMovWide 2#2 w (encRegOrZr rd) imm16 sh
  | .movk w rd imm16 sh => encodeMovWide 3#2 w (encRegOrZr rd) imm16 sh
  | .sbfm w rd rn immr imms => encodeBitfield 0#2 w (encRegOrZr rd) (encRegOrZr rn) immr imms
  | .ubfm w rd rn immr imms => encodeBitfield 2#2 w (encRegOrZr rd) (encRegOrZr rn) immr imms
  | .extr w rd rn rm lsb => encodeExtr w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) lsb
  -- Class 2
  | .b imm26 => encodeUncondBranch 0#1 imm26
  | .bl imm26 => encodeUncondBranch 1#1 imm26
  | .bCond cc imm19 => encodeCondBranch cc imm19
  | .cbz w rt imm19 => encodeCmpBranch 0#1 w (encRegOrZr rt) imm19
  | .cbnz w rt imm19 => encodeCmpBranch 1#1 w (encRegOrZr rt) imm19
  | .tbz _ rt bit imm14 => encodeTestBranch 0#1 bit (encRegOrZr rt) imm14
  | .tbnz _ rt bit imm14 => encodeTestBranch 1#1 bit (encRegOrZr rt) imm14
  | .br rn => encodeRegBranch 0#4 (encRegOrZr rn)
  | .blr rn => encodeRegBranch 1#4 (encRegOrZr rn)
  | .ret rn => encodeRegBranch 2#4 (encRegOrZr rn)
  | .nop => 0xd503201f#32
  -- Class 3
  | .ldr w rt (.addr a) =>
    let sz : BitVec 2 := match w with | .W32 => 2#2 | .W64 => 3#2
    encodeMemAddr sz 1#2 w.bytes (encRegOrZr rt) a
  | .ldr w rt (.lit imm19) =>
    let opc : BitVec 2 := match w with | .W32 => 0#2 | .W64 => 1#2
    encodeLdrLit opc imm19 (encRegOrZr rt)
  | .str w rt a =>
    let sz : BitVec 2 := match w with | .W32 => 2#2 | .W64 => 3#2
    encodeMemAddr sz 0#2 w.bytes (encRegOrZr rt) a
  | .ldp w rt1 rt2 rn imm7 =>
    let opc : BitVec 2 := match w with | .W32 => 0#2 | .W64 => 2#2
    encodePairMem opc 1#1 imm7 (encRegOrZr rt2) (encRegOrSp rn) (encRegOrZr rt1)
  | .stp w rt1 rt2 rn imm7 =>
    let opc : BitVec 2 := match w with | .W32 => 0#2 | .W64 => 2#2
    encodePairMem opc 0#1 imm7 (encRegOrZr rt2) (encRegOrSp rn) (encRegOrZr rt1)
  | .ldrb rt a => encodeMemAddr 0#2 1#2 1 (encRegOrZr rt) a
  | .strb rt a => encodeMemAddr 0#2 0#2 1 (encRegOrZr rt) a
  | .ldrsb w rt a =>
    let opc : BitVec 2 := match w with | .W32 => 3#2 | .W64 => 2#2
    encodeMemAddr 0#2 opc 1 (encRegOrZr rt) a
  | .ldrh rt a => encodeMemAddr 1#2 1#2 2 (encRegOrZr rt) a
  | .strh rt a => encodeMemAddr 1#2 0#2 2 (encRegOrZr rt) a
  | .ldrsh w rt a =>
    let opc : BitVec 2 := match w with | .W32 => 3#2 | .W64 => 2#2
    encodeMemAddr 1#2 opc 2 (encRegOrZr rt) a
  | .ldrsw rt (.addr a) => encodeMemAddr 2#2 2#2 4 (encRegOrZr rt) a
  | .ldrsw rt (.lit imm19) => encodeLdrLit 2#2 imm19 (encRegOrZr rt)
  -- Class 4
  | .addExt w rd rn rm ext =>
    encodeAddSubExt 0#1 0#1 w (encRegOrSp rd) (encRegOrSp rn) (encXRegOrZr rm) ext
  | .addsExt w rd rn rm ext =>
    encodeAddSubExt 0#1 1#1 w (encRegOrZr rd) (encRegOrSp rn) (encXRegOrZr rm) ext
  | .subExt w rd rn rm ext =>
    encodeAddSubExt 1#1 0#1 w (encRegOrSp rd) (encRegOrSp rn) (encXRegOrZr rm) ext
  | .subsExt w rd rn rm ext =>
    encodeAddSubExt 1#1 1#1 w (encRegOrZr rd) (encRegOrSp rn) (encXRegOrZr rm) ext
  | .addSh w rd rn rm sh amt =>
    encodeAddSubSh 0#1 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  | .addsSh w rd rn rm sh amt =>
    encodeAddSubSh 0#1 1#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  | .subSh w rd rn rm sh amt =>
    encodeAddSubSh 1#1 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  | .subsSh w rd rn rm sh amt =>
    encodeAddSubSh 1#1 1#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  -- Class 5
  | .andSh w rd rn rm sh amt =>
    encodeLogicalSh 0#2 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  | .orrSh w rd rn rm sh amt =>
    encodeLogicalSh 1#2 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  | .ornSh w rd rn rm sh amt =>
    encodeLogicalSh 1#2 1#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  | .eorSh w rd rn rm sh amt =>
    encodeLogicalSh 2#2 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  | .andsSh w rd rn rm sh amt =>
    encodeLogicalSh 3#2 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) sh amt
  -- Class 6
  | .adcs w rd rn rm => encodeCarry 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm)
  | .sbcs w rd rn rm => encodeCarry 1#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm)
  | .ccmpReg w rn rm nzcv cc => encodeCcmpReg w (encRegOrZr rn) (encRegOrZr rm) nzcv cc
  | .ccmpImm w rn imm5 nzcv cc => encodeCcmpImm 1#1 w (encRegOrZr rn) imm5 nzcv cc
  | .ccmnImm w rn imm5 nzcv cc => encodeCcmpImm 0#1 w (encRegOrZr rn) imm5 nzcv cc
  | .csel w rd rn rm cc =>
    encodeCondSel 0#1 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) cc
  | .csinc w rd rn rm cc =>
    encodeCondSel 0#1 1#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) cc
  | .csinv w rd rn rm cc =>
    encodeCondSel 1#1 0#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) cc
  | .csneg w rd rn rm cc =>
    encodeCondSel 1#1 1#1 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) cc
  -- Class 7
  | .udiv w rd rn rm => encodeDp2 2#6 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm)
  | .sdiv w rd rn rm => encodeDp2 3#6 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm)
  | .lslv w rd rn rm => encodeDp2 8#6 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm)
  | .lsrv w rd rn rm => encodeDp2 9#6 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm)
  | .asrv w rd rn rm => encodeDp2 10#6 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm)
  | .rorv w rd rn rm => encodeDp2 11#6 w (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm)
  | .rbit w rd rn => encodeDp1 0#6 w (encRegOrZr rd) (encRegOrZr rn)
  | .rev16 w rd rn => encodeDp1 1#6 w (encRegOrZr rd) (encRegOrZr rn)
  | .rev w rd rn =>
    let op : BitVec 6 := match w with | .W32 => 2#6 | .W64 => 3#6
    encodeDp1 op w (encRegOrZr rd) (encRegOrZr rn)
  | .clz w rd rn => encodeDp1 4#6 w (encRegOrZr rd) (encRegOrZr rn)
  | .cls w rd rn => encodeDp1 5#6 w (encRegOrZr rd) (encRegOrZr rn)
  -- Class 8
  | .madd w rd rn rm ra =>
    encodeDp3 (encWidth w) 0#3 0#1 (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) (encRegOrZr ra)
  | .msub w rd rn rm ra =>
    encodeDp3 (encWidth w) 0#3 1#1 (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) (encRegOrZr ra)
  | .smaddl rd rn rm ra =>
    encodeDp3 1#1 1#3 0#1 (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) (encRegOrZr ra)
  | .umaddl rd rn rm ra =>
    encodeDp3 1#1 5#3 0#1 (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) (encRegOrZr ra)
  | .smulh rd rn rm =>
    encodeDp3 1#1 2#3 0#1 (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) 31#5
  | .umulh rd rn rm =>
    encodeDp3 1#1 6#3 0#1 (encRegOrZr rd) (encRegOrZr rn) (encRegOrZr rm) 31#5

/-! ## 2. `Kraken.AArch64.Instr` -> `ResolvedInstr` Normalization & Checking -/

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

def checkWordOffset (name : String) (bits : Nat) (byteDelta : Int) :
    Except String (BitVec bits) := do
  if byteDelta % 4 != 0 then
    throw s!"{name}: unaligned byte offset {byteDelta}"
  checkSignedBits name bits (byteDelta / 4)

def resolveTargetImm (name : String) (bits : Nat)
    (resolveLabel : String → Except String Int) : ConstExpr → Except String (BitVec bits)
  | .label l => do checkWordOffset name bits (← resolveLabel l)
  | .int64 i => checkWordOffset name bits i.toInt
  | _ => .error s!"{name}: unsupported target ConstExpr"

def resolveImm12 : ConstExpr → Except String (BitVec 12)
  | c => do
    let v ← evalConstInt c
    if v < 0 || v >= 4096 then
      throw s!"imm12 {v} out of range [0, 4095]"
    .ok (BitVec.ofNat 12 v.toNat)

def resolveU16 (name : String) : ConstExpr → Except String (BitVec 16)
  | c => do
    let v ← evalConstInt c
    if v < 0 || v >= 65536 then
      throw s!"{name}: immediate {v} out of range [0, 65535]"
    .ok (BitVec.ofNat 16 v.toNat)

def resolveShiftAmt (w : RegWidth) (i : Int64) : Except String (BitVec 6) := do
  let v := i.toInt
  if v < 0 || v >= w.bits then
    throw s!"shift amount {v} out of range [0, {w.bits - 1}]"
  .ok (BitVec.ofNat 6 v.toNat)

def resolveNatLt (name : String) (lim n : Nat) : Except String (BitVec 6) :=
  if n >= lim then .error s!"{name}: {n} >= {lim}"
  else .ok (BitVec.ofNat 6 n)

def resolveMemAddr (scale : Nat) (a : AddrExpr) : Except String ResolvedMemAddr := do
  match a.off with
  | .imm { imm, index := some _ } =>
    let _ := imm
    throw "pre/post-index addressing not supported in M0"
  | .imm { imm, index := none } =>
    let off ← evalConstInt imm
    let maxOff : Int := Int.ofNat (4095 * scale)
    if off < 0 || off > maxOff || off % Int.ofNat scale != 0 then
      throw s!"mem uimm12 offset {off} invalid for scale {scale}"
    .ok { base := a.base, off := .uimm12 (BitVec.ofNat 12 (off.toNat / scale)) }
  | .reg { reg, ext } =>
    let expW := expectedMemRegWidth ext.type
    if reg.w != expW then
      throw s!"mem reg index width mismatch for extend type"
    let amtOk := match scale, ext.amount with
      | 1, .E0 => true
      | 2, .E0 | 2, .E1 => true
      | 4, .E0 | 4, .E2 => true
      | 8, .E0 | 8, .E3 => true
      | _, _ => false
    if !amtOk then
      throw s!"mem reg extend amount invalid for scale {scale}"
    let rm : XRegOrXzr := match reg.reg with | .low r _ => r
    .ok { base := a.base, off := .reg rm ext }

def resolvePairOffset (w : RegWidth) (a : AddrExpr) :
    Except String (RegOrSp .W64 × BitVec 7) := do
  match a.off with
  | .imm { imm, index := none } =>
    let off ← evalConstInt imm
    let sc : Int := if w == .W64 then 8 else 4
    if off % sc != 0 then
      throw s!"pair offset {off} not aligned to {sc}"
    let imm7 ← checkSignedBits "pair offset" 7 (off / sc)
    .ok (a.base, imm7)
  | _ => throw "LDP/STP only supports unindexed immediate offsets in M0"

def resolveExtReg (w : RegWidth) (er : ExtRegExpr) :
    Except String (XRegOrXzr × Extend) := do
  let expW := expectedExtRegWidth w er.ext.type
  if er.reg.w != expW then
    throw s!"extended register width mismatch"
  let rm : XRegOrXzr := match er.reg.reg with | .low r _ => r
  .ok (rm, er.ext)

def normalizeLogicalImmVal (w : RegWidth) (c : ConstExpr) : Except String (BitVec 64) := do
  let v ← evalConstInt c
  let bv64 := BitVec.ofInt 64 v
  let norm := match w with
    | .W32 => (bv64.setWidth 32).setWidth 64
    | .W64 => bv64
  if (encodeLogicalImm w norm).isNone then
    throw s!"invalid {w} logical bitmask immediate {norm.toNat}"
  .ok norm

def resolveShiftReg {w : RegWidth} (allowRor : Bool) (sr : ShiftRegExpr w) :
    Except String (RegOrZr w × ShiftType × BitVec 6) := do
  if !allowRor && sr.shift == .ROR then
    throw "ROR shift not allowed on Add/Sub"
  let amt ← resolveShiftAmt w sr.amount
  .ok (sr.reg, sr.shift, amt)

/-- Resolve a `Kraken.AArch64.Instr` into a `ResolvedInstr`, normalizing all 5 traps. -/
def resolveInstr (resolveLabel : String → Except String Int)
    (resolvePool : ConstExpr → Except String Int) (i : Instr) : Except String ResolvedInstr :=
  match i with
  -- Class 1 & Class 4 (_e)
  | ⟨_, .ADD_e rd rn (.imm { imm, shift })⟩ => do
    .ok (.addImm _ rd rn (← resolveImm12 imm) shift)
  | ⟨_, .ADDS_e rd rn (.imm { imm, shift })⟩ => do
    .ok (.addsImm _ rd rn (← resolveImm12 imm) shift)
  | ⟨_, .SUB_e rd rn (.imm { imm, shift })⟩ => do
    .ok (.subImm _ rd rn (← resolveImm12 imm) shift)
  | ⟨_, .SUBS_e rd rn (.imm { imm, shift })⟩ => do
    .ok (.subsImm _ rd rn (← resolveImm12 imm) shift)
  | ⟨w, .ADD_e rd rn (.ext er)⟩ => do
    let (rm, ext) ← resolveExtReg w er; .ok (.addExt w rd rn rm ext)
  | ⟨w, .ADDS_e rd rn (.ext er)⟩ => do
    let (rm, ext) ← resolveExtReg w er; .ok (.addsExt w rd rn rm ext)
  | ⟨w, .SUB_e rd rn (.ext er)⟩ => do
    let (rm, ext) ← resolveExtReg w er; .ok (.subExt w rd rn rm ext)
  | ⟨w, .SUBS_e rd rn (.ext er)⟩ => do
    let (rm, ext) ← resolveExtReg w er; .ok (.subsExt w rd rn rm ext)
  | ⟨w, .AND_i rd rn c⟩ => do .ok (.andImm w rd rn (← normalizeLogicalImmVal w c))
  | ⟨w, .ORR_i rd rn c⟩ => do .ok (.orrImm w rd rn (← normalizeLogicalImmVal w c))
  | ⟨w, .EOR_i rd rn c⟩ => do .ok (.eorImm w rd rn (← normalizeLogicalImmVal w c))
  | ⟨w, .ANDS_i rd rn c⟩ => do .ok (.andsImm w rd rn (← normalizeLogicalImmVal w c))
  | ⟨_, .MOVN rd c sh⟩ => do .ok (.movn _ rd (← resolveU16 "MOVN" c) sh)
  | ⟨_, .MOVZ rd c sh⟩ => do .ok (.movz _ rd (← resolveU16 "MOVZ" c) sh)
  | ⟨_, .MOVK rd c sh⟩ => do .ok (.movk _ rd (← resolveU16 "MOVK" c) sh)
  | ⟨w, .SBFM rd rn immr imms⟩ => do
    .ok (.sbfm w rd rn (← resolveNatLt "SBFM immr" w.bits immr)
      (← resolveNatLt "SBFM imms" w.bits imms))
  | ⟨w, .UBFM rd rn immr imms⟩ => do
    .ok (.ubfm w rd rn (← resolveNatLt "UBFM immr" w.bits immr)
      (← resolveNatLt "UBFM imms" w.bits imms))
  | ⟨w, .EXTR rd rn rm lsb⟩ => do
    .ok (.extr w rd rn rm (← resolveNatLt "EXTR lsb" w.bits lsb))
  -- Class 2
  | ⟨_, .B tgt⟩ => do .ok (.b (← resolveTargetImm "B" 26 resolveLabel tgt))
  | ⟨_, .BL tgt⟩ => do .ok (.bl (← resolveTargetImm "BL" 26 resolveLabel tgt))
  | ⟨_, .B_cond cc tgt⟩ => do .ok (.bCond cc (← resolveTargetImm "B_cond" 19 resolveLabel tgt))
  | ⟨_, .CBZ rt tgt⟩ => do .ok (.cbz _ rt (← resolveTargetImm "CBZ" 19 resolveLabel tgt))
  | ⟨_, .CBNZ rt tgt⟩ => do .ok (.cbnz _ rt (← resolveTargetImm "CBNZ" 19 resolveLabel tgt))
  | ⟨_, .TBZ rt bit tgt⟩ => do
    if bit >= 64 then throw s!"TBZ bit {bit} >= 64"
    let imm14 ← resolveTargetImm "TBZ" 14 resolveLabel tgt
    let nw : RegWidth := if bit < 32 then .W32 else .W64
    let r : XRegOrXzr := match rt with | .low r _ => r
    .ok (.tbz nw (.low r nw) (BitVec.ofNat 6 bit) imm14)
  | ⟨_, .TBNZ rt bit tgt⟩ => do
    if bit >= 64 then throw s!"TBNZ bit {bit} >= 64"
    let imm14 ← resolveTargetImm "TBNZ" 14 resolveLabel tgt
    let nw : RegWidth := if bit < 32 then .W32 else .W64
    let r : XRegOrXzr := match rt with | .low r _ => r
    .ok (.tbnz nw (.low r nw) (BitVec.ofNat 6 bit) imm14)
  | ⟨_, .BLR rn⟩ => .ok (.blr rn)
  | ⟨_, .BR rn⟩ => .ok (.br rn)
  | ⟨_, .RET rn⟩ => .ok (.ret rn)
  | ⟨_, .NOP⟩ => .ok .nop
  -- Class 3
  | ⟨w, .LDR rt (.addr a)⟩ => do .ok (.ldr w rt (.addr (← resolveMemAddr w.bytes a)))
  | ⟨w, .LDR rt (.lit (.addr { label }))⟩ => do
    .ok (.ldr w rt (.lit (← checkWordOffset "LDR lit" 19 (← resolveLabel label))))
  | ⟨w, .LDR rt (.lit (.pool { expr }))⟩ => do
    .ok (.ldr w rt (.lit (← checkWordOffset "LDR pool" 19 (← resolvePool expr))))
  | ⟨w, .STR rt a⟩ => do .ok (.str w rt (← resolveMemAddr w.bytes a))
  | ⟨w, .LDP rt1 rt2 a⟩ => do
    let (rn, imm7) ← resolvePairOffset w a; .ok (.ldp w rt1 rt2 rn imm7)
  | ⟨w, .STP rt1 rt2 a⟩ => do
    let (rn, imm7) ← resolvePairOffset w a; .ok (.stp w rt1 rt2 rn imm7)
  | ⟨_, .LDRB rt a⟩ => do .ok (.ldrb rt (← resolveMemAddr 1 a))
  | ⟨_, .STRB rt a⟩ => do .ok (.strb rt (← resolveMemAddr 1 a))
  | ⟨_, .LDRSB rt a⟩ => do .ok (.ldrsb _ rt (← resolveMemAddr 1 a))
  | ⟨_, .LDRH rt a⟩ => do .ok (.ldrh rt (← resolveMemAddr 2 a))
  | ⟨_, .STRH rt a⟩ => do .ok (.strh rt (← resolveMemAddr 2 a))
  | ⟨_, .LDRSH rt a⟩ => do .ok (.ldrsh _ rt (← resolveMemAddr 2 a))
  | ⟨_, .LDRSW rt (.addr a)⟩ => do .ok (.ldrsw rt (.addr (← resolveMemAddr 4 a)))
  | ⟨_, .LDRSW rt (.lit (.addr { label }))⟩ => do
    .ok (.ldrsw rt (.lit (← checkWordOffset "LDRSW lit" 19 (← resolveLabel label))))
  | ⟨_, .LDRSW rt (.lit (.pool { expr }))⟩ => do
    .ok (.ldrsw rt (.lit (← checkWordOffset "LDRSW pool" 19 (← resolvePool expr))))
  -- Class 4 (_s)
  | ⟨_, .ADD_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg false sr; .ok (.addSh _ rd rn rm sh amt)
  | ⟨_, .ADDS_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg false sr; .ok (.addsSh _ rd rn rm sh amt)
  | ⟨_, .SUB_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg false sr; .ok (.subSh _ rd rn rm sh amt)
  | ⟨_, .SUBS_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg false sr; .ok (.subsSh _ rd rn rm sh amt)
  -- Class 5
  | ⟨_, .AND_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg true sr; .ok (.andSh _ rd rn rm sh amt)
  | ⟨_, .ORR_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg true sr; .ok (.orrSh _ rd rn rm sh amt)
  | ⟨_, .ORN_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg true sr; .ok (.ornSh _ rd rn rm sh amt)
  | ⟨_, .EOR_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg true sr; .ok (.eorSh _ rd rn rm sh amt)
  | ⟨_, .ANDS_s rd rn sr⟩ => do
    let (rm, sh, amt) ← resolveShiftReg true sr; .ok (.andsSh _ rd rn rm sh amt)
  -- Class 6
  | ⟨_, .ADCS rd rn rm⟩ => .ok (.adcs _ rd rn rm)
  | ⟨_, .SBCS rd rn rm⟩ => .ok (.sbcs _ rd rn rm)
  | ⟨_, .CCMP_reg rn rm nzcv cc⟩ =>
    if nzcv >= 16 then .error s!"CCMP_reg nzcv {nzcv} >= 16"
    else .ok (.ccmpReg _ rn rm (BitVec.ofNat 4 nzcv) cc)
  | ⟨_, .CCMP_imm rn imm nzcv cc⟩ =>
    if imm >= 32 || nzcv >= 16 then .error s!"CCMP_imm out of range"
    else .ok (.ccmpImm _ rn (BitVec.ofNat 5 imm) (BitVec.ofNat 4 nzcv) cc)
  | ⟨_, .CCMN_imm rn imm nzcv cc⟩ =>
    if imm >= 32 || nzcv >= 16 then .error s!"CCMN_imm out of range"
    else .ok (.ccmnImm _ rn (BitVec.ofNat 5 imm) (BitVec.ofNat 4 nzcv) cc)
  | ⟨_, .CSEL rd rn rm cc⟩ => .ok (.csel _ rd rn rm cc)
  | ⟨_, .CSINC rd rn rm cc⟩ => .ok (.csinc _ rd rn rm cc)
  | ⟨_, .CSINV rd rn rm cc⟩ => .ok (.csinv _ rd rn rm cc)
  | ⟨_, .CSNEG rd rn rm cc⟩ => .ok (.csneg _ rd rn rm cc)
  -- Class 7
  | ⟨_, .UDIV rd rn rm⟩ => .ok (.udiv _ rd rn rm)
  | ⟨_, .SDIV rd rn rm⟩ => .ok (.sdiv _ rd rn rm)
  | ⟨_, .LSLV rd rn rm⟩ => .ok (.lslv _ rd rn rm)
  | ⟨_, .LSRV rd rn rm⟩ => .ok (.lsrv _ rd rn rm)
  | ⟨_, .ASRV rd rn rm⟩ => .ok (.asrv _ rd rn rm)
  | ⟨_, .RORV rd rn rm⟩ => .ok (.rorv _ rd rn rm)
  | ⟨_, .RBIT rd rn⟩ => .ok (.rbit _ rd rn)
  | ⟨_, .REV16 rd rn⟩ => .ok (.rev16 _ rd rn)
  | ⟨_, .REV rd rn⟩ => .ok (.rev _ rd rn)
  | ⟨_, .CLZ rd rn⟩ => .ok (.clz _ rd rn)
  | ⟨_, .CLS rd rn⟩ => .ok (.cls _ rd rn)
  -- Class 8
  | ⟨_, .MADD rd rn rm ra⟩ => .ok (.madd _ rd rn rm ra)
  | ⟨_, .MSUB rd rn rm ra⟩ => .ok (.msub _ rd rn rm ra)
  | ⟨_, .SMADDL rd rn rm ra⟩ => .ok (.smaddl rd rn rm ra)
  | ⟨_, .UMADDL rd rn rm ra⟩ => .ok (.umaddl rd rn rm ra)
  | ⟨_, .SMULH rd rn rm⟩ => .ok (.smulh rd rn rm)
  | ⟨_, .UMULH rd rn rm⟩ => .ok (.umulh rd rn rm)
  | _ => .error s!"unsupported Kraken.AArch64 operation in M0: {Kraken.AArch64.Print.instr i}"

/-! ## 3. Two-Pass Program Assembler, Literal Pool Emitter & ELF64 Object Builder -/

/-- Assembled `.text` machine code, literal pool spans, symbol definitions, and relocations. -/
structure AsmObject where
  text : ByteArray
  textAlign : Nat
  codeEnd : Nat
  poolStart : Nat
  poolEntries : Array UInt64
  syms : List ElfSymDef
  mapSyms : List ElfMapSym
  relocs : List ElfReloc
  deriving Repr, Inhabited

def pushU32LE (buf : ByteArray) (w : BitVec 32) : ByteArray :=
  let n := w.toNat
  buf
    |>.push (UInt8.ofNat (n &&& 0xff))
    |>.push (UInt8.ofNat ((n >>> 8) &&& 0xff))
    |>.push (UInt8.ofNat ((n >>> 16) &&& 0xff))
    |>.push (UInt8.ofNat ((n >>> 24) &&& 0xff))

def pushU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  let n := v.toNat
  let lo := BitVec.ofNat 32 (n &&& 0xffffffff)
  let hi := BitVec.ofNat 32 (n >>> 32)
  pushU32LE (pushU32LE buf lo) hi

def isPoolLoad : Instr → Option ConstExpr
  | ⟨_, .LDR _ (.lit (.pool { expr }))⟩ => some expr
  | ⟨_, .LDRSW _ (.lit (.pool { expr }))⟩ => some expr
  | _ => none

/-- Assemble a `List Kraken.AArch64.Directive` into an `AsmObject`.
`globals` lists exported `.globl` symbol names (typically `fs.map Fn.name`); local labels
not in `globals` are resolved directly without relocations or `.symtab` entries. -/
def assembleProgram (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String AsmObject := do
  let globalSet : Std.HashSet String := globals.foldl (fun s g => s.insert g) {}
  let loopHdrs : Std.HashSet String :=
    if loopAlign then (LeanQbe.T.Arm64.detectLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  let nopWord := encodeResolved .nop

  -- Pass 1: record label offsets, loop-header .p2align 4 NOP counts, and deduplicated pools.
  let mut pc : Nat := 0
  let mut labels : Std.HashMap String Nat := {}
  let mut labelOrder : Array String := #[]
  let mut poolMap : Std.HashMap UInt64 Nat := {}
  let mut poolVals : Array UInt64 := #[]
  let mut instrPcs : Array Nat := #[]

  for d in dirs do
    match d with
    | .label l =>
      if labels.contains l then
        throw s!"duplicate label '{l}'"
      if loopAlign && loopHdrs.contains l then
        let rem := pc % 16
        if rem != 0 then
          pc := pc + (16 - rem)
      labels := labels.insert l pc
      labelOrder := labelOrder.push l
    | .instr ins =>
      instrPcs := instrPcs.push pc
      if let some expr := isPoolLoad ins then
        let v ← evalConstInt expr
        let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
        if !poolMap.contains u then
          let idx := poolVals.size
          poolMap := poolMap.insert u idx
          poolVals := poolVals.push u
      pc := pc + 4
    | .byteArray bs => pc := pc + bs.size
    | .word n _ => pc := pc + n

  let codeEnd := pc
  let hasPool := !poolVals.isEmpty
  let needPadWord := hasPool && (codeEnd % 8 != 0)
  let poolStart := if needPadWord then codeEnd + 4 else codeEnd

  -- Pass 2: encode machine words, relocations, and literal pool.
  let mut text := ByteArray.empty
  let mut relocs : Array ElfReloc := #[]
  let mut curPc : Nat := 0

  for d in dirs do
    match d with
    | .label l =>
      if loopAlign && loopHdrs.contains l then
        let rem := curPc % 16
        if rem != 0 then
          let nNops := (16 - rem) / 4
          for _ in [0:nNops] do
            text := pushU32LE text nopWord
            curPc := curPc + 4
    | .instr ins =>
      let insPc := curPc
      let resLabel : String → Except String Int := fun sym =>
        match labels.get? sym with
        | some targetPc => .ok ((targetPc : Int) - (insPc : Int))
        | none => .error s!"undefined local branch target '{sym}'"
      let resPool : ConstExpr → Except String Int := fun expr => do
        let v ← evalConstInt expr
        let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
        match poolMap.get? u with
        | some idx =>
          let targetPc := poolStart + idx * 8
          .ok ((targetPc : Int) - (insPc : Int))
        | none => .error "internal error: missing pool entry"
      let word ← match ins with
        | ⟨_, .B (.label sym)⟩ =>
          if !globalSet.contains sym then
            match labels.get? sym with
            | some targetPc =>
              let ri ← resolveInstr (fun _ => .ok ((targetPc : Int) - (insPc : Int))) resPool ins
              pure (encodeResolved ri)
            | none =>
              relocs := relocs.push { offset := insPc, sym, kind := .aarch64Jump26, addend := 0 }
              pure (encodeResolved (.b 0#26))
          else
            relocs := relocs.push { offset := insPc, sym, kind := .aarch64Jump26, addend := 0 }
            pure (encodeResolved (.b 0#26))
        | ⟨_, .BL (.label sym)⟩ =>
          if !globalSet.contains sym then
            match labels.get? sym with
            | some targetPc =>
              let ri ← resolveInstr (fun _ => .ok ((targetPc : Int) - (insPc : Int))) resPool ins
              pure (encodeResolved ri)
            | none =>
              relocs := relocs.push { offset := insPc, sym, kind := .aarch64Call26, addend := 0 }
              pure (encodeResolved (.bl 0#26))
          else
            relocs := relocs.push { offset := insPc, sym, kind := .aarch64Call26, addend := 0 }
            pure (encodeResolved (.bl 0#26))
        | _ =>
          let ri ← resolveInstr resLabel resPool ins
          pure (encodeResolved ri)
      text := pushU32LE text word
      curPc := curPc + 4
    | .byteArray bs =>
      text := text ++ bs
      curPc := curPc + bs.size
    | .word n e =>
      let v ← evalConstInt e
      let bv := BitVec.ofInt (n * 8) v
      for k in [0:n] do
        text := text.push (UInt8.ofNat ((bv.toNat >>> (8 * k)) &&& 0xff))
      curPc := curPc + n

  if needPadWord then
    text := pushU32LE text 0#32

  for u in poolVals do
    text := pushU64LE text u

  let mut syms : Array ElfSymDef := #[]
  for g in globals do
    match labels.get? g with
    | some off =>
      syms := syms.push { name := g, textOff := off, isGlobal := true, isDefined := true }
    | none => throw s!"global symbol '{g}' not defined in directives"

  let mapSyms : List ElfMapSym :=
    if hasPool then [{ name := "$x", textOff := 0 }, { name := "$d", textOff := poolStart }]
    else [{ name := "$x", textOff := 0 }]

  let textAlign := if hasPool then 8 else 4
  pure {
    text, textAlign, codeEnd, poolStart, poolEntries := poolVals,
    syms := syms.toList, mapSyms, relocs := relocs.toList
  }

/-- Assemble `dirs` directly into an ELF64 `ET_REL` AArch64 object `ByteArray`. -/
def assembleToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String ByteArray := do
  let obj ← assembleProgram globals dirs loopAlign
  serializeElf64 {
    mach := .aarch64
    text := obj.text
    textAlign := obj.textAlign
    syms := obj.syms
    mapSyms := obj.mapSyms
    relocs := obj.relocs
  }

end LeanQbe.T.Arm64.Asm
