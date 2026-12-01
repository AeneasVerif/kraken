module

public import Kraken.X64.Syntax

/-!
# x86-64 M0 Resolved Instructions, Bitfield Codecs & Well-Formedness (`WfM0`)

Defines `ResolvedInstr` covering all 46 codegen-reachable `Kraken.X64.Operation` constructors
plus 1..12-byte `.p2align 5,,12` NOPs with resolved ModR/M, SIB, disp8/disp32, imm8/imm16/imm32/
imm64, RIP-relative displacements, and rel8/rel32 branch offsets, together with bijective
register/condition/scale/opcode codecs, canonical REX computation, and `WfM0`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64.Asm

/-- Standard 2-operand ALU / comparison opcodes sharing `00..3F` and `80/81/83`. -/
inductive AluKind where
  | add | or | adc | sbb | and | sub | xor | cmp
  deriving Repr, BEq, DecidableEq

/-- Unary / mul-div opcodes sharing `F6/F7` (`/2../7`). -/
inductive UnaryKind where
  | not | neg | mul | imul1 | div | idiv
  deriving Repr, BEq, DecidableEq

/-- Increment / decrement opcodes sharing `FE/FF` (`/0`, `/1`). -/
inductive IncDecKind where
  | inc | dec
  deriving Repr, BEq, DecidableEq

/-- Shift / rotate opcodes sharing `C0/C1/D0/D1/D2/D3`. -/
inductive ShiftKind where
  | rol | ror | shl | shr | sar
  deriving Repr, BEq, DecidableEq

/-- Double-precision shift opcodes (`shld`, `shrd`). -/
inductive DoubleShiftKind where
  | shld | shrd
  deriving Repr, BEq, DecidableEq

/-- BMI2 3-operand VEX shifts (`shlx`, `sarx`, `shrx`). -/
inductive Bmi2ShiftKind where
  | shlx | sarx | shrx
  deriving Repr, BEq, DecidableEq

/-- Bit-counting instructions (`popcnt`, `tzcnt`, `lzcnt`). -/
inductive BitcntKind where
  | popcnt | tzcnt | lzcnt
  deriving Repr, BEq, DecidableEq

/-- Carry-chain add instructions (`adcx`, `adox`). -/
inductive AdcxKind where
  | adcx | adox
  deriving Repr, BEq, DecidableEq

/-- Canonical multi-byte NOP length (`1..12` for `.p2align 5,,12`; `1..15` for `.p2align 4`). -/
inductive NopLen where
  | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12 | n13 | n14 | n15
  deriving Repr, BEq, DecidableEq

/-- Byte count of a `NopLen`. -/
def NopLen.bytes : NopLen → Nat
  | .n1 => 1 | .n2 => 2 | .n3 => 3 | .n4 => 4
  | .n5 => 5 | .n6 => 6 | .n7 => 7 | .n8 => 8
  | .n9 => 9 | .n10 => 10 | .n11 => 11 | .n12 => 12
  | .n13 => 13 | .n14 => 14 | .n15 => 15

/-- Construct `NopLen` from `n ∈ [1..15]`. -/
def NopLen.ofNat? : Nat → Option NopLen
  | 1 => some .n1 | 2 => some .n2 | 3 => some .n3 | 4 => some .n4
  | 5 => some .n5 | 6 => some .n6 | 7 => some .n7 | 8 => some .n8
  | 9 => some .n9 | 10 => some .n10 | 11 => some .n11 | 12 => some .n12
  | 13 => some .n13 | 14 => some .n14 | 15 => some .n15
  | _ => none

/-- Resolved displacement size for x86-64 memory operands. -/
inductive ResolvedDisp where
  | none
  | disp8 (d : BitVec 8)
  | disp32 (d : BitVec 32)
  deriving Repr, BEq, DecidableEq

/-- Resolved 64-bit x86-64 memory operand (`ModR/M` + optional `SIB` + displacement). -/
inductive ResolvedMemAddr where
  | baseDisp (base : Reg64) (disp : ResolvedDisp)
  | sib (base idx : Reg64) (scale : Width) (disp : ResolvedDisp)
  | idxOnly (idx : Reg64) (scale : Width) (disp32 : BitVec 32)
  | ripRel (disp32 : BitVec 32)
  deriving Repr, BEq, DecidableEq

/-- Resolved register-or-memory operand. -/
inductive ResolvedRm where
  | reg (r : Reg64)
  | mem (a : ResolvedMemAddr)
  deriving Repr, BEq, DecidableEq

def ResolvedRm.isMem : ResolvedRm → Bool
  | .reg _ => false
  | .mem _ => true

/-- Resolved general operand (register, memory, or width-normalized `BitVec 32` immediate). -/
inductive ResolvedOperand where
  | reg (r : Reg64)
  | mem (a : ResolvedMemAddr)
  | imm (v : BitVec 32)
  deriving Repr, BEq, DecidableEq

def ResolvedOperand.isMem : ResolvedOperand → Bool
  | .mem _ => true
  | _ => false

/-- Resolved shift count (`%cl` or `imm8`). -/
inductive ResolvedShiftCount where
  | cl
  | imm8 (v : BitVec 8)
  deriving Repr, BEq, DecidableEq

/-- Resolved x86-64 M0 instruction covering all 46 reachable Kraken opcodes + `.p2align` NOPs. -/
inductive ResolvedInstr where
  | alu (k : AluKind) (w : Width) (dst : ResolvedRm) (src : ResolvedOperand)
  | unary (k : UnaryKind) (w : Width) (dst : ResolvedRm)
  | incDec (k : IncDecKind) (w : Width) (dst : ResolvedRm)
  | shift (k : ShiftKind) (w : Width) (dst : ResolvedRm) (cnt : ResolvedShiftCount)
  | doubleShift (k : DoubleShiftKind) (w : Width) (dst : ResolvedRm) (src : Reg64)
      (cnt : ResolvedShiftCount)
  | bmi2Shift (k : Bmi2ShiftKind) (w : Width) (dst : Reg64) (src1 : ResolvedRm) (src2 : Reg64)
  | bitcnt (k : BitcntKind) (w : Width) (dst : Reg64) (src : ResolvedRm)
  | adcCarry (k : AdcxKind) (w : Width) (dst : Reg64) (src : ResolvedRm)
  | mov (w : Width) (dst : ResolvedRm) (src : ResolvedOperand)
  | movAbs (dst : Reg64) (imm : BitVec 64)
  | movsx (wDst wSrc : Width) (dst : Reg64) (src : ResolvedRm)
  | movzx (wDst wSrc : Width) (dst : Reg64) (src : ResolvedRm)
  | setcc (cc : CondCode) (dst : ResolvedRm)
  | cmovcc (w : Width) (cc : CondCode) (dst : Reg64) (src : ResolvedRm)
  | lea (w : Width) (dst : Reg64) (src : ResolvedMemAddr)
  | test (w : Width) (a : ResolvedRm) (b : ResolvedOperand)
  | imul2 (w : Width) (dst : Reg64) (src : ResolvedOperand)
  | bswap (w : Width) (dst : Reg64)
  | rorx (w : Width) (dst : Reg64) (src : ResolvedRm) (imm : BitVec 8)
  | mulx (w : Width) (hi lo : Reg64) (src : ResolvedRm)
  | jcc8 (cc : CondCode) (rel : BitVec 8)
  | jcc32 (cc : CondCode) (rel : BitVec 32)
  | jmp8 (rel : BitVec 8)
  | jmp32 (rel : BitVec 32)
  | jmpInd (target : ResolvedRm)
  | call32 (rel : BitVec 32)
  | callInd (target : ResolvedRm)
  | push (reg : Reg64)
  | pop (reg : Reg64)
  | ret
  | nop (len : NopLen)
  deriving Repr, DecidableEq

instance : BEq ResolvedInstr := ⟨fun a b => decide (a = b)⟩

/-! ## Hardware Bitfield Encoders / Decoders -/

def encReg64 : Reg64 → BitVec 4
  | .rax => 0#4 | .rcx => 1#4 | .rdx => 2#4 | .rbx => 3#4
  | .rsp => 4#4 | .rbp => 5#4 | .rsi => 6#4 | .rdi => 7#4
  | .r8  => 8#4 | .r9  => 9#4 | .r10 => 10#4 | .r11 => 11#4
  | .r12 => 12#4 | .r13 => 13#4 | .r14 => 14#4 | .r15 => 15#4

def decReg64 (v : BitVec 4) : Reg64 :=
  match v.toNat with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8  | 9 => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

def regLo3 (r : Reg64) : BitVec 3 :=
  (encReg64 r).extractLsb' 0 3

def regHi1 (r : Reg64) : Bool :=
  (encReg64 r).getLsbD 3

def regOfBit3 (hi : Bool) (lo : BitVec 3) : Reg64 :=
  decReg64 ((if hi then 1#1 else 0#1) ++ lo)

def isLow8Rex : Reg64 → Bool
  | .rsp | .rbp | .rsi | .rdi => true
  | _ => false

def encCond : CondCode → BitVec 4
  | .o => 0#4 | .no => 1#4 | .c => 2#4 | .nc => 3#4
  | .z => 4#4 | .nz => 5#4 | .be => 6#4 | .a => 7#4
  | .s => 8#4 | .ns => 9#4 | .p => 10#4 | .np => 11#4
  | .l => 12#4 | .ge => 13#4 | .le => 14#4 | .g => 15#4

def decCond (v : BitVec 4) : CondCode :=
  match v.toNat with
  | 0 => .o | 1 => .no | 2 => .c | 3 => .nc
  | 4 => .z | 5 => .nz | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np
  | 12 => .l | 13 => .ge | 14 => .le | _ => .g

def encScale : Width → BitVec 2
  | .W8 => 0#2 | .W16 => 1#2 | .W32 => 2#2 | .W64 => 3#2

def decScale (v : BitVec 2) : Width :=
  match v.toNat with
  | 0 => .W8 | 1 => .W16 | 2 => .W32 | _ => .W64

def encAluKind : AluKind → BitVec 3
  | .add => 0#3 | .or => 1#3 | .adc => 2#3 | .sbb => 3#3
  | .and => 4#3 | .sub => 5#3 | .xor => 6#3 | .cmp => 7#3

def decAluKind (v : BitVec 3) : AluKind :=
  match v.toNat with
  | 0 => .add | 1 => .or | 2 => .adc | 3 => .sbb
  | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

def encUnaryKind : UnaryKind → BitVec 3
  | .not => 2#3 | .neg => 3#3 | .mul => 4#3
  | .imul1 => 5#3 | .div => 6#3 | .idiv => 7#3

def decUnaryKind? (v : BitVec 3) : Option UnaryKind :=
  match v.toNat with
  | 2 => some .not | 3 => some .neg | 4 => some .mul
  | 5 => some .imul1 | 6 => some .div | 7 => some .idiv | _ => none

def encIncDecKind : IncDecKind → BitVec 3
  | .inc => 0#3 | .dec => 1#3

def decIncDecKind? (v : BitVec 3) : Option IncDecKind :=
  match v.toNat with
  | 0 => some .inc | 1 => some .dec | _ => none

def encShiftKind : ShiftKind → BitVec 3
  | .rol => 0#3 | .ror => 1#3 | .shl => 4#3 | .shr => 5#3 | .sar => 7#3

def decShiftKind? (v : BitVec 3) : Option ShiftKind :=
  match v.toNat with
  | 0 => some .rol | 1 => some .ror | 4 => some .shl
  | 5 => some .shr | 7 => some .sar | _ => none

/-! ## Immediate Fit Predicates & Canonical REX Computation -/

/-- Whether a width-normalized `BitVec 32` immediate fits in a sign-extended `imm8`. -/
def fitsImm8 (w : Width) (v : BitVec 32) : Bool :=
  match w with
  | .W8 => false
  | .W16 => ((v.truncate 8).signExtend 16) == v.truncate 16
  | .W32 | .W64 => ((v.truncate 8).signExtend 32) == v

/-- Whether a 64-bit immediate fits in a sign-extended 32-bit immediate. -/
def fitsImm32 (v : BitVec 64) : Bool :=
  (v.truncate 32).signExtend 64 == v

/-- Canonical `REX` byte if any of `W`, `R`, `X`, `B`, or 8-bit `spl/bpl/sil/dil` is active. -/
def rexByte? (w r x b need8 : Bool) : Option UInt8 :=
  if w || r || x || b || need8 then
    some (UInt8.ofNat
      (0x40 ||| (if w then 8 else 0) ||| (if r then 4 else 0) |||
       (if x then 2 else 0) ||| (if b then 1 else 0)))
  else none

def addrRexXB : ResolvedMemAddr → Bool × Bool
  | .baseDisp base _ => (false, regHi1 base)
  | .sib base idx _ _ => (regHi1 idx, regHi1 base)
  | .idxOnly idx _ _ => (regHi1 idx, false)
  | .ripRel _ => (false, false)

def rmRexXB : ResolvedRm → Bool × Bool
  | .reg r => (false, regHi1 r)
  | .mem a => addrRexXB a

def rmNeed8 (w : Width) : ResolvedRm → Bool
  | .reg r => w == .W8 && isLow8Rex r
  | .mem _ => false

/-- Canonical `REX` byte expected for a legacy `ResolvedInstr` (`none` for VEX3 / no-REX ops). -/
def expectedRex? : ResolvedInstr → Option UInt8
  | .alu _ w dst (.imm v) =>
    let wBit := w == .W64
    if w == .W8 && dst == .reg .rax then none
    else if w != .W8 && !fitsImm8 w v && dst == .reg .rax then
      rexByte? wBit false false false false
    else
      let (x, b) := rmRexXB dst
      rexByte? wBit false x b (rmNeed8 w dst)
  | .alu _ w dst (.reg r) =>
    let (x, b) := rmRexXB dst
    rexByte? (w == .W64) (regHi1 r) x b (rmNeed8 w dst || (w == .W8 && isLow8Rex r))
  | .alu _ w (.reg d) (.mem a) =>
    let (x, b) := addrRexXB a
    rexByte? (w == .W64) (regHi1 d) x b (w == .W8 && isLow8Rex d)
  | .alu _ _ (.mem _) (.mem _) => none
  | .mov w dst (.imm _) =>
    match dst with
    | .reg r =>
      if w == .W64 then rexByte? true false false (regHi1 r) false
      else rexByte? false false false (regHi1 r) (w == .W8 && isLow8Rex r)
    | .mem a =>
      let (x, b) := addrRexXB a
      rexByte? (w == .W64) false x b false
  | .mov w dst (.reg r) =>
    let (x, b) := rmRexXB dst
    rexByte? (w == .W64) (regHi1 r) x b (rmNeed8 w dst || (w == .W8 && isLow8Rex r))
  | .mov w (.reg d) (.mem a) =>
    let (x, b) := addrRexXB a
    rexByte? (w == .W64) (regHi1 d) x b (w == .W8 && isLow8Rex d)
  | .mov _ (.mem _) (.mem _) => none
  | .movAbs d _ => rexByte? true false false (regHi1 d) false
  | .test w a (.imm _) =>
    if a == .reg .rax then rexByte? (w == .W64) false false false false
    else
      let (x, b) := rmRexXB a
      rexByte? (w == .W64) false x b (rmNeed8 w a)
  | .test w a (.reg r) =>
    let (x, b) := rmRexXB a
    rexByte? (w == .W64) (regHi1 r) x b (rmNeed8 w a || (w == .W8 && isLow8Rex r))
  | .test _ _ (.mem _) => none
  | .unary _ w dst | .incDec _ w dst | .shift _ w dst _ =>
    let (x, b) := rmRexXB dst
    rexByte? (w == .W64) false x b (rmNeed8 w dst)
  | .doubleShift _ w dst src _ =>
    let (x, b) := rmRexXB dst
    rexByte? (w == .W64) (regHi1 src) x b false
  | .movsx wDst wSrc dst src | .movzx wDst wSrc dst src =>
    let (x, b) := rmRexXB src
    rexByte? (wDst == .W64) (regHi1 dst) x b (rmNeed8 wSrc src)
  | .setcc _ dst =>
    let (x, b) := rmRexXB dst
    rexByte? false false x b (rmNeed8 .W8 dst)
  | .cmovcc w _ dst src | .bitcnt _ w dst src | .adcCarry _ w dst src =>
    let (x, b) := rmRexXB src
    rexByte? (w == .W64) (regHi1 dst) x b false
  | .lea w dst src =>
    let (x, b) := addrRexXB src
    rexByte? (w == .W64) (regHi1 dst) x b false
  | .imul2 w dst (.imm _) =>
    rexByte? (w == .W64) (regHi1 dst) false (regHi1 dst) false
  | .imul2 w dst (.reg r) =>
    rexByte? (w == .W64) (regHi1 dst) false (regHi1 r) false
  | .imul2 w dst (.mem a) =>
    let (x, b) := addrRexXB a
    rexByte? (w == .W64) (regHi1 dst) x b false
  | .bswap w dst => rexByte? (w == .W64) false false (regHi1 dst) false
  | .push r | .pop r => rexByte? false false false (regHi1 r) false
  | .jmpInd t | .callInd t =>
    let (x, b) := rmRexXB t
    rexByte? false false x b false
  | .bmi2Shift .. | .rorx .. | .mulx ..
  | .jcc8 .. | .jcc32 .. | .jmp8 .. | .jmp32 .. | .call32 .. | .ret | .nop .. => none

/-! ## Well-Formedness Predicate `WfM0` -/

def WfMemAddr : ResolvedMemAddr → Prop
  | .baseDisp base .none => base ≠ .rbp ∧ base ≠ .r13
  | .baseDisp _ _ => True
  | .sib base idx _ disp => idx ≠ .rsp ∧ (disp = .none → base ≠ .rbp ∧ base ≠ .r13)
  | .idxOnly idx _ _ => idx ≠ .rsp
  | .ripRel _ => True

def WfRm : ResolvedRm → Prop
  | .reg _ => True
  | .mem a => WfMemAddr a

def WfOperand (w : Width) : ResolvedOperand → Prop
  | .reg _ => True
  | .mem a => WfMemAddr a
  | .imm v => (w = .W8 → v.toNat < 256) ∧ (w = .W16 → v.toNat < 65536)

/-- Well-formedness invariant on `ResolvedInstr` guaranteeing
`decode (encodeResolved i ++ rest) = some (i, rest)`. -/
def WfM0 : ResolvedInstr → Prop
  | .alu _ w dst src =>
    WfRm dst ∧ WfOperand w src ∧ (dst.isMem → src.isMem = false)
  | .unary _ _ dst | .incDec _ _ dst | .shift _ _ dst _ => WfRm dst
  | .doubleShift _ w dst _ _ => w ≠ .W8 ∧ WfRm dst
  | .bmi2Shift _ w _ src1 _ => (w = .W32 ∨ w = .W64) ∧ WfRm src1
  | .bitcnt _ w _ src => w ≠ .W8 ∧ WfRm src
  | .adcCarry _ w _ src => (w = .W32 ∨ w = .W64) ∧ WfRm src
  | .mov w dst src =>
    WfRm dst ∧ WfOperand w src ∧ (dst.isMem → src.isMem = false)
  | .movAbs _ imm => fitsImm32 imm = false
  | .movsx wDst wSrc _ src =>
    ((wSrc = .W8 ∧ wDst ≠ .W8) ∨
     (wSrc = .W16 ∧ (wDst = .W32 ∨ wDst = .W64)) ∨
     (wSrc = .W32 ∧ wDst = .W64)) ∧ WfRm src
  | .movzx wDst wSrc _ src =>
    ((wSrc = .W8 ∧ wDst ≠ .W8) ∨
     (wSrc = .W16 ∧ (wDst = .W32 ∨ wDst = .W64))) ∧ WfRm src
  | .setcc _ dst => WfRm dst
  | .cmovcc w _ _ src => w ≠ .W8 ∧ WfRm src
  | .lea w _ src => w ≠ .W8 ∧ WfMemAddr src
  | .test w a b => WfRm a ∧ WfOperand w b ∧ b.isMem = false
  | .imul2 w _ src => w ≠ .W8 ∧ WfOperand w src
  | .bswap w _ => w = .W32 ∨ w = .W64
  | .rorx w _ src _ => (w = .W32 ∨ w = .W64) ∧ WfRm src
  | .mulx w _ _ src => (w = .W32 ∨ w = .W64) ∧ WfRm src
  | .jmpInd target | .callInd target => WfRm target
  | .push _ | .pop _
  | .jcc8 .. | .jcc32 .. | .jmp8 .. | .jmp32 .. | .call32 .. | .ret | .nop .. => True

/-! ## Conversion Back to `Kraken.X64.Instr` -/

def toKrakenDisp : ResolvedDisp → ConstExpr
  | .none => .int64 0
  | .disp8 d => .int64 (Int64.ofBitVec (d.signExtend 64))
  | .disp32 d => .int64 (Int64.ofBitVec (d.signExtend 64))

def toKrakenAddr : ResolvedMemAddr → AddrExpr
  | .baseDisp base disp => { base := some (.reg base), idx := none, disp := toKrakenDisp disp }
  | .sib base idx sc disp =>
    { base := some (.reg base), idx := some ⟨idx, sc⟩, disp := toKrakenDisp disp }
  | .idxOnly idx sc disp32 =>
    { base := none, idx := some ⟨idx, sc⟩, disp := .int64 (Int64.ofBitVec (disp32.signExtend 64)) }
  | .ripRel disp32 =>
    { base := some .rip, idx := none, disp := .int64 (Int64.ofBitVec (disp32.signExtend 64)) }

def toKrakenRm (w : Width) : ResolvedRm → RegOrMem w
  | .reg r => .reg (.low r w)
  | .mem a => .mem (toKrakenAddr a)

def toKrakenOpd (w : Width) : ResolvedOperand → Operand w
  | .reg r => .reg (.low r w)
  | .mem a => .mem (toKrakenAddr a)
  | .imm v =>
    let imm64 : BitVec 64 := match w with
      | .W8 => (v.truncate 8).signExtend 64
      | .W16 => (v.truncate 16).signExtend 64
      | .W32 | .W64 => v.signExtend 64
    .imm (.int64 (Int64.ofBitVec imm64))

def toKrakenCnt : ResolvedShiftCount → ShiftCountExpr
  | .cl => .cl
  | .imm8 v => .imm8 (.int64 (Int64.ofNat v.toNat))

def toKrakenTarget : ResolvedRm → RelRegOrMem
  | .reg r => .reg (.low r .W64)
  | .mem a => .mem (toKrakenAddr a)

/-- Convert a `ResolvedInstr` back into a `Kraken.X64.Instr` (`.W64` address size). -/
def ResolvedInstr.toKraken : ResolvedInstr → Instr
  | .alu k w dst src =>
    let d := toKrakenRm w dst; let s := toKrakenOpd w src
    .regular .W64 w <| match k with
      | .add => .add d s | .or => .or d s | .adc => .adc d s | .sbb => .sbb d s
      | .and => .and d s | .sub => .sub d s | .xor => .xor d s | .cmp => .cmp d s
  | .unary k w dst =>
    let d := toKrakenRm w dst
    .regular .W64 w <| match k with
      | .not => .not d | .neg => .neg d | .mul => .mul d
      | .imul1 => .imul1 d | .div => .div d | .idiv => .idiv d
  | .incDec k w dst =>
    let d := toKrakenRm w dst
    .regular .W64 w <| match k with | .inc => .inc d | .dec => .dec d
  | .shift k w dst cnt =>
    let d := toKrakenRm w dst; let c := toKrakenCnt cnt
    .regular .W64 w <| match k with
      | .rol => .rol d c | .ror => .ror d c
      | .shl => .shl d c | .shr => .shr d c | .sar => .sar d c
  | .doubleShift k w dst src cnt =>
    let d := toKrakenRm w dst; let s := .low src w; let c := toKrakenCnt cnt
    .regular .W64 w <| match k with | .shld => .shld d s c | .shrd => .shrd d s c
  | .bmi2Shift k w dst src1 src2 =>
    let d := .low dst w; let s1 := toKrakenRm w src1; let s2 := .low src2 w
    .regular .W64 w <| match k with
      | .shlx => .shlx d s1 s2 | .sarx => .sarx d s1 s2 | .shrx => .shrx d s1 s2
  | .bitcnt k w dst src =>
    let d := .low dst w; let s := toKrakenRm w src
    .regular .W64 w <| match k with
      | .popcnt => .popcnt d s | .tzcnt => .tzcnt d s | .lzcnt => .lzcnt d s
  | .adcCarry k w dst src =>
    let d := .low dst w; let s := toKrakenRm w src
    .regular .W64 w <| match k with | .adcx => .adcx d s | .adox => .adox d s
  | .mov w dst src => .regular .W64 w (.mov (toKrakenRm w dst) (toKrakenOpd w src))
  | .movAbs dst imm =>
    .regular .W64 .W64 (.mov (.reg (.low dst .W64)) (.imm (.int64 (Int64.ofBitVec imm))))
  | .movsx wDst wSrc dst src =>
    .regular .W64 wDst (.movsx (.reg (.low dst wDst)) (toKrakenRm wSrc src))
  | .movzx wDst wSrc dst src =>
    .regular .W64 wDst (.movzx (.reg (.low dst wDst)) (toKrakenRm wSrc src))
  | .setcc cc dst => .regular .W64 .W8 (.setcc cc (toKrakenRm .W8 dst))
  | .cmovcc w cc dst src => .regular .W64 w (.cmovcc cc (.low dst w) (toKrakenRm w src))
  | .lea w dst src => .regular .W64 w (.lea (.low dst w) (toKrakenAddr src))
  | .test w a b => .regular .W64 w (.test (toKrakenRm w a) (toKrakenOpd w b))
  | .imul2 w dst src => .regular .W64 w (.imul none (.reg (.low dst w)) (toKrakenOpd w src))
  | .bswap w dst => .regular .W64 w (.bswap (.low dst w))
  | .rorx w dst src imm =>
    .regular .W64 w (.rorx (.low dst w) (toKrakenRm w src) (.int64 (Int64.ofNat imm.toNat)))
  | .mulx w hi lo src =>
    .regular .W64 w (.mulx (.low hi w) (.low lo w) (toKrakenRm w src))
  | .jcc8 cc rel => .regular .W64 .W64 (.jcc cc s!"rel8:{rel.toNat}")
  | .jcc32 cc rel => .regular .W64 .W64 (.jcc cc s!"rel32:{rel.toNat}")
  | .jmp8 rel => .regular .W64 .W64 (.jmp (.rel (.int64 (Int64.ofBitVec (rel.signExtend 64)))))
  | .jmp32 rel => .regular .W64 .W64 (.jmp (.rel (.int64 (Int64.ofBitVec (rel.signExtend 64)))))
  | .jmpInd t => .regular .W64 .W64 (.jmp (toKrakenTarget t))
  | .call32 rel =>
    .regular .W64 .W64 (.call (.rel (.int64 (Int64.ofBitVec (rel.signExtend 64)))))
  | .callInd t => .regular .W64 .W64 (.call (toKrakenTarget t))
  | .push r => .regular .W64 .W64 (.push (.reg (.low r .W64)))
  | .pop r => .regular .W64 .W64 (.pop (.reg (.low r .W64)))
  | .ret => .regular .W64 .W64 .ret
  | .nop len => .regular .W64 .W64 (.nop len.bytes)

end LeanQbe.T.Amd64.Asm