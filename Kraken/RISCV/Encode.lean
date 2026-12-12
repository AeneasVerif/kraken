module

public import Kraken.RISCV.Decode
public import Kraken.RISCV.Semantics

@[expose] public section

namespace Kraken.RISCV

/-!
# RISC-V Machine-Code Encoder & Kernel Round-Trip Proof

Provides label/constant-expression resolution (`resolveConst`, `resolveInstr`), canonical
immediate range checkers, 32-bit instruction encoding (`encode32`), and the kernel-checked
round-trip theorem `decode32_encode32` (`<= std3`, zero `bv_decide`, zero `native_decide`).
-/

/-! ## Constant-Expression & Instruction Resolution -/

/-- Evaluate a `ConstExpr` under ambient `Labels` and instruction byte span `p`. -/
def resolveConst [Kraken.Labels] (p : Std.Rco Int64) (c : ConstExpr) : Int64 :=
  c.interp! p

/-- Resolve a PC-relative branch or `JAL` target to its byte offset relative to `p.lower`. -/
def resolveBranchOffset [Kraken.Labels] (p : Std.Rco Int64) (target : ConstExpr) : Int64 :=
  target.evalBranchTarget p - p.lower

/-- Resolve the offset expression of a `MemExpr` to an `.int64` literal. -/
def resolveMemExpr [Kraken.Labels] (p : Std.Rco Int64) (m : MemExpr) : MemExpr :=
  { base := m.base, offset := .int64 (resolveConst p m.offset) }

/-- Replace every `ConstExpr` in an `Operation` with its resolved `.int64` literal. -/
def resolveOp [Kraken.Labels] (p : Std.Rco Int64) (op : Operation) : Operation :=
  match op with
  | .LUI rd imm            => .LUI rd (.int64 (resolveConst p imm))
  | .AUIPC rd imm          => .AUIPC rd (.int64 (resolveConst p imm))
  | .JAL rd target         => .JAL rd (.int64 (resolveBranchOffset p target))
  | .JALR rd rs1 offset    => .JALR rd rs1 (.int64 (resolveConst p offset))
  | .BEQ rs1 rs2 target    => .BEQ rs1 rs2 (.int64 (resolveBranchOffset p target))
  | .BNE rs1 rs2 target    => .BNE rs1 rs2 (.int64 (resolveBranchOffset p target))
  | .BLT rs1 rs2 target    => .BLT rs1 rs2 (.int64 (resolveBranchOffset p target))
  | .BGE rs1 rs2 target    => .BGE rs1 rs2 (.int64 (resolveBranchOffset p target))
  | .BLTU rs1 rs2 target   => .BLTU rs1 rs2 (.int64 (resolveBranchOffset p target))
  | .BGEU rs1 rs2 target   => .BGEU rs1 rs2 (.int64 (resolveBranchOffset p target))
  | .LB rd src             => .LB rd (resolveMemExpr p src)
  | .LH rd src             => .LH rd (resolveMemExpr p src)
  | .LW rd src             => .LW rd (resolveMemExpr p src)
  | .LD rd src             => .LD rd (resolveMemExpr p src)
  | .LBU rd src            => .LBU rd (resolveMemExpr p src)
  | .LHU rd src            => .LHU rd (resolveMemExpr p src)
  | .LWU rd src            => .LWU rd (resolveMemExpr p src)
  | .SB rs2 dst            => .SB rs2 (resolveMemExpr p dst)
  | .SH rs2 dst            => .SH rs2 (resolveMemExpr p dst)
  | .SW rs2 dst            => .SW rs2 (resolveMemExpr p dst)
  | .SD rs2 dst            => .SD rs2 (resolveMemExpr p dst)
  | .ADDI rd rs1 imm       => .ADDI rd rs1 (.int64 (resolveConst p imm))
  | .SLTI rd rs1 imm       => .SLTI rd rs1 (.int64 (resolveConst p imm))
  | .SLTIU rd rs1 imm      => .SLTIU rd rs1 (.int64 (resolveConst p imm))
  | .XORI rd rs1 imm       => .XORI rd rs1 (.int64 (resolveConst p imm))
  | .ORI rd rs1 imm        => .ORI rd rs1 (.int64 (resolveConst p imm))
  | .ANDI rd rs1 imm       => .ANDI rd rs1 (.int64 (resolveConst p imm))
  | .ADDIW rd rs1 imm      => .ADDIW rd rs1 (.int64 (resolveConst p imm))
  | other                  => other

/-- Replace every `ConstExpr` in an `Instr` with its resolved `.int64` literal. -/
def resolveInstr [Kraken.Labels] (p : Std.Rco Int64) (ins : Instr) : Instr :=
  ⟨resolveOp p ins.op⟩

/-! ## Canonical Immediate Range Checkers & 32-Bit Encoder -/

/-- Canonical 12-bit signed immediate range `[-2048, 2047]` (I-type and S-type). -/
def fitsSigned12 (i : Int64) : Bool :=
  decide (-(2 ^ 11 : Int) ≤ i.toInt) && decide (i.toInt < (2 ^ 11 : Int))

/-- Canonical 13-bit signed even branch offset range `[-4096, 4094]` (B-type). -/
def fitsBranch13 (i : Int64) : Bool :=
  decide (-(2 ^ 12 : Int) ≤ i.toInt) && decide (i.toInt < (2 ^ 12 : Int)) &&
  decide (i.toInt % 2 = 0)

/-- Canonical 21-bit signed even jump offset range `[-1048576, 1048574]` (J-type). -/
def fitsJal21 (i : Int64) : Bool :=
  decide (-(2 ^ 20 : Int) ≤ i.toInt) && decide (i.toInt < (2 ^ 20 : Int)) &&
  decide (i.toInt % 2 = 0)

/-- Canonical unshifted 20-bit upper immediate range `[0, 2^20 - 1]` (U-type), matching `rvImmU`. -/
def fitsImm20 (i : Int64) : Bool :=
  decide ((0 : Int) ≤ i.toInt) && decide (i.toInt < (2 ^ 20 : Int))

def encodeImm12 : ConstExpr → Option (BitVec 12)
  | .int64 i => if fitsSigned12 i then some (i.toBitVec.extractLsb' 0 12) else none
  | _        => none

def encodeBranch13 : ConstExpr → Option (BitVec 13)
  | .int64 i => if fitsBranch13 i then some (i.toBitVec.extractLsb' 0 13) else none
  | _        => none

def encodeJal21 : ConstExpr → Option (BitVec 21)
  | .int64 i => if fitsJal21 i then some (i.toBitVec.extractLsb' 0 21) else none
  | _        => none

def encodeImm20 : ConstExpr → Option (BitVec 20)
  | .int64 i => if fitsImm20 i then some (i.toBitVec.extractLsb' 0 20) else none
  | _        => none

/-- Encode a canonical `Instr` (with resolved `.int64` immediates in exact format range) into a
32-bit RISC-V instruction word under integer width `x`. Returns `none` on unresolved expressions,
out-of-range immediates/shifts, or RV64-only operations when `x = .RV32`. -/
def encode32 (x : Xlen) (ins : Instr) : Option (BitVec 32) :=
  match ins.op with
  -- Upper immediates
  | .LUI rd imm =>
    (encodeImm20 imm).map fun imm20 => encU imm20 rd.toBitVec5 opLui
  | .AUIPC rd imm =>
    (encodeImm20 imm).map fun imm20 => encU imm20 rd.toBitVec5 opAuipc
  -- Unconditional jumps
  | .JAL rd target =>
    (encodeJal21 target).map fun imm21 => encJ imm21 rd.toBitVec5
  | .JALR rd rs1 offset =>
    (encodeImm12 offset).map fun imm12 => encI imm12 rs1.toBitVec5 0#3 rd.toBitVec5 opJalr
  -- Conditional branches
  | .BEQ rs1 rs2 target =>
    (encodeBranch13 target).map fun imm13 => encB imm13 rs2.toBitVec5 rs1.toBitVec5 0#3
  | .BNE rs1 rs2 target =>
    (encodeBranch13 target).map fun imm13 => encB imm13 rs2.toBitVec5 rs1.toBitVec5 1#3
  | .BLT rs1 rs2 target =>
    (encodeBranch13 target).map fun imm13 => encB imm13 rs2.toBitVec5 rs1.toBitVec5 4#3
  | .BGE rs1 rs2 target =>
    (encodeBranch13 target).map fun imm13 => encB imm13 rs2.toBitVec5 rs1.toBitVec5 5#3
  | .BLTU rs1 rs2 target =>
    (encodeBranch13 target).map fun imm13 => encB imm13 rs2.toBitVec5 rs1.toBitVec5 6#3
  | .BGEU rs1 rs2 target =>
    (encodeBranch13 target).map fun imm13 => encB imm13 rs2.toBitVec5 rs1.toBitVec5 7#3
  -- Loads
  | .LB rd src =>
    (encodeImm12 src.offset).map fun imm12 => encI imm12 src.base.toBitVec5 0#3 rd.toBitVec5 opLoad
  | .LH rd src =>
    (encodeImm12 src.offset).map fun imm12 => encI imm12 src.base.toBitVec5 1#3 rd.toBitVec5 opLoad
  | .LW rd src =>
    (encodeImm12 src.offset).map fun imm12 => encI imm12 src.base.toBitVec5 2#3 rd.toBitVec5 opLoad
  | .LD rd src =>
    match x with
    | .RV32 => none
    | .RV64 =>
      (encodeImm12 src.offset).map fun imm12 => encI imm12 src.base.toBitVec5 3#3 rd.toBitVec5 opLoad
  | .LBU rd src =>
    (encodeImm12 src.offset).map fun imm12 => encI imm12 src.base.toBitVec5 4#3 rd.toBitVec5 opLoad
  | .LHU rd src =>
    (encodeImm12 src.offset).map fun imm12 => encI imm12 src.base.toBitVec5 5#3 rd.toBitVec5 opLoad
  | .LWU rd src =>
    match x with
    | .RV32 => none
    | .RV64 =>
      (encodeImm12 src.offset).map fun imm12 => encI imm12 src.base.toBitVec5 6#3 rd.toBitVec5 opLoad
  -- Stores
  | .SB rs2 dst =>
    (encodeImm12 dst.offset).map fun imm12 => encS imm12 rs2.toBitVec5 dst.base.toBitVec5 0#3 opStore
  | .SH rs2 dst =>
    (encodeImm12 dst.offset).map fun imm12 => encS imm12 rs2.toBitVec5 dst.base.toBitVec5 1#3 opStore
  | .SW rs2 dst =>
    (encodeImm12 dst.offset).map fun imm12 => encS imm12 rs2.toBitVec5 dst.base.toBitVec5 2#3 opStore
  | .SD rs2 dst =>
    match x with
    | .RV32 => none
    | .RV64 =>
      (encodeImm12 dst.offset).map fun imm12 => encS imm12 rs2.toBitVec5 dst.base.toBitVec5 3#3 opStore
  -- Integer register-immediate
  | .ADDI rd rs1 imm =>
    (encodeImm12 imm).map fun imm12 => encI imm12 rs1.toBitVec5 0#3 rd.toBitVec5 opImm
  | .SLTI rd rs1 imm =>
    (encodeImm12 imm).map fun imm12 => encI imm12 rs1.toBitVec5 2#3 rd.toBitVec5 opImm
  | .SLTIU rd rs1 imm =>
    (encodeImm12 imm).map fun imm12 => encI imm12 rs1.toBitVec5 3#3 rd.toBitVec5 opImm
  | .XORI rd rs1 imm =>
    (encodeImm12 imm).map fun imm12 => encI imm12 rs1.toBitVec5 4#3 rd.toBitVec5 opImm
  | .ORI rd rs1 imm =>
    (encodeImm12 imm).map fun imm12 => encI imm12 rs1.toBitVec5 6#3 rd.toBitVec5 opImm
  | .ANDI rd rs1 imm =>
    (encodeImm12 imm).map fun imm12 => encI imm12 rs1.toBitVec5 7#3 rd.toBitVec5 opImm
  | .SLLI rd rs1 shamt =>
    match x with
    | .RV32 =>
      if shamt < 32 then some (encI (0#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
      else none
    | .RV64 =>
      if shamt < 64 then some (encI (0#6 ++ BitVec.ofNat 6 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
      else none
  | .SRLI rd rs1 shamt =>
    match x with
    | .RV32 =>
      if shamt < 32 then some (encI (0#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
      else none
    | .RV64 =>
      if shamt < 64 then some (encI (0#6 ++ BitVec.ofNat 6 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
      else none
  | .SRAI rd rs1 shamt =>
    match x with
    | .RV32 =>
      if shamt < 32 then
        some (encI (0b0100000#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
      else none
    | .RV64 =>
      if shamt < 64 then
        some (encI (0b010000#6 ++ BitVec.ofNat 6 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
      else none
  -- Integer register-immediate 32-bit (RV64I only)
  | .ADDIW rd rs1 imm =>
    match x with
    | .RV32 => none
    | .RV64 => (encodeImm12 imm).map fun imm12 => encI imm12 rs1.toBitVec5 0#3 rd.toBitVec5 opImm32
  | .SLLIW rd rs1 shamt =>
    match x with
    | .RV32 => none
    | .RV64 =>
      if shamt < 32 then some (encI (0#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm32)
      else none
  | .SRLIW rd rs1 shamt =>
    match x with
    | .RV32 => none
    | .RV64 =>
      if shamt < 32 then some (encI (0#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm32)
      else none
  | .SRAIW rd rs1 shamt =>
    match x with
    | .RV32 => none
    | .RV64 =>
      if shamt < 32 then
        some (encI (0b0100000#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm32)
      else none
  -- Integer register-register
  | .ADD  rd rs1 rs2 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 0#3 rd.toBitVec5 opReg)
  | .SUB  rd rs1 rs2 => some (encR 0b0100000#7 rs2.toBitVec5 rs1.toBitVec5 0#3 rd.toBitVec5 opReg)
  | .SLL  rd rs1 rs2 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 1#3 rd.toBitVec5 opReg)
  | .SLT  rd rs1 rs2 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 2#3 rd.toBitVec5 opReg)
  | .SLTU rd rs1 rs2 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 3#3 rd.toBitVec5 opReg)
  | .XOR  rd rs1 rs2 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
  | .SRL  rd rs1 rs2 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg)
  | .SRA  rd rs1 rs2 => some (encR 0b0100000#7 rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg)
  | .OR   rd rs1 rs2 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 6#3 rd.toBitVec5 opReg)
  | .AND  rd rs1 rs2 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 7#3 rd.toBitVec5 opReg)
  -- Integer register-register 32-bit (RV64I only)
  | .ADDW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 0#3 rd.toBitVec5 opReg32)
  | .SUBW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 0b0100000#7 rs2.toBitVec5 rs1.toBitVec5 0#3 rd.toBitVec5 opReg32)
  | .SLLW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 1#3 rd.toBitVec5 opReg32)
  | .SRLW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 0#7         rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg32)
  | .SRAW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 0b0100000#7 rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg32)
  -- M extension
  | .MUL    rd rs1 rs2 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 0#3 rd.toBitVec5 opReg)
  | .MULH   rd rs1 rs2 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 1#3 rd.toBitVec5 opReg)
  | .MULHSU rd rs1 rs2 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 2#3 rd.toBitVec5 opReg)
  | .MULHU  rd rs1 rs2 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 3#3 rd.toBitVec5 opReg)
  | .DIV    rd rs1 rs2 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
  | .DIVU   rd rs1 rs2 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg)
  | .REM    rd rs1 rs2 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 6#3 rd.toBitVec5 opReg)
  | .REMU   rd rs1 rs2 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 7#3 rd.toBitVec5 opReg)
  -- M extension 32-bit (RV64M only)
  | .MULW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 0#3 rd.toBitVec5 opReg32)
  | .DIVW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg32)
  | .DIVUW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg32)
  | .REMW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 6#3 rd.toBitVec5 opReg32)
  | .REMUW rd rs1 rs2 =>
    match x with
    | .RV32 => none
    | .RV64 => some (encR 1#7 rs2.toBitVec5 rs1.toBitVec5 7#3 rd.toBitVec5 opReg32)
  -- Zbb / Zba / Zbs / Zbkb / Zbkc / Zicond extensions (encoded via `encode32With`)
  | .ANDN _ _ _ | .ORN _ _ _ | .XNOR _ _ _
  | .CLZ _ _ | .CTZ _ _ | .CPOP _ _
  | .MAX _ _ _ | .MAXU _ _ _ | .MIN _ _ _ | .MINU _ _ _
  | .SEXT_B _ _ | .SEXT_H _ _ | .ZEXT_H _ _
  | .ROL _ _ _ | .ROR _ _ _ | .RORI _ _ _ | .ORC_B _ _ | .REV8 _ _
  | .SH1ADD _ _ _ | .SH2ADD _ _ _ | .SH3ADD _ _ _
  | .BCLR _ _ _ | .BEXT _ _ _ | .BINV _ _ _ | .BSET _ _ _
  | .BCLRI _ _ _ | .BEXTI _ _ _ | .BINVI _ _ _ | .BSETI _ _ _
  | .BREV8 _ _ | .ZIP _ _ | .UNZIP _ _ | .PACK _ _ _ | .PACKH _ _ _
  | .CLMUL _ _ _ | .CLMULH _ _ _
  | .CZERO_EQZ _ _ _ | .CZERO_NEZ _ _ _ => none
  -- Memory ordering and environment
  | .FENCE pred succ => some (encI (0#4 ++ (pred ++ succ)) 0#5 0#3 0#5 opMiscMem)
  | .FENCE_I         => some 0x0000100f#32
  | .ECALL           => some 0x00000073#32
  | .EBREAK          => some 0x00100073#32
  -- A extension (32-bit word atomics, aq=0, rl=0)
  | .LR_W rd rs1 => some (encR (0b00010#5 ++ 0#2) 0#5 rs1.toBitVec5 2#3 rd.toBitVec5 opAmo)
  | .SC_W rd rs1 rs2 => some (encR (0b00011#5 ++ 0#2) rs2.toBitVec5 rs1.toBitVec5 2#3 rd.toBitVec5 opAmo)
  | .AMO_W amo rd rs1 rs2 =>
    let f5 : BitVec 5 := match amo with
      | .swap => 0b00001#5 | .add => 0b00000#5 | .xor => 0b00100#5
      | .and  => 0b01100#5 | .or  => 0b01000#5 | .min => 0b10000#5
      | .max  => 0b10100#5 | .minu => 0b11000#5 | .maxu => 0b11100#5
    some (encR (f5 ++ 0#2) rs2.toBitVec5 rs1.toBitVec5 2#3 rd.toBitVec5 opAmo)
  -- Zicsr extension
  | .CSRRW rd rs1 csr => some (encI csr rs1.toBitVec5 1#3 rd.toBitVec5 opSystem)
  | .CSRRS rd rs1 csr => some (encI csr rs1.toBitVec5 2#3 rd.toBitVec5 opSystem)
  | .CSRRC rd rs1 csr => some (encI csr rs1.toBitVec5 3#3 rd.toBitVec5 opSystem)
  | .CSRRWI rd uimm csr =>
    if uimm < 32 then some (encI csr (BitVec.ofNat 5 uimm) 5#3 rd.toBitVec5 opSystem) else none
  | .CSRRSI rd uimm csr =>
    if uimm < 32 then some (encI csr (BitVec.ofNat 5 uimm) 6#3 rd.toBitVec5 opSystem) else none
  | .CSRRCI rd uimm csr =>
    if uimm < 32 then some (encI csr (BitVec.ofNat 5 uimm) 7#3 rd.toBitVec5 opSystem) else none
  -- Machine-mode privileged & Bao1x cache-management
  | .MRET        => some 0x30200073#32
  | .WFI         => some 0x10500073#32
  | .CFLUSH_D_L1 => some 0x0000500f#32

/-- Encode a 32-bit `Zbb` bit-manipulation instruction under integer width `x`
(RISC-V Bitmanip Spec v1.0). -/
def encode32Zbb (x : Xlen) (ins : Instr) : Option (BitVec 32) :=
  match ins.op with
  | .XNOR rd rs1 rs2 => some (encR 0b0100000#7 rs2.toBitVec5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
  | .ORN  rd rs1 rs2 => some (encR 0b0100000#7 rs2.toBitVec5 rs1.toBitVec5 6#3 rd.toBitVec5 opReg)
  | .ANDN rd rs1 rs2 => some (encR 0b0100000#7 rs2.toBitVec5 rs1.toBitVec5 7#3 rd.toBitVec5 opReg)
  | .MIN  rd rs1 rs2 => some (encR 0b0000101#7 rs2.toBitVec5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
  | .MINU rd rs1 rs2 => some (encR 0b0000101#7 rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg)
  | .MAX  rd rs1 rs2 => some (encR 0b0000101#7 rs2.toBitVec5 rs1.toBitVec5 6#3 rd.toBitVec5 opReg)
  | .MAXU rd rs1 rs2 => some (encR 0b0000101#7 rs2.toBitVec5 rs1.toBitVec5 7#3 rd.toBitVec5 opReg)
  | .ROL  rd rs1 rs2 => some (encR 0b0110000#7 rs2.toBitVec5 rs1.toBitVec5 1#3 rd.toBitVec5 opReg)
  | .ROR  rd rs1 rs2 => some (encR 0b0110000#7 rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg)
  | .ZEXT_H rd rs1 =>
    match x with
    | .RV32 => some (encR 0b0000100#7 0#5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
    | .RV64 => some (encR 0b0000100#7 0#5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg32)
  | .CLZ    rd rs1 => some (encI 0x600#12 rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
  | .CTZ    rd rs1 => some (encI 0x601#12 rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
  | .CPOP   rd rs1 => some (encI 0x602#12 rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
  | .SEXT_B rd rs1 => some (encI 0x604#12 rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
  | .SEXT_H rd rs1 => some (encI 0x605#12 rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
  | .ORC_B  rd rs1 => some (encI 0x287#12 rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
  | .REV8   rd rs1 =>
    match x with
    | .RV32 => some (encI 0x698#12 rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
    | .RV64 => some (encI 0x6B8#12 rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
  | .RORI rd rs1 shamt =>
    match x with
    | .RV32 =>
      if shamt < 32 then
        some (encI (0b0110000#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
      else none
    | .RV64 =>
      if shamt < 64 then
        some (encI (0b011000#6 ++ BitVec.ofNat 6 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
      else none
  | _ => none

/-- Encode a 32-bit `Zba` address-generation instruction (`SH1ADD`, `SH2ADD`, `SH3ADD`). -/
def encode32Zba (ins : Instr) : Option (BitVec 32) :=
  match ins.op with
  | .SH1ADD rd rs1 rs2 => some (encR 0b0010000#7 rs2.toBitVec5 rs1.toBitVec5 2#3 rd.toBitVec5 opReg)
  | .SH2ADD rd rs1 rs2 => some (encR 0b0010000#7 rs2.toBitVec5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
  | .SH3ADD rd rs1 rs2 => some (encR 0b0010000#7 rs2.toBitVec5 rs1.toBitVec5 6#3 rd.toBitVec5 opReg)
  | _ => none

/-- Encode a 32-bit `Zbs` single-bit instruction under integer width `x`. -/
def encode32Zbs (x : Xlen) (ins : Instr) : Option (BitVec 32) :=
  match ins.op with
  | .BSET rd rs1 rs2 => some (encR 0b0010100#7 rs2.toBitVec5 rs1.toBitVec5 1#3 rd.toBitVec5 opReg)
  | .BCLR rd rs1 rs2 => some (encR 0b0100100#7 rs2.toBitVec5 rs1.toBitVec5 1#3 rd.toBitVec5 opReg)
  | .BINV rd rs1 rs2 => some (encR 0b0110100#7 rs2.toBitVec5 rs1.toBitVec5 1#3 rd.toBitVec5 opReg)
  | .BEXT rd rs1 rs2 => some (encR 0b0100100#7 rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg)
  | .BSETI rd rs1 shamt =>
    match x with
    | .RV32 =>
      if shamt < 32 then some (encI (0b0010100#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
      else none
    | .RV64 =>
      if shamt < 64 then some (encI (0b001010#6 ++ BitVec.ofNat 6 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
      else none
  | .BCLRI rd rs1 shamt =>
    match x with
    | .RV32 =>
      if shamt < 32 then some (encI (0b0100100#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
      else none
    | .RV64 =>
      if shamt < 64 then some (encI (0b010010#6 ++ BitVec.ofNat 6 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
      else none
  | .BINVI rd rs1 shamt =>
    match x with
    | .RV32 =>
      if shamt < 32 then some (encI (0b0110100#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
      else none
    | .RV64 =>
      if shamt < 64 then some (encI (0b011010#6 ++ BitVec.ofNat 6 shamt) rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
      else none
  | .BEXTI rd rs1 shamt =>
    match x with
    | .RV32 =>
      if shamt < 32 then some (encI (0b0100100#7 ++ BitVec.ofNat 5 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
      else none
    | .RV64 =>
      if shamt < 64 then some (encI (0b010010#6 ++ BitVec.ofNat 6 shamt) rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
      else none
  | _ => none

/-- Encode a 32-bit `Zbkb` bitmanip-for-crypto instruction under integer width `x`.
Note: on RV32, `PACK rd rs1 x0` canonically encodes/decodes as `ZEXT_H rd rs1`. -/
def encode32Zbkb (x : Xlen) (ins : Instr) : Option (BitVec 32) :=
  match ins.op with
  | .ZEXT_H rd rs1 =>
    match x with
    | .RV32 => some (encR 0b0000100#7 0#5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
    | .RV64 => none
  | .PACK rd rs1 rs2 =>
    match x with
    | .RV32 =>
      if rs2 == .x0 then none
      else some (encR 0b0000100#7 rs2.toBitVec5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
    | .RV64 => some (encR 0b0000100#7 rs2.toBitVec5 rs1.toBitVec5 4#3 rd.toBitVec5 opReg)
  | .PACKH rd rs1 rs2 => some (encR 0b0000100#7 rs2.toBitVec5 rs1.toBitVec5 7#3 rd.toBitVec5 opReg)
  | .BREV8 rd rs1     => some (encI 0x687#12 rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
  | .ZIP rd rs1 =>
    match x with
    | .RV32 => some (encI 0x08F#12 rs1.toBitVec5 1#3 rd.toBitVec5 opImm)
    | .RV64 => none
  | .UNZIP rd rs1 =>
    match x with
    | .RV32 => some (encI 0x08F#12 rs1.toBitVec5 5#3 rd.toBitVec5 opImm)
    | .RV64 => none
  | _ => none

/-- Encode a 32-bit `Zbkc` carryless-multiply instruction (`CLMUL`, `CLMULH`). -/
def encode32Zbkc (ins : Instr) : Option (BitVec 32) :=
  match ins.op with
  | .CLMUL  rd rs1 rs2 => some (encR 0b0000101#7 rs2.toBitVec5 rs1.toBitVec5 1#3 rd.toBitVec5 opReg)
  | .CLMULH rd rs1 rs2 => some (encR 0b0000101#7 rs2.toBitVec5 rs1.toBitVec5 3#3 rd.toBitVec5 opReg)
  | _ => none

/-- Encode a 32-bit `Zicond` conditional-zero instruction (`CZERO.EQZ`, `CZERO.NEZ`). -/
def encode32Zicond (ins : Instr) : Option (BitVec 32) :=
  match ins.op with
  | .CZERO_EQZ rd rs1 rs2 => some (encR 0b0000111#7 rs2.toBitVec5 rs1.toBitVec5 5#3 rd.toBitVec5 opReg)
  | .CZERO_NEZ rd rs1 rs2 => some (encR 0b0000111#7 rs2.toBitVec5 rs1.toBitVec5 7#3 rd.toBitVec5 opReg)
  | _ => none

/-- Configuration-aware 32-bit RISC-V encoder paired with `decode32With`. -/
def encode32With (cfg : Config) (ins : Instr) : Option (BitVec 32) :=
  (encode32 cfg.xlen ins) <|>
  (if cfg.hasZbb then encode32Zbb cfg.xlen ins else none) <|>
  (if cfg.hasZba then encode32Zba ins else none) <|>
  (if cfg.hasZbs then encode32Zbs cfg.xlen ins else none) <|>
  (if cfg.hasZbkb then encode32Zbkb cfg.xlen ins else none) <|>
  (if cfg.hasZbkc then encode32Zbkc ins else none) <|>
  (if cfg.hasZicond then encode32Zicond ins else none)

/-! ## Pure BitVec Field-Extraction Lemmas (`<= std3`, Zero `bv_decide`) -/

private theorem extract_append_lo {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' 0 n = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_append, hi]

private theorem extract_append_hi {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' n m = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hge : ¬(n + i < n) := by omega
  simp [BitVec.getLsbD_append, hi, hge]

private theorem extract_append_ge {m n s len : Nat} (a : BitVec m) (b : BitVec n) (hs : n ≤ s) :
    (a ++ b).extractLsb' s len = a.extractLsb' (s - n) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hge : ¬(s + i < n) := by omega
  have heq : s + i - n = s - n + i := by omega
  simp [BitVec.getLsbD_append, hi, hge, heq]

private theorem extract_append_lt {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (h : s + len ≤ n) :
    (a ++ b).extractLsb' s len = b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : s + i < n := by omega
  simp [BitVec.getLsbD_append, hi, hlt]

-- Format R extractions
private theorem rvOpcode_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encR f7 rs2 rs1 f3 rd op) = op := by
  unfold rvOpcode encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRd_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvRd (encR f7 rs2 rs1 f3 rd op) = rd := by
  unfold rvRd encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvFunct3_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvFunct3 (encR f7 rs2 rs1 f3 rd op) = f3 := by
  unfold rvFunct3 encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs1_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvRs1 (encR f7 rs2 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvRs2 (encR f7 rs2 rs1 f3 rd op) = rs2 := by
  unfold rvRs2 encR
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvFunct7_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvFunct7 (encR f7 rs2 rs1 f3 rd op) = f7 := by
  unfold rvFunct7 encR
  rw [extract_append_hi]

-- Format I extractions
private theorem rvOpcode_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encI imm12 rs1 f3 rd op) = op := by
  unfold rvOpcode encI
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRd_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvRd (encI imm12 rs1 f3 rd op) = rd := by
  unfold rvRd encI
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvFunct3_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvFunct3 (encI imm12 rs1 f3 rd op) = f3 := by
  unfold rvFunct3 encI
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs1_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvRs1 (encI imm12 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encI
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem extract_imm_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    (encI imm12 rs1 f3 rd op).extractLsb' 20 12 = imm12 := by
  unfold encI
  rw [extract_append_hi]

private theorem rvImmI_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvImmI (encI imm12 rs1 f3 rd op) = Int64.ofBitVec (imm12.signExtend 64) := by
  unfold rvImmI
  rw [extract_imm_encI]

private theorem rvFunct7_encI_shift5 (f7 : BitVec 7) (sh5 : BitVec 5) (rs1 : BitVec 5)
    (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    rvFunct7 (encI (f7 ++ sh5) rs1 f3 rd op) = f7 := by
  unfold rvFunct7 encI
  rw [extract_append_ge _ _ (by omega), extract_append_hi]

private theorem extract_sh5_encI (f7 : BitVec 7) (sh5 : BitVec 5) (rs1 : BitVec 5)
    (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    (encI (f7 ++ sh5) rs1 f3 rd op).extractLsb' 20 5 = sh5 := by
  unfold encI
  rw [extract_append_ge _ _ (by omega), extract_append_lo]

private theorem extract_f6_encI_shift6 (f6 : BitVec 6) (sh6 : BitVec 6) (rs1 : BitVec 5)
    (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    (encI (f6 ++ sh6) rs1 f3 rd op).extractLsb' 26 6 = f6 := by
  unfold encI
  rw [extract_append_ge _ _ (by omega), extract_append_hi]

private theorem extract_sh6_encI (f6 : BitVec 6) (sh6 : BitVec 6) (rs1 : BitVec 5)
    (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    (encI (f6 ++ sh6) rs1 f3 rd op).extractLsb' 20 6 = sh6 := by
  unfold encI
  rw [extract_append_ge _ _ (by omega), extract_append_lo]

private theorem extract_fence_fields (pred succ : BitVec 4) :
    let w := encI (0#4 ++ (pred ++ succ)) 0#5 0#3 0#5 opMiscMem
    w.extractLsb' 24 4 = pred ∧ w.extractLsb' 20 4 = succ := by
  refine ⟨?_, ?_⟩
  · unfold encI
    rw [extract_append_ge _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  · unfold encI
    rw [extract_append_ge _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

-- Format S extractions
private theorem rvOpcode_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    rvOpcode (encS imm12 rs2 rs1 f3 op) = op := by
  unfold rvOpcode encS
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvFunct3_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    rvFunct3 (encS imm12 rs2 rs1 f3 op) = f3 := by
  unfold rvFunct3 encS
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs1_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    rvRs1 (encS imm12 rs2 rs1 f3 op) = rs1 := by
  unfold rvRs1 encS
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    rvRs2 (encS imm12 rs2 rs1 f3 op) = rs2 := by
  unfold rvRs2 encS
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmS_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    rvImmS (encS imm12 rs2 rs1 f3 op) = Int64.ofBitVec (imm12.signExtend 64) := by
  unfold rvImmS encS
  have hhi : (imm12.extractLsb' 5 7 ++ (rs2 ++ (rs1 ++ (f3 ++
      (imm12.extractLsb' 0 5 ++ op))))).extractLsb' 25 7 = imm12.extractLsb' 5 7 := by
    rw [extract_append_hi]
  have hlo : (imm12.extractLsb' 5 7 ++ (rs2 ++ (rs1 ++ (f3 ++
      (imm12.extractLsb' 0 5 ++ op))))).extractLsb' 7 5 = imm12.extractLsb' 0 5 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  rw [hhi, hlo]
  have hjoin : imm12.extractLsb' 5 7 ++ imm12.extractLsb' 0 5 = imm12 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all <;> omega
  rw [hjoin]

-- Format B extractions
private theorem rvOpcode_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvOpcode (encB imm13 rs2 rs1 f3) = opBranch := by
  unfold rvOpcode encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvFunct3_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvFunct3 (encB imm13 rs2 rs1 f3) = f3 := by
  unfold rvFunct3 encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs1_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs1 (encB imm13 rs2 rs1 f3) = rs1 := by
  unfold rvRs1 encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs2 (encB imm13 rs2 rs1 f3) = rs2 := by
  unfold rvRs2 encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmB_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (h0 : imm13.getLsbD 0 = false) :
    rvImmB (encB imm13 rs2 rs1 f3) = Int64.ofBitVec (imm13.signExtend 64) := by
  unfold rvImmB encB
  have h12 : (imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 5 6 ++ (rs2 ++ (rs1 ++ (f3 ++
      (imm13.extractLsb' 1 4 ++ (imm13.extractLsb' 11 1 ++ opBranch))))))).extractLsb' 31 1 =
      imm13.extractLsb' 12 1 := by
    rw [extract_append_hi]
  have h5 : (imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 5 6 ++ (rs2 ++ (rs1 ++ (f3 ++
      (imm13.extractLsb' 1 4 ++ (imm13.extractLsb' 11 1 ++ opBranch))))))).extractLsb' 25 6 =
      imm13.extractLsb' 5 6 := by
    rw [extract_append_lt _ _ (by omega), extract_append_hi]
  have h1 : (imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 5 6 ++ (rs2 ++ (rs1 ++ (f3 ++
      (imm13.extractLsb' 1 4 ++ (imm13.extractLsb' 11 1 ++ opBranch))))))).extractLsb' 8 4 =
      imm13.extractLsb' 1 4 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_hi]
  have h11 : (imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 5 6 ++ (rs2 ++ (rs1 ++ (f3 ++
      (imm13.extractLsb' 1 4 ++ (imm13.extractLsb' 11 1 ++ opBranch))))))).extractLsb' 7 1 =
      imm13.extractLsb' 11 1 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  rw [h12, h11, h5, h1]
  have hjoin : imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 11 1 ++ (imm13.extractLsb' 5 6 ++
      (imm13.extractLsb' 1 4 ++ 0#1))) = imm13 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    by_cases h12' : j < 12
    · by_cases h11' : j < 11
      · by_cases h5' : j < 5
        · by_cases h1' : j < 1
          · have : j = 0 := by omega
            subst this; simpa [BitVec.getLsbD_eq_getElem] using h0
          · simp [h12', h11', h5', h1', show j - 1 < 4 by omega, show 1 + (j - 1) = j by omega]
        · simp [h12', h11', h5', show j - 5 < 6 by omega, show 5 + (j - 5) = j by omega]
      · have : j = 11 := by omega
        subst this; simp
    · have : j = 12 := by omega
      subst this; simp
  rw [hjoin]

-- Format U extractions
private theorem rvOpcode_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encU imm20 rd op) = op := by
  unfold rvOpcode encU
  rw [extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRd_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvRd (encU imm20 rd op) = rd := by
  unfold rvRd encU
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmU_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvImmU (encU imm20 rd op) = Int64.ofNat imm20.toNat := by
  unfold rvImmU encU
  rw [extract_append_hi]

-- Format J extractions
private theorem rvOpcode_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    rvOpcode (encJ imm21 rd) = opJal := by
  unfold rvOpcode encJ
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRd_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    rvRd (encJ imm21 rd) = rd := by
  unfold rvRd encJ
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmJ_encJ (imm21 : BitVec 21) (rd : BitVec 5) (h0 : imm21.getLsbD 0 = false) :
    rvImmJ (encJ imm21 rd) = Int64.ofBitVec (imm21.signExtend 64) := by
  unfold rvImmJ encJ
  have h20 : (imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 1 10 ++ (imm21.extractLsb' 11 1 ++
      (imm21.extractLsb' 12 8 ++ (rd ++ opJal))))).extractLsb' 31 1 = imm21.extractLsb' 20 1 := by
    rw [extract_append_hi]
  have h1 : (imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 1 10 ++ (imm21.extractLsb' 11 1 ++
      (imm21.extractLsb' 12 8 ++ (rd ++ opJal))))).extractLsb' 21 10 = imm21.extractLsb' 1 10 := by
    rw [extract_append_lt _ _ (by omega), extract_append_hi]
  have h11 : (imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 1 10 ++ (imm21.extractLsb' 11 1 ++
      (imm21.extractLsb' 12 8 ++ (rd ++ opJal))))).extractLsb' 20 1 = imm21.extractLsb' 11 1 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  have h12 : (imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 1 10 ++ (imm21.extractLsb' 11 1 ++
      (imm21.extractLsb' 12 8 ++ (rd ++ opJal))))).extractLsb' 12 8 = imm21.extractLsb' 12 8 := by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_hi]
  rw [h20, h12, h11, h1]
  have hjoin : imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 12 8 ++ (imm21.extractLsb' 11 1 ++
      (imm21.extractLsb' 1 10 ++ 0#1))) = imm21 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    by_cases h20' : j < 20
    · by_cases h12' : j < 12
      · by_cases h11' : j < 11
        · by_cases h1' : j < 1
          · have : j = 0 := by omega
            subst this; simpa [BitVec.getLsbD_eq_getElem] using h0
          · simp [h20', h12', h11', h1', show j - 1 < 10 by omega, show 1 + (j - 1) = j by omega]
        · have : j = 11 := by omega
          subst this; simp
      · simp [h20', h12', show j - 12 < 8 by omega, show 12 + (j - 12) = j by omega]
    · have : j = 20 := by omega
      subst this; simp
  rw [hjoin]

/-! ## Immediate Round-Trip Lemmas -/

private theorem signExtend_extractLsb'_eq_of_bounds {k : Nat} (hk : 1 ≤ k) (hk64 : k ≤ 64)
    (i : Int64) (hlo : -(2 ^ (k - 1) : Int) ≤ i.toInt) (hhi : i.toInt < (2 ^ (k - 1) : Int)) :
    Int64.ofBitVec ((i.toBitVec.extractLsb' 0 k).signExtend 64) = i := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toInt_eq
  have hmin : min 64 k = k := Nat.min_eq_right hk64
  rw [BitVec.toInt_signExtend, hmin]
  have htoInt : i.toBitVec.toInt = i.toInt := rfl
  have hpow : (2 : Nat) ^ k = 2 * 2 ^ (k - 1) := by
    conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpow64 : (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have hcast_km1 : ((2 ^ (k - 1) : Nat) : Int) = (2 : Int) ^ (k - 1) := by
    exact Int.natCast_pow 2 (k - 1)
  have hcast_k : ((2 ^ k : Nat) : Int) = 2 * ((2 ^ (k - 1) : Nat) : Int) := by
    rw [hpow]; push_cast; rfl
  have hlt64 : i.toBitVec.toNat < 2 ^ 64 := i.toBitVec.isLt
  have hexNat : (i.toBitVec.extractLsb' 0 k).toNat = i.toBitVec.toNat % 2 ^ k := by
    simp [BitVec.extractLsb']
  have hbmod : (i.toBitVec.extractLsb' 0 k).toInt.bmod (2 ^ k) =
      (i.toBitVec.extractLsb' 0 k).toInt := by
    have hlt := (i.toBitVec.extractLsb' 0 k).toInt_lt
    have hle := (i.toBitVec.extractLsb' 0 k).le_toInt
    have hpos : (0 : Int) < (2 : Int) ^ (k - 1) := Int.pow_pos (by decide)
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hbmod, BitVec.toInt_eq_toNat_cond, hexNat]
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  have hpowK_pos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hpow64_ge : 2 ^ (k - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  split at htoInt
  · next hpos =>
    have hnat_lt : i.toBitVec.toNat < 2 ^ (k - 1) := by omega
    have hmod : i.toBitVec.toNat % 2 ^ k = i.toBitVec.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp only [show 2 * i.toBitVec.toNat < 2 ^ k by omega, ↓reduceIte]
    exact htoInt
  · next hneg =>
    have hnat_lo : 2 ^ 64 - 2 ^ (k - 1) ≤ i.toBitVec.toNat := by omega
    have hnat_hi : i.toBitVec.toNat < 2 ^ 64 := hlt64
    let d := 2 ^ 64 - i.toBitVec.toNat
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ 2 ^ (k - 1) := by omega
    have hdecomp : i.toBitVec.toNat = (2 ^ (64 - k) - 1) * 2 ^ k + (2 ^ k - d) := by
      have hsub1 : 1 ≤ 2 ^ (64 - k) := Nat.one_le_pow _ _ (by decide)
      have hle_mul : 2 ^ k ≤ 2 ^ (64 - k) * 2 ^ k := Nat.le_mul_of_pos_left _ hsub1
      have hmul : (2 ^ (64 - k) - 1) * 2 ^ k + 2 ^ k = 2 ^ 64 := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel hle_mul, Nat.mul_comm, ← hpow64]
      omega
    have hmod : i.toBitVec.toNat % 2 ^ k = 2 ^ k - d := by
      rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hnotlt : ¬ (2 * (2 ^ k - d) < 2 ^ k) := by omega
    simp only [hnotlt, ↓reduceIte]
    have hsub_cast : ((2 ^ k - d : Nat) : Int) = ((2 ^ k : Nat) : Int) - (d : Int) :=
      Int.ofNat_sub (by omega)
    rw [hsub_cast]
    dsimp only [d]
    have hsub64 : ((2 ^ 64 - i.toBitVec.toNat : Nat) : Int) =
        ((2 ^ 64 : Nat) : Int) - (i.toBitVec.toNat : Int) :=
      Int.ofNat_sub (by omega)
    rw [hsub64]
    change _ = i.toInt
    rw [← htoInt]
    omega

private theorem getLsbD_zero_extract_of_even {k : Nat} (hk : 0 < k) (i : Int64)
    (heven : i.toInt % 2 = 0) :
    (i.toBitVec.extractLsb' 0 k).getLsbD 0 = false := by
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hk, Nat.zero_add, Bool.true_and,
    BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]
  have htoInt : i.toBitVec.toInt = i.toInt := rfl
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  split at htoInt <;> omega

private theorem encodeImm12_roundtrip {c : ConstExpr} {imm12 : BitVec 12}
    (h : encodeImm12 c = some imm12) :
    ConstExpr.int64 (Int64.ofBitVec (imm12.signExtend 64)) = c := by
  cases c with
  | int64 i =>
    dsimp only [encodeImm12] at h
    cases hfit : fitsSigned12 i <;> rw [hfit] at h
    · cases h
    · simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      unfold fitsSigned12 at hfit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
      exact congrArg ConstExpr.int64
        (signExtend_extractLsb'_eq_of_bounds (k := 12) (by omega) (by omega) i hfit.1 hfit.2)
  | _ => cases h

private theorem encodeBranch13_roundtrip {c : ConstExpr} {imm13 : BitVec 13}
    (h : encodeBranch13 c = some imm13) :
    imm13.getLsbD 0 = false ∧ ConstExpr.int64 (Int64.ofBitVec (imm13.signExtend 64)) = c := by
  cases c with
  | int64 i =>
    dsimp only [encodeBranch13] at h
    cases hfit : fitsBranch13 i <;> rw [hfit] at h
    · cases h
    · simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      unfold fitsBranch13 at hfit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
      refine ⟨getLsbD_zero_extract_of_even (k := 13) (by omega) i hfit.2, ?_⟩
      exact congrArg ConstExpr.int64
        (signExtend_extractLsb'_eq_of_bounds (k := 13) (by omega) (by omega) i hfit.1.1 hfit.1.2)
  | _ => cases h

private theorem encodeJal21_roundtrip {c : ConstExpr} {imm21 : BitVec 21}
    (h : encodeJal21 c = some imm21) :
    imm21.getLsbD 0 = false ∧ ConstExpr.int64 (Int64.ofBitVec (imm21.signExtend 64)) = c := by
  cases c with
  | int64 i =>
    dsimp only [encodeJal21] at h
    cases hfit : fitsJal21 i <;> rw [hfit] at h
    · cases h
    · simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      unfold fitsJal21 at hfit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
      refine ⟨getLsbD_zero_extract_of_even (k := 21) (by omega) i hfit.2, ?_⟩
      exact congrArg ConstExpr.int64
        (signExtend_extractLsb'_eq_of_bounds (k := 21) (by omega) (by omega) i hfit.1.1 hfit.1.2)
  | _ => cases h

private theorem encodeImm20_roundtrip {c : ConstExpr} {imm20 : BitVec 20}
    (h : encodeImm20 c = some imm20) :
    ConstExpr.int64 (Int64.ofNat imm20.toNat) = c := by
  cases c with
  | int64 i =>
    dsimp only [encodeImm20] at h
    cases hfit : fitsImm20 i <;> rw [hfit] at h
    · cases h
    · simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      unfold fitsImm20 at hfit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
      apply congrArg ConstExpr.int64
      apply Int64.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      have htoInt : i.toBitVec.toInt = i.toInt := rfl
      rw [BitVec.toInt_eq_toNat_cond] at htoInt
      have hlt64 : i.toBitVec.toNat < 2 ^ 64 := i.toBitVec.isLt
      have hnat : i.toBitVec.toNat < 2 ^ 20 := by
        split at htoInt <;> omega
      simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, BitVec.extractLsb',
        Nat.shiftRight_zero, Nat.mod_eq_of_lt hnat, Nat.mod_eq_of_lt hlt64]
  | _ => cases h

/-! ## Dispatch Lemmas for `decode32` -/

private theorem decode32_of_opLui (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opLui) :
    decode32 x w = some ⟨.LUI (Reg.ofBitVec5 (rvRd w)) (.int64 (rvImmU w))⟩ := by
  unfold decode32; simp [h]

private theorem decode32_of_opAuipc (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opAuipc) :
    decode32 x w = some ⟨.AUIPC (Reg.ofBitVec5 (rvRd w)) (.int64 (rvImmU w))⟩ := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opJal (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opJal) :
    decode32 x w = some ⟨.JAL (Reg.ofBitVec5 (rvRd w)) (.int64 (rvImmJ w))⟩ := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opJalr (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opJalr)
    (hf3 : rvFunct3 w = 0#3) :
    decode32 x w = some ⟨.JALR (Reg.ofBitVec5 (rvRd w)) (Reg.ofBitVec5 (rvRs1 w))
      (.int64 (rvImmI w))⟩ := by
  unfold decode32; rw [h, hf3]; rfl

private theorem decode32_of_opBranch (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opBranch) :
    decode32 x w = decodeBranch w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opLoad (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opLoad) :
    decode32 x w = decodeLoad x w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opStore (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opStore) :
    decode32 x w = decodeStore x w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opImm (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opImm) :
    decode32 x w = decodeOpImm x w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opImm32 (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opImm32) :
    decode32 x w = decodeOpImm32 x w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opReg (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opReg) :
    decode32 x w = decodeOpReg w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opReg32 (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opReg32) :
    decode32 x w = decodeOpReg32 x w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opMiscMem (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opMiscMem) :
    decode32 x w = decodeMiscMem w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opAmo (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opAmo) :
    decode32 x w = decodeAmo w := by
  unfold decode32; rw [h]; rfl

private theorem decode32_of_opSystem (x : Xlen) (w : BitVec 32) (h : rvOpcode w = opSystem) :
    decode32 x w = decodeSystem w := by
  unfold decode32; rw [h]; rfl

private theorem extract_amo_f5_encR (f5 : BitVec 5) (aqrl : BitVec 2)
    (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    (encR (f5 ++ aqrl) rs2 rs1 f3 rd op).extractLsb' 27 5 = f5 := by
  unfold encR
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  simp only [show ¬(27 + i < 5 + (5 + (3 + (5 + 7)))) by omega,
    show ¬(27 + i - (5 + (5 + (3 + (5 + 7)))) < 2) by omega,
    show 27 + i - (5 + (5 + (3 + (5 + 7)))) - 2 = i by omega, ↓reduceIte]

private theorem extract_csr_encI (csr : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    (encI csr rs1 f3 rd op).extractLsb' 20 12 = csr := by
  unfold encI
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  simp only [show ¬(20 + i < 5 + (3 + (5 + 7))) by omega,
    show 20 + i - (5 + (3 + (5 + 7))) = i by omega, ↓reduceIte]

/-! ## Main Kernel Round-Trip Theorem (`decode32_encode32`, `<= std3`) -/

private theorem option_map_eq_some {α β : Type} {o : Option α} {f : α → β} {y : β}
    (h : o.map f = some y) : ∃ x, o = some x ∧ f x = y := by
  cases o with
  | none => cases h
  | some x => cases h; exact ⟨x, rfl, rfl⟩

/-- **Kernel Codec Round-Trip (`<= std3`):** every instruction word emitted by `encode32` decodes
back to the exact original `Instr` under `decode32`. -/
theorem decode32_encode32 (x : Xlen) (ins : Instr) (w : BitVec 32)
    (h : encode32 x ins = some w) : decode32 x w = some ins := by
  rcases ins with ⟨op⟩
  cases op with
  | LUI rd imm =>
    obtain ⟨imm20, himm, rfl⟩ := option_map_eq_some h
    have hrt := encodeImm20_roundtrip himm
    rw [decode32_of_opLui x _ (rvOpcode_encU _ _ _)]
    simp only [rvRd_encU, rvImmU_encU, Reg.ofBitVec5_toBitVec5, hrt]
  | AUIPC rd imm =>
    obtain ⟨imm20, himm, rfl⟩ := option_map_eq_some h
    have hrt := encodeImm20_roundtrip himm
    rw [decode32_of_opAuipc x _ (rvOpcode_encU _ _ _)]
    simp only [rvRd_encU, rvImmU_encU, Reg.ofBitVec5_toBitVec5, hrt]
  | JAL rd target =>
    obtain ⟨imm21, himm, rfl⟩ := option_map_eq_some h
    obtain ⟨h0, hrt⟩ := encodeJal21_roundtrip himm
    rw [decode32_of_opJal x _ (rvOpcode_encJ _ _)]
    simp only [rvRd_encJ, rvImmJ_encJ _ _ h0, Reg.ofBitVec5_toBitVec5, hrt]
  | JALR rd rs1 offset =>
    obtain ⟨imm12, himm, rfl⟩ := option_map_eq_some h
    have hrt := encodeImm12_roundtrip himm
    rw [decode32_of_opJalr x _ (rvOpcode_encI _ _ _ _ _) (rvFunct3_encI _ _ _ _ _)]
    simp only [rvRd_encI, rvRs1_encI, rvImmI_encI, Reg.ofBitVec5_toBitVec5, hrt]
  | BEQ rs1 rs2 target | BNE rs1 rs2 target | BLT rs1 rs2 target
  | BGE rs1 rs2 target | BLTU rs1 rs2 target | BGEU rs1 rs2 target =>
    obtain ⟨imm13, himm, rfl⟩ := option_map_eq_some h
    obtain ⟨h0, hrt⟩ := encodeBranch13_roundtrip himm
    rw [decode32_of_opBranch x _ (rvOpcode_encB _ _ _ _)]
    unfold decodeBranch
    rw [rvFunct3_encB, rvRs1_encB, rvRs2_encB, rvImmB_encB _ _ _ _ h0,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, hrt]
    rfl
  | LB rd src | LH rd src | LW rd src | LBU rd src | LHU rd src =>
    obtain ⟨imm12, himm, rfl⟩ := option_map_eq_some h
    have hrt := encodeImm12_roundtrip himm
    rcases src with ⟨base, off⟩
    rw [decode32_of_opLoad x _ (rvOpcode_encI _ _ _ _ _)]
    unfold decodeLoad
    rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, hrt]
    rfl
  | LD rd src | LWU rd src =>
    cases x with
    | RV32 => cases h
    | RV64 =>
      obtain ⟨imm12, himm, rfl⟩ := option_map_eq_some h
      have hrt := encodeImm12_roundtrip himm
      rcases src with ⟨base, off⟩
      rw [decode32_of_opLoad .RV64 _ (rvOpcode_encI _ _ _ _ _)]
      unfold decodeLoad
      rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, hrt]
      rfl
  | SB rs2 dst | SH rs2 dst | SW rs2 dst =>
    obtain ⟨imm12, himm, rfl⟩ := option_map_eq_some h
    have hrt := encodeImm12_roundtrip himm
    rcases dst with ⟨base, off⟩
    rw [decode32_of_opStore x _ (rvOpcode_encS _ _ _ _ _)]
    unfold decodeStore
    rw [rvFunct3_encS, rvRs1_encS, rvRs2_encS, rvImmS_encS,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, hrt]
    rfl
  | SD rs2 dst =>
    cases x with
    | RV32 => cases h
    | RV64 =>
      obtain ⟨imm12, himm, rfl⟩ := option_map_eq_some h
      have hrt := encodeImm12_roundtrip himm
      rcases dst with ⟨base, off⟩
      rw [decode32_of_opStore .RV64 _ (rvOpcode_encS _ _ _ _ _)]
      unfold decodeStore
      rw [rvFunct3_encS, rvRs1_encS, rvRs2_encS, rvImmS_encS,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, hrt]
      rfl
  | ADDI rd rs1 imm | SLTI rd rs1 imm | SLTIU rd rs1 imm
  | XORI rd rs1 imm | ORI rd rs1 imm | ANDI rd rs1 imm =>
    obtain ⟨imm12, himm, rfl⟩ := option_map_eq_some h
    have hrt := encodeImm12_roundtrip himm
    rw [decode32_of_opImm x _ (rvOpcode_encI _ _ _ _ _)]
    unfold decodeOpImm
    rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, hrt]
    rfl
  | SLLI rd rs1 shamt | SRLI rd rs1 shamt | SRAI rd rs1 shamt =>
    cases x with
    | RV32 =>
      unfold encode32 at h; dsimp only at h
      split at h
      · next hlt =>
        cases h
        rw [decode32_of_opImm .RV32 _ (rvOpcode_encI _ _ _ _ _)]
        unfold decodeOpImm
        rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, rvFunct7_encI_shift5, extract_sh5_encI,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt]
        rfl
      · cases h
    | RV64 =>
      unfold encode32 at h; dsimp only at h
      split at h
      · next hlt =>
        cases h
        rw [decode32_of_opImm .RV64 _ (rvOpcode_encI _ _ _ _ _)]
        unfold decodeOpImm
        rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, extract_f6_encI_shift6, extract_sh6_encI,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt]
        rfl
      · cases h
  | ADDIW rd rs1 imm =>
    cases x with
    | RV32 => cases h
    | RV64 =>
      obtain ⟨imm12, himm, rfl⟩ := option_map_eq_some h
      have hrt := encodeImm12_roundtrip himm
      rw [decode32_of_opImm32 .RV64 _ (rvOpcode_encI _ _ _ _ _)]
      unfold decodeOpImm32
      rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, hrt]
      rfl
  | SLLIW rd rs1 shamt | SRLIW rd rs1 shamt | SRAIW rd rs1 shamt =>
    cases x with
    | RV32 => cases h
    | RV64 =>
      unfold encode32 at h; dsimp only at h
      split at h
      · next hlt =>
        cases h
        rw [decode32_of_opImm32 .RV64 _ (rvOpcode_encI _ _ _ _ _)]
        unfold decodeOpImm32
        rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, rvFunct7_encI_shift5, extract_sh5_encI,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt]
        rfl
      · cases h
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLT rd rs1 rs2 | SLTU rd rs1 rs2
  | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR  rd rs1 rs2 | AND  rd rs1 rs2
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2
  | DIV rd rs1 rs2 | DIVU rd rs1 rs2 | REM rd rs1 rs2 | REMU rd rs1 rs2 =>
    cases h
    rw [decode32_of_opReg x _ (rvOpcode_encR _ _ _ _ _ _)]
    unfold decodeOpReg
    rw [rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | ADDW rd rs1 rs2 | SUBW rd rs1 rs2 | SLLW rd rs1 rs2 | SRLW rd rs1 rs2 | SRAW rd rs1 rs2
  | MULW rd rs1 rs2 | DIVW rd rs1 rs2 | DIVUW rd rs1 rs2 | REMW rd rs1 rs2 | REMUW rd rs1 rs2 =>
    cases x with
    | RV32 => cases h
    | RV64 =>
      cases h
      rw [decode32_of_opReg32 .RV64 _ (rvOpcode_encR _ _ _ _ _ _)]
      unfold decodeOpReg32
      rw [rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
      rfl
  | ANDN _ _ _ | ORN _ _ _ | XNOR _ _ _
  | CLZ _ _ | CTZ _ _ | CPOP _ _
  | MAX _ _ _ | MAXU _ _ _ | MIN _ _ _ | MINU _ _ _
  | SEXT_B _ _ | SEXT_H _ _ | ZEXT_H _ _
  | ROL _ _ _ | ROR _ _ _ | RORI _ _ _ | ORC_B _ _ | REV8 _ _
  | SH1ADD _ _ _ | SH2ADD _ _ _ | SH3ADD _ _ _
  | BCLR _ _ _ | BEXT _ _ _ | BINV _ _ _ | BSET _ _ _
  | BCLRI _ _ _ | BEXTI _ _ _ | BINVI _ _ _ | BSETI _ _ _
  | BREV8 _ _ | ZIP _ _ | UNZIP _ _ | PACK _ _ _ | PACKH _ _ _
  | CLMUL _ _ _ | CLMULH _ _ _
  | CZERO_EQZ _ _ _ | CZERO_NEZ _ _ _ =>
    cases h
  | FENCE pred succ =>
    cases h
    obtain ⟨hpred, hsucc⟩ := extract_fence_fields pred succ
    rw [decode32_of_opMiscMem x _ (rvOpcode_encI _ _ _ _ _)]
    unfold decodeMiscMem
    rw [rvFunct3_encI, hpred, hsucc]
    rfl
  | FENCE_I =>
    cases h
    cases x <;> rfl
  | ECALL =>
    cases h
    cases x <;> rfl
  | EBREAK =>
    cases h
    cases x <;> rfl
  | LR_W rd rs1 =>
    cases h
    rw [decode32_of_opAmo x _ (rvOpcode_encR _ _ _ _ _ _)]
    unfold decodeAmo
    rw [rvFunct3_encR, extract_amo_f5_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | SC_W rd rs1 rs2 =>
    cases h
    rw [decode32_of_opAmo x _ (rvOpcode_encR _ _ _ _ _ _)]
    unfold decodeAmo
    rw [rvFunct3_encR, extract_amo_f5_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | AMO_W amo rd rs1 rs2 =>
    cases h
    rw [decode32_of_opAmo x _ (rvOpcode_encR _ _ _ _ _ _)]
    unfold decodeAmo
    rw [rvFunct3_encR, extract_amo_f5_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    cases amo <;> rfl
  | CSRRW rd rs1 csr | CSRRS rd rs1 csr | CSRRC rd rs1 csr =>
    cases h
    rw [decode32_of_opSystem x _ (rvOpcode_encI _ _ _ _ _)]
    unfold decodeSystem
    rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, extract_csr_encI]
    dsimp only
    rw [Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | CSRRWI rd uimm csr | CSRRSI rd uimm csr | CSRRCI rd uimm csr =>
    unfold encode32 at h; dsimp only at h
    split at h
    · next hlt =>
      cases h
      rw [decode32_of_opSystem x _ (rvOpcode_encI _ _ _ _ _)]
      unfold decodeSystem
      rw [rvFunct3_encI, rvRd_encI, rvRs1_encI, extract_csr_encI]
      dsimp only
      rw [Reg.ofBitVec5_toBitVec5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rfl
    · cases h
  | MRET =>
    cases h; cases x <;> rfl
  | WFI =>
    cases h; cases x <;> rfl
  | CFLUSH_D_L1 =>
    cases h; cases x <;> rfl

private theorem extract_imm12_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    (encI imm12 rs1 f3 rd op).extractLsb' 20 12 = imm12 := by
  unfold encI
  exact extract_append_hi imm12 (rs1 ++ (f3 ++ (rd ++ op)))

private theorem extract_f7_imm12_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvFunct7 (encI imm12 rs1 f3 rd op) = imm12.extractLsb' 5 7 := by
  unfold rvFunct7 encI
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show ¬(25 + i < 20) by omega, show 25 + i - 20 = 5 + i by omega, ↓reduceIte]

private theorem extract_f6_imm12_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    (encI imm12 rs1 f3 rd op).extractLsb' 26 6 = imm12.extractLsb' 6 6 := by
  unfold encI
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show ¬(26 + i < 20) by omega, show 26 + i - 20 = 6 + i by omega, ↓reduceIte]

private theorem decode32_none_of_encode32Zbb (x : Xlen) (ins : Instr) (w : BitVec 32)
    (h : encode32Zbb x ins = some w) : decode32 x w = none := by
  rcases ins with ⟨op⟩
  cases op with
  | XNOR rd rs1 rs2 | ORN rd rs1 rs2 | ANDN rd rs1 rs2
  | MIN rd rs1 rs2 | MINU rd rs1 rs2 | MAX rd rs1 rs2 | MAXU rd rs1 rs2
  | ROL rd rs1 rs2 | ROR rd rs1 rs2 =>
    cases h
    rw [decode32_of_opReg x _ (rvOpcode_encR _ _ _ _ _ _)]
    unfold decodeOpReg
    rw [rvFunct7_encR, rvFunct3_encR]; rfl
  | ZEXT_H rd rs1 =>
    cases x with
    | RV32 =>
      cases h
      rw [decode32_of_opReg .RV32 _ (rvOpcode_encR _ _ _ _ _ _)]
      unfold decodeOpReg
      rw [rvFunct7_encR]; rfl
    | RV64 =>
      cases h
      rw [decode32_of_opReg32 .RV64 _ (rvOpcode_encR _ _ _ _ _ _)]
      unfold decodeOpReg32
      rw [rvFunct7_encR]; rfl
  | CLZ rd rs1 | CTZ rd rs1 | CPOP rd rs1 | SEXT_B rd rs1 | SEXT_H rd rs1 | ORC_B rd rs1 =>
    cases h
    rw [decode32_of_opImm x _ (rvOpcode_encI _ _ _ _ _)]
    unfold decodeOpImm
    cases x <;> rw [rvFunct3_encI]
    all_goals first
      | (rw [extract_f7_imm12_encI]; rfl)
      | (rw [extract_f6_imm12_encI]; rfl)
  | REV8 rd rs1 =>
    cases x with
    | RV32 =>
      cases h
      rw [decode32_of_opImm .RV32 _ (rvOpcode_encI _ _ _ _ _)]
      unfold decodeOpImm
      rw [rvFunct3_encI, extract_f7_imm12_encI]; rfl
    | RV64 =>
      cases h
      rw [decode32_of_opImm .RV64 _ (rvOpcode_encI _ _ _ _ _)]
      unfold decodeOpImm
      rw [rvFunct3_encI, extract_f6_imm12_encI]; rfl
  | RORI rd rs1 shamt =>
    cases x with
    | RV32 =>
      unfold encode32Zbb at h; dsimp only at h
      split at h
      · cases h
        rw [decode32_of_opImm .RV32 _ (rvOpcode_encI _ _ _ _ _)]
        unfold decodeOpImm
        rw [rvFunct3_encI, rvFunct7_encI_shift5]; rfl
      · cases h
    | RV64 =>
      unfold encode32Zbb at h; dsimp only at h
      split at h
      · cases h
        rw [decode32_of_opImm .RV64 _ (rvOpcode_encI _ _ _ _ _)]
        unfold decodeOpImm
        rw [rvFunct3_encI, extract_f6_encI_shift6]; rfl
      · cases h
  | _ => cases h

theorem decode32Zbb_encode32Zbb (x : Xlen) (ins : Instr) (w : BitVec 32)
    (h : encode32Zbb x ins = some w) : decode32Zbb x w = some ins := by
  rcases ins with ⟨op⟩
  cases op with
  | XNOR rd rs1 rs2 | ORN rd rs1 rs2 | ANDN rd rs1 rs2
  | MIN rd rs1 rs2 | MINU rd rs1 rs2 | MAX rd rs1 rs2 | MAXU rd rs1 rs2
  | ROL rd rs1 rs2 | ROR rd rs1 rs2 =>
    cases h
    unfold decode32Zbb
    rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | ZEXT_H rd rs1 =>
    cases x with
    | RV32 =>
      cases h
      unfold decode32Zbb
      rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
      rfl
    | RV64 =>
      cases h
      unfold decode32Zbb
      rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
      rfl
  | CLZ rd rs1 | CTZ rd rs1 | CPOP rd rs1 | SEXT_B rd rs1 | SEXT_H rd rs1 | ORC_B rd rs1 =>
    cases h
    unfold decode32Zbb
    rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, rvRd_encI, rvRs1_encI,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | REV8 rd rs1 =>
    cases x with
    | RV32 =>
      cases h
      unfold decode32Zbb
      rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, rvRd_encI, rvRs1_encI,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
      rfl
    | RV64 =>
      cases h
      unfold decode32Zbb
      rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, rvRd_encI, rvRs1_encI,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
      rfl
  | RORI rd rs1 shamt =>
    cases x with
    | RV32 =>
      unfold encode32Zbb at h; dsimp only at h
      split at h
      · next hlt =>
        cases h
        unfold decode32Zbb
        rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, rvFunct7_encI_shift5,
          extract_sh5_encI, rvRd_encI, rvRs1_encI,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt]
        have h1 : (0b0110000#7 ++ BitVec.ofNat 5 shamt == 0x287#12) = false := by
          cases heq : (0b0110000#7 ++ BitVec.ofNat 5 shamt == 0x287#12)
          · rfl
          · have hv := congrArg (·.extractLsb' 5 7) (beq_iff_eq.mp heq)
            rw [extract_append_hi] at hv; cases hv
        have h2 : (0b0110000#7 ++ BitVec.ofNat 5 shamt == 0x698#12) = false := by
          cases heq : (0b0110000#7 ++ BitVec.ofNat 5 shamt == 0x698#12)
          · rfl
          · have hv := congrArg (·.extractLsb' 5 7) (beq_iff_eq.mp heq)
            rw [extract_append_hi] at hv; cases hv
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl
      · cases h
    | RV64 =>
      unfold encode32Zbb at h; dsimp only at h
      split at h
      · next hlt =>
        cases h
        unfold decode32Zbb
        rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, extract_f6_encI_shift6,
          extract_sh6_encI, rvRd_encI, rvRs1_encI,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt]
        have h1 : (0b011000#6 ++ BitVec.ofNat 6 shamt == 0x287#12) = false := by
          cases heq : (0b011000#6 ++ BitVec.ofNat 6 shamt == 0x287#12)
          · rfl
          · have hv := congrArg (·.extractLsb' 6 6) (beq_iff_eq.mp heq)
            rw [extract_append_hi] at hv; cases hv
        have h2 : (0b011000#6 ++ BitVec.ofNat 6 shamt == 0x6B8#12) = false := by
          cases heq : (0b011000#6 ++ BitVec.ofNat 6 shamt == 0x6B8#12)
          · rfl
          · have hv := congrArg (·.extractLsb' 6 6) (beq_iff_eq.mp heq)
            rw [extract_append_hi] at hv; cases hv
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl
      · cases h
  | _ => cases h

private theorem append_ne_const12_hi7 (f7 : BitVec 7) (sh5 : BitVec 5) (c : BitVec 12)
    (h : f7 ≠ c.extractLsb' 5 7) : (f7 ++ sh5 == c) = false := by
  cases heq : (f7 ++ sh5 == c)
  · rfl
  · exfalso; apply h
    have hv := congrArg (·.extractLsb' 5 7) (beq_iff_eq.mp heq)
    rwa [extract_append_hi] at hv

private theorem append_ne_const12_hi6 (f6 : BitVec 6) (sh6 : BitVec 6) (c : BitVec 12)
    (h : f6 ≠ c.extractLsb' 6 6) : (f6 ++ sh6 == c) = false := by
  cases heq : (f6 ++ sh6 == c)
  · rfl
  · exfalso; apply h
    have hv := congrArg (·.extractLsb' 6 6) (beq_iff_eq.mp heq)
    rwa [extract_append_hi] at hv

private theorem reg_toBitVec5_ne_zero {r : Reg} (h : (r == .x0) = false) :
    (r.toBitVec5 == 0#5) = false := by
  cases heq : (r.toBitVec5 == 0#5)
  · rfl
  · exfalso
    have h0 : Reg.ofBitVec5 0#5 = .x0 := rfl
    have h1 := congrArg Reg.ofBitVec5 (beq_iff_eq.mp heq)
    rw [Reg.ofBitVec5_toBitVec5, h0] at h1
    subst h1; cases h

private theorem decode32Zbb_none_of_zbs_imm32 (f7 : BitVec 7) (f3 : BitVec 3)
    (sh5 rs1 rd : BitVec 5)
    (hf : (f3 = 1#3 ∧ (f7 = 0b0010100#7 ∨ f7 = 0b0100100#7 ∨ f7 = 0b0110100#7)) ∨
          (f3 = 5#3 ∧ f7 = 0b0100100#7)) :
    decode32Zbb .RV32 (encI (f7 ++ sh5) rs1 f3 rd opImm) = none := by
  unfold decode32Zbb
  rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, rvFunct7_encI_shift5]
  rcases hf with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
  · simp only [append_ne_const12_hi7 0b0010100#7 sh5 0x600#12 (by decide),
      append_ne_const12_hi7 0b0010100#7 sh5 0x601#12 (by decide),
      append_ne_const12_hi7 0b0010100#7 sh5 0x602#12 (by decide),
      append_ne_const12_hi7 0b0010100#7 sh5 0x604#12 (by decide),
      append_ne_const12_hi7 0b0010100#7 sh5 0x605#12 (by decide),
      Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [append_ne_const12_hi7 0b0100100#7 sh5 0x600#12 (by decide),
      append_ne_const12_hi7 0b0100100#7 sh5 0x601#12 (by decide),
      append_ne_const12_hi7 0b0100100#7 sh5 0x602#12 (by decide),
      append_ne_const12_hi7 0b0100100#7 sh5 0x604#12 (by decide),
      append_ne_const12_hi7 0b0100100#7 sh5 0x605#12 (by decide),
      Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [append_ne_const12_hi7 0b0110100#7 sh5 0x600#12 (by decide),
      append_ne_const12_hi7 0b0110100#7 sh5 0x601#12 (by decide),
      append_ne_const12_hi7 0b0110100#7 sh5 0x602#12 (by decide),
      append_ne_const12_hi7 0b0110100#7 sh5 0x604#12 (by decide),
      append_ne_const12_hi7 0b0110100#7 sh5 0x605#12 (by decide),
      Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [append_ne_const12_hi7 0b0100100#7 sh5 0x287#12 (by decide),
      append_ne_const12_hi7 0b0100100#7 sh5 0x698#12 (by decide),
      Bool.false_eq_true, ↓reduceIte]; rfl

private theorem decode32Zbb_none_of_zbs_imm64 (f6 : BitVec 6) (f3 : BitVec 3)
    (sh6 : BitVec 6) (rs1 rd : BitVec 5)
    (hf : (f3 = 1#3 ∧ (f6 = 0b001010#6 ∨ f6 = 0b010010#6 ∨ f6 = 0b011010#6)) ∨
          (f3 = 5#3 ∧ f6 = 0b010010#6)) :
    decode32Zbb .RV64 (encI (f6 ++ sh6) rs1 f3 rd opImm) = none := by
  unfold decode32Zbb
  rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, extract_f6_encI_shift6]
  rcases hf with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
  · simp only [append_ne_const12_hi6 0b001010#6 sh6 0x600#12 (by decide),
      append_ne_const12_hi6 0b001010#6 sh6 0x601#12 (by decide),
      append_ne_const12_hi6 0b001010#6 sh6 0x602#12 (by decide),
      append_ne_const12_hi6 0b001010#6 sh6 0x604#12 (by decide),
      append_ne_const12_hi6 0b001010#6 sh6 0x605#12 (by decide),
      Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [append_ne_const12_hi6 0b010010#6 sh6 0x600#12 (by decide),
      append_ne_const12_hi6 0b010010#6 sh6 0x601#12 (by decide),
      append_ne_const12_hi6 0b010010#6 sh6 0x602#12 (by decide),
      append_ne_const12_hi6 0b010010#6 sh6 0x604#12 (by decide),
      append_ne_const12_hi6 0b010010#6 sh6 0x605#12 (by decide),
      Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [append_ne_const12_hi6 0b011010#6 sh6 0x600#12 (by decide),
      append_ne_const12_hi6 0b011010#6 sh6 0x601#12 (by decide),
      append_ne_const12_hi6 0b011010#6 sh6 0x602#12 (by decide),
      append_ne_const12_hi6 0b011010#6 sh6 0x604#12 (by decide),
      append_ne_const12_hi6 0b011010#6 sh6 0x605#12 (by decide),
      Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [append_ne_const12_hi6 0b010010#6 sh6 0x287#12 (by decide),
      append_ne_const12_hi6 0b010010#6 sh6 0x6B8#12 (by decide),
      Bool.false_eq_true, ↓reduceIte]; rfl

private theorem opt_orElse_eq_some {α : Type} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ (a = none ∧ b = some x) := by
  cases a with
  | some y => left; simpa using h
  | none => right; exact ⟨rfl, by simpa using h⟩

private theorem decode32Zba_encode32Zba (x : Xlen) (ins : Instr) (w : BitVec 32)
    (h : encode32Zba ins = some w) :
    decode32 x w = none ∧ decode32Zbb x w = none ∧ decode32Zba w = some ins := by
  rcases ins with ⟨op⟩
  cases op with
  | SH1ADD rd rs1 rs2 | SH2ADD rd rs1 rs2 | SH3ADD rd rs1 rs2 =>
    cases h
    refine ⟨?_, ?_, ?_⟩
    · rw [decode32_of_opReg x _ (rvOpcode_encR _ _ _ _ _ _)]
      unfold decodeOpReg; rw [rvFunct7_encR]; rfl
    · unfold decode32Zbb; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zba
      rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | _ => cases h

private theorem decode32Zbs_encode32Zbs (x : Xlen) (ins : Instr) (w : BitVec 32)
    (h : encode32Zbs x ins = some w) :
    decode32 x w = none ∧ decode32Zbb x w = none ∧ decode32Zba w = none ∧
      decode32Zbs x w = some ins := by
  rcases ins with ⟨op⟩
  cases op with
  | BSET rd rs1 rs2 | BCLR rd rs1 rs2 | BINV rd rs1 rs2 | BEXT rd rs1 rs2 =>
    cases h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [decode32_of_opReg x _ (rvOpcode_encR _ _ _ _ _ _)]
      unfold decodeOpReg; rw [rvFunct7_encR]; rfl
    · unfold decode32Zbb; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zba; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zbs
      rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | BSETI rd rs1 shamt | BCLRI rd rs1 shamt | BINVI rd rs1 shamt | BEXTI rd rs1 shamt =>
    cases x with
    | RV32 =>
      unfold encode32Zbs at h; dsimp only at h
      split at h
      · next hlt =>
        cases h
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [decode32_of_opImm .RV32 _ (rvOpcode_encI _ _ _ _ _)]
          unfold decodeOpImm; rw [rvFunct3_encI, rvFunct7_encI_shift5]; rfl
        · exact decode32Zbb_none_of_zbs_imm32 _ _ _ _ _ (by decide)
        · unfold decode32Zba; rw [rvOpcode_encI]; rfl
        · unfold decode32Zbs
          rw [rvOpcode_encI, rvFunct3_encI, rvFunct7_encI_shift5, extract_sh5_encI,
            rvRd_encI, rvRs1_encI, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
      · cases h
    | RV64 =>
      unfold encode32Zbs at h; dsimp only at h
      split at h
      · next hlt =>
        cases h
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [decode32_of_opImm .RV64 _ (rvOpcode_encI _ _ _ _ _)]
          unfold decodeOpImm; rw [rvFunct3_encI, extract_f6_encI_shift6]; rfl
        · exact decode32Zbb_none_of_zbs_imm64 _ _ _ _ _ (by decide)
        · unfold decode32Zba; rw [rvOpcode_encI]; rfl
        · unfold decode32Zbs
          rw [rvOpcode_encI, rvFunct3_encI, extract_f6_encI_shift6, extract_sh6_encI,
            rvRd_encI, rvRs1_encI, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
      · cases h
  | _ => cases h

private theorem decode32Zbkb_encode32Zbkb (x : Xlen) (ins : Instr) (w : BitVec 32)
    (h : encode32Zbkb x ins = some w) :
    decode32 x w = none ∧
    (decode32Zbb x w = none ∨ decode32Zbb x w = some ins) ∧
    decode32Zba w = none ∧ decode32Zbs x w = none ∧ decode32Zbkb x w = some ins := by
  rcases ins with ⟨op⟩
  cases op with
  | ZEXT_H rd rs1 =>
    cases x with
    | RV64 => cases h
    | RV32 =>
      cases h
      refine ⟨?_, .inr ?_, ?_, ?_, ?_⟩
      · rw [decode32_of_opReg .RV32 _ (rvOpcode_encR _ _ _ _ _ _)]
        unfold decodeOpReg; rw [rvFunct7_encR]; rfl
      · unfold decode32Zbb
        rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRs2_encR, rvRd_encR, rvRs1_encR,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
      · unfold decode32Zba; rw [rvOpcode_encR, rvFunct7_encR]; rfl
      · unfold decode32Zbs; rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR]; rfl
      · unfold decode32Zbkb
        rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRs2_encR, rvRd_encR, rvRs1_encR,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | PACK rd rs1 rs2 =>
    cases x with
    | RV32 =>
      unfold encode32Zbkb at h; dsimp only at h
      cases hrs : (rs2 == .x0)
      · simp only [hrs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        have hnz := reg_toBitVec5_ne_zero hrs
        refine ⟨?_, .inl ?_, ?_, ?_, ?_⟩
        · rw [decode32_of_opReg .RV32 _ (rvOpcode_encR _ _ _ _ _ _)]
          unfold decodeOpReg; rw [rvFunct7_encR]; rfl
        · unfold decode32Zbb
          rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRs2_encR, hnz]; rfl
        · unfold decode32Zba; rw [rvOpcode_encR, rvFunct7_encR]; rfl
        · unfold decode32Zbs; rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR]; rfl
        · unfold decode32Zbkb
          rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRs2_encR, hnz, rvRd_encR, rvRs1_encR,
            Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
      · simp only [hrs, ↓reduceIte] at h; cases h
    | RV64 =>
      cases h
      refine ⟨?_, .inl ?_, ?_, ?_, ?_⟩
      · rw [decode32_of_opReg .RV64 _ (rvOpcode_encR _ _ _ _ _ _)]
        unfold decodeOpReg; rw [rvFunct7_encR]; rfl
      · unfold decode32Zbb
        rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRs2_encR]
        cases (rs2.toBitVec5 == 0#5) <;> rfl
      · unfold decode32Zba; rw [rvOpcode_encR, rvFunct7_encR]; rfl
      · unfold decode32Zbs; rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR]; rfl
      · unfold decode32Zbkb
        rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | PACKH rd rs1 rs2 =>
    cases h
    refine ⟨?_, .inl ?_, ?_, ?_, ?_⟩
    · rw [decode32_of_opReg x _ (rvOpcode_encR _ _ _ _ _ _)]
      unfold decodeOpReg; rw [rvFunct7_encR]; rfl
    · unfold decode32Zbb; rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR]; rfl
    · unfold decode32Zba; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zbs; rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR]; rfl
    · unfold decode32Zbkb
      rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | BREV8 rd rs1 =>
    cases h
    refine ⟨?_, .inl ?_, ?_, ?_, ?_⟩
    · rw [decode32_of_opImm x _ (rvOpcode_encI _ _ _ _ _)]
      unfold decodeOpImm
      cases x <;> rw [rvFunct3_encI]
      · rw [extract_f7_imm12_encI]; rfl
      · rw [extract_f6_imm12_encI]; rfl
    · unfold decode32Zbb
      cases x <;> rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI]
      · rw [extract_f7_imm12_encI]; rfl
      · rw [extract_f6_imm12_encI]; rfl
    · unfold decode32Zba; rw [rvOpcode_encI]; rfl
    · unfold decode32Zbs
      cases x <;> rw [rvOpcode_encI, rvFunct3_encI]
      · rw [extract_f7_imm12_encI]; rfl
      · rw [extract_f6_imm12_encI]; rfl
    · unfold decode32Zbkb
      rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, rvRd_encI, rvRs1_encI,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | ZIP rd rs1 | UNZIP rd rs1 =>
    cases x with
    | RV64 => cases h
    | RV32 =>
      cases h
      refine ⟨?_, .inl ?_, ?_, ?_, ?_⟩
      · rw [decode32_of_opImm .RV32 _ (rvOpcode_encI _ _ _ _ _)]
        unfold decodeOpImm; rw [rvFunct3_encI, extract_f7_imm12_encI]; rfl
      · unfold decode32Zbb
        rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, extract_f7_imm12_encI]; rfl
      · unfold decode32Zba; rw [rvOpcode_encI]; rfl
      · unfold decode32Zbs; rw [rvOpcode_encI, rvFunct3_encI, extract_f7_imm12_encI]; rfl
      · unfold decode32Zbkb
        rw [rvOpcode_encI, rvFunct3_encI, extract_imm12_encI, rvRd_encI, rvRs1_encI,
          Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | _ => cases h

private theorem decode32Zbkc_encode32Zbkc (x : Xlen) (ins : Instr) (w : BitVec 32)
    (h : encode32Zbkc ins = some w) :
    decode32 x w = none ∧ decode32Zbb x w = none ∧ decode32Zba w = none ∧
    decode32Zbs x w = none ∧ decode32Zbkb x w = none ∧ decode32Zbkc w = some ins := by
  rcases ins with ⟨op⟩
  cases op with
  | CLMUL rd rs1 rs2 | CLMULH rd rs1 rs2 =>
    cases h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [decode32_of_opReg x _ (rvOpcode_encR _ _ _ _ _ _)]
      unfold decodeOpReg; rw [rvFunct7_encR]; rfl
    · unfold decode32Zbb; rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR]; rfl
    · unfold decode32Zba; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zbs; rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR]; rfl
    · unfold decode32Zbkb; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zbkc
      rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | _ => cases h

private theorem decode32Zicond_encode32Zicond (x : Xlen) (ins : Instr) (w : BitVec 32)
    (h : encode32Zicond ins = some w) :
    decode32 x w = none ∧ decode32Zbb x w = none ∧ decode32Zba w = none ∧
    decode32Zbs x w = none ∧ decode32Zbkb x w = none ∧ decode32Zbkc w = none ∧
    decode32Zicond w = some ins := by
  rcases ins with ⟨op⟩
  cases op with
  | CZERO_EQZ rd rs1 rs2 | CZERO_NEZ rd rs1 rs2 =>
    cases h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [decode32_of_opReg x _ (rvOpcode_encR _ _ _ _ _ _)]
      unfold decodeOpReg; rw [rvFunct7_encR]; rfl
    · unfold decode32Zbb; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zba; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zbs; rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR]; rfl
    · unfold decode32Zbkb; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zbkc; rw [rvOpcode_encR, rvFunct7_encR]; rfl
    · unfold decode32Zicond
      rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | _ => cases h

private theorem ite_none_of_eq_none {α : Type} (b : Bool) {o : Option α} (h : o = none) :
    (if b then o else none) = none := by
  cases b <;> simp [h]

/-- Full configuration-aware 32-bit encode/decode round-trip theorem (covering RV32IM, RV64IM,
Zifencei, Zbb, Zba, Zbs, Zbkb, Zbkc, and Zicond when enabled in `cfg`, strictly `<= std3`). -/
theorem decode32With_encode32With (cfg : Config) (ins : Instr) (w : BitVec 32)
    (h : encode32With cfg ins = some w) : decode32With cfg w = some ins := by
  unfold encode32With at h
  rcases opt_orElse_eq_some h with h0 | ⟨_, h⟩
  · exact decode32With_of_decode32 cfg w ins (decode32_encode32 cfg.xlen ins w h0)
  rcases opt_orElse_eq_some h with h1 | ⟨_, h⟩
  · cases hz : cfg.hasZbb <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at h1
    · cases h1
    · unfold decode32With
      rw [decode32_none_of_encode32Zbb cfg.xlen ins w h1, hz,
        decode32Zbb_encode32Zbb cfg.xlen ins w h1]; rfl
  rcases opt_orElse_eq_some h with h2 | ⟨_, h⟩
  · cases hz : cfg.hasZba <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at h2
    · cases h2
    · obtain ⟨hd, hzbb, hzba⟩ := decode32Zba_encode32Zba cfg.xlen ins w h2
      unfold decode32With
      rw [hd, ite_none_of_eq_none cfg.hasZbb hzbb, hz, hzba]; rfl
  rcases opt_orElse_eq_some h with h3 | ⟨_, h⟩
  · cases hz : cfg.hasZbs <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at h3
    · cases h3
    · obtain ⟨hd, hzbb, hzba, hzbs⟩ := decode32Zbs_encode32Zbs cfg.xlen ins w h3
      unfold decode32With
      rw [hd, ite_none_of_eq_none cfg.hasZbb hzbb, ite_none_of_eq_none cfg.hasZba hzba,
        hz, hzbs]; rfl
  rcases opt_orElse_eq_some h with h4 | ⟨_, h⟩
  · cases hz : cfg.hasZbkb <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at h4
    · cases h4
    · obtain ⟨hd, hzbb, hzba, hzbs, hzbkb⟩ := decode32Zbkb_encode32Zbkb cfg.xlen ins w h4
      unfold decode32With
      rcases hzbb with hzbb | hzbb
      · rw [hd, ite_none_of_eq_none cfg.hasZbb hzbb, ite_none_of_eq_none cfg.hasZba hzba,
          ite_none_of_eq_none cfg.hasZbs hzbs, hz, hzbkb]; rfl
      · cases hbb : cfg.hasZbb
        · rw [hd, ite_none_of_eq_none cfg.hasZba hzba,
            ite_none_of_eq_none cfg.hasZbs hzbs, hz, hzbkb]; rfl
        · rw [hd, hzbb]; rfl
  rcases opt_orElse_eq_some h with h5 | ⟨_, h⟩
  · cases hz : cfg.hasZbkc <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at h5
    · cases h5
    · obtain ⟨hd, hzbb, hzba, hzbs, hzbkb, hzbkc⟩ := decode32Zbkc_encode32Zbkc cfg.xlen ins w h5
      unfold decode32With
      rw [hd, ite_none_of_eq_none cfg.hasZbb hzbb, ite_none_of_eq_none cfg.hasZba hzba,
        ite_none_of_eq_none cfg.hasZbs hzbs, ite_none_of_eq_none cfg.hasZbkb hzbkb,
        hz, hzbkc]; rfl
  · cases hz : cfg.hasZicond <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · obtain ⟨hd, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩ :=
        decode32Zicond_encode32Zicond cfg.xlen ins w h
      unfold decode32With
      rw [hd, ite_none_of_eq_none cfg.hasZbb hzbb, ite_none_of_eq_none cfg.hasZba hzba,
        ite_none_of_eq_none cfg.hasZbs hzbs, ite_none_of_eq_none cfg.hasZbkb hzbkb,
        ite_none_of_eq_none cfg.hasZbkc hzbkc, hz, hzic]; rfl

/-- info: 'Kraken.RISCV.decode32_encode32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.decode32_encode32

/-- info: 'Kraken.RISCV.decode32With_encode32With' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.decode32With_encode32With

end Kraken.RISCV
