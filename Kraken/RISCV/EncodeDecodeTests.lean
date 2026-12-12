module

public import Kraken.RISCV.Decode
public import Kraken.RISCV.Encode
public import Kraken.RISCV.ByteSem

@[expose] public section

namespace Kraken.RISCV.EncodeDecodeTests

/-!
# RISC-V Machine-Code Codec & ByteSem Test Suite

Golden ISA manual binary encoding vectors for RV32I, RV64I, M extension, Zifencei, system
instructions, all 27 RV32C compressed instructions, illegal/reserved encodings, label/expression
resolution (`resolveInstr`), and byte-fetching single-step execution (`stepB`).
All checks use pure kernel reduction (`rfl` / `decide`), zero `native_decide`, zero `sorry`.
-/

/-- Helper asserting bidirectional agreement between `encode32` and `decode32`. -/
private def check32 (x : Xlen) (ins : Instr) (w : BitVec 32) : Bool :=
  (encode32 x ins == some w) && (decode32 x w == some ins)

/-- Helper asserting `expandRvc .RV32` and `decode16 .RV32` produce the expected 32-bit word and
`Instr`. -/
private def check16 (c : BitVec 16) (expectedWord : BitVec 32) (expectedInstr : Instr) : Bool :=
  (expandRvc .RV32 c == some expectedWord) && (decode16 .RV32 c == some expectedInstr)

/-! ## 1. Base RV32I / RV64I Golden Binary Vectors -/

-- Upper immediates & jumps
example : check32 .RV32 ⟨.LUI .x1 0x12345⟩ 0x123450b7#32 = true := rfl
example : check32 .RV64 ⟨.LUI .x1 0x12345⟩ 0x123450b7#32 = true := rfl
example : check32 .RV32 ⟨.AUIPC .x2 0xabcde⟩ 0xabcde117#32 = true := rfl
example : check32 .RV64 ⟨.AUIPC .x2 0xabcde⟩ 0xabcde117#32 = true := rfl
example : check32 .RV32 ⟨.JAL .x1 8⟩ 0x008000ef#32 = true := rfl
example : check32 .RV32 ⟨.JAL .x0 (.int64 (-4))⟩ 0xffdff06f#32 = true := rfl
example : check32 .RV32 ⟨.JALR .x0 .x1 0⟩ 0x00008067#32 = true := rfl
example : check32 .RV32 ⟨.JALR .x1 .x5 (.int64 (-16))⟩ 0xff0280e7#32 = true := rfl

-- Conditional branches (positive and negative offsets)
example : check32 .RV32 ⟨.BEQ  .x1 .x2 8⟩               0x00208463#32 = true := rfl
example : check32 .RV32 ⟨.BEQ  .x1 .x2 (.int64 (-4))⟩   0xfe208ee3#32 = true := rfl
example : check32 .RV32 ⟨.BNE  .x3 .x4 12⟩              0x00419663#32 = true := rfl
example : check32 .RV32 ⟨.BNE  .x3 .x4 (.int64 (-8))⟩   0xfe419ce3#32 = true := rfl
example : check32 .RV32 ⟨.BLT  .x5 .x6 16⟩              0x0062c863#32 = true := rfl
example : check32 .RV32 ⟨.BLT  .x5 .x6 (.int64 (-12))⟩  0xfe62cae3#32 = true := rfl
example : check32 .RV32 ⟨.BGE  .x7 .x8 20⟩              0x0083da63#32 = true := rfl
example : check32 .RV32 ⟨.BGE  .x7 .x8 (.int64 (-16))⟩  0xfe83d8e3#32 = true := rfl
example : check32 .RV32 ⟨.BLTU .x9 .x10 24⟩             0x00a4ec63#32 = true := rfl
example : check32 .RV32 ⟨.BLTU .x9 .x10 (.int64 (-20))⟩ 0xfea4e6e3#32 = true := rfl
example : check32 .RV32 ⟨.BGEU .x11 .x12 28⟩            0x00c5fe63#32 = true := rfl
example : check32 .RV32 ⟨.BGEU .x11 .x12 (.int64 (-24))⟩ 0xfec5f4e3#32 = true := rfl

-- Loads (RV32 + RV64)
example : check32 .RV32 ⟨.LB  .x1 { base := .x2, offset := 4 }⟩            0x00410083#32 = true := rfl
example : check32 .RV32 ⟨.LH  .x1 { base := .x2, offset := .int64 (-2) }⟩  0xffe11083#32 = true := rfl
example : check32 .RV32 ⟨.LW  .x10 { base := .x2, offset := 16 }⟩          0x01012503#32 = true := rfl
example : check32 .RV64 ⟨.LD  .x10 { base := .x2, offset := 24 }⟩          0x01813503#32 = true := rfl
example : check32 .RV32 ⟨.LBU .x3 { base := .x4, offset := 1 }⟩            0x00124183#32 = true := rfl
example : check32 .RV32 ⟨.LHU .x3 { base := .x4, offset := 2 }⟩            0x00225183#32 = true := rfl
example : check32 .RV64 ⟨.LWU .x3 { base := .x4, offset := .int64 (-4) }⟩  0xffc26183#32 = true := rfl

-- Stores (RV32 + RV64)
example : check32 .RV32 ⟨.SB .x1 { base := .x2, offset := 3 }⟩             0x001101a3#32 = true := rfl
example : check32 .RV32 ⟨.SH .x1 { base := .x2, offset := .int64 (-2) }⟩   0xfe111f23#32 = true := rfl
example : check32 .RV32 ⟨.SW .x10 { base := .x2, offset := 16 }⟩           0x00a12823#32 = true := rfl
example : check32 .RV64 ⟨.SD .x10 { base := .x2, offset := .int64 (-8) }⟩  0xfea13c23#32 = true := rfl

-- Integer register-immediate (RV32 + RV64)
example : check32 .RV32 ⟨.ADDI  .x0 .x0 0⟩               0x00000013#32 = true := rfl
example : check32 .RV32 ⟨.ADDI  .x1 .x2 (.int64 (-1))⟩   0xfff10093#32 = true := rfl
example : check32 .RV32 ⟨.SLTI  .x3 .x4 42⟩              0x02a22193#32 = true := rfl
example : check32 .RV32 ⟨.SLTIU .x3 .x4 (.int64 (-1))⟩   0xfff23193#32 = true := rfl
example : check32 .RV32 ⟨.XORI  .x5 .x6 0xff⟩            0x0ff34293#32 = true := rfl
example : check32 .RV32 ⟨.ORI   .x5 .x6 0x10⟩            0x01036293#32 = true := rfl
example : check32 .RV32 ⟨.ANDI  .x5 .x6 0x0f⟩            0x00f37293#32 = true := rfl
example : check32 .RV32 ⟨.SLLI  .x1 .x2 31⟩              0x01f11093#32 = true := rfl
example : check32 .RV32 ⟨.SRLI  .x1 .x2 5⟩               0x00515093#32 = true := rfl
example : check32 .RV32 ⟨.SRAI  .x1 .x2 5⟩               0x40515093#32 = true := rfl
example : check32 .RV64 ⟨.SLLI  .x1 .x2 32⟩              0x02011093#32 = true := rfl
example : check32 .RV64 ⟨.SRLI  .x1 .x2 63⟩              0x03f15093#32 = true := rfl
example : check32 .RV64 ⟨.SRAI  .x1 .x2 63⟩              0x43f15093#32 = true := rfl

-- RV64I 32-bit word register-immediate
example : check32 .RV64 ⟨.ADDIW .x10 .x11 (.int64 (-5))⟩ 0xffb5851b#32 = true := rfl
example : check32 .RV64 ⟨.SLLIW .x10 .x11 7⟩    0x0075951b#32 = true := rfl
example : check32 .RV64 ⟨.SRLIW .x10 .x11 7⟩    0x0075d51b#32 = true := rfl
example : check32 .RV64 ⟨.SRAIW .x10 .x11 7⟩    0x4075d51b#32 = true := rfl

-- Integer register-register (RV32 + RV64)
example : check32 .RV32 ⟨.ADD  .x1 .x2 .x3⟩     0x003100b3#32 = true := rfl
example : check32 .RV32 ⟨.SUB  .x1 .x2 .x3⟩     0x403100b3#32 = true := rfl
example : check32 .RV32 ⟨.SLL  .x1 .x2 .x3⟩     0x003110b3#32 = true := rfl
example : check32 .RV32 ⟨.SLT  .x1 .x2 .x3⟩     0x003120b3#32 = true := rfl
example : check32 .RV32 ⟨.SLTU .x1 .x2 .x3⟩     0x003130b3#32 = true := rfl
example : check32 .RV32 ⟨.XOR  .x1 .x2 .x3⟩     0x003140b3#32 = true := rfl
example : check32 .RV32 ⟨.SRL  .x1 .x2 .x3⟩     0x003150b3#32 = true := rfl
example : check32 .RV32 ⟨.SRA  .x1 .x2 .x3⟩     0x403150b3#32 = true := rfl
example : check32 .RV32 ⟨.OR   .x1 .x2 .x3⟩     0x003160b3#32 = true := rfl
example : check32 .RV32 ⟨.AND  .x1 .x2 .x3⟩     0x003170b3#32 = true := rfl

-- RV64I 32-bit word register-register
example : check32 .RV64 ⟨.ADDW .x1 .x2 .x3⟩     0x003100bb#32 = true := rfl
example : check32 .RV64 ⟨.SUBW .x1 .x2 .x3⟩     0x403100bb#32 = true := rfl
example : check32 .RV64 ⟨.SLLW .x1 .x2 .x3⟩     0x003110bb#32 = true := rfl
example : check32 .RV64 ⟨.SRLW .x1 .x2 .x3⟩     0x003150bb#32 = true := rfl
example : check32 .RV64 ⟨.SRAW .x1 .x2 .x3⟩     0x403150bb#32 = true := rfl

-- M extension (RV32M + RV64M)
example : check32 .RV32 ⟨.MUL    .x10 .x11 .x12⟩ 0x02c58533#32 = true := rfl
example : check32 .RV32 ⟨.MULH   .x10 .x11 .x12⟩ 0x02c59533#32 = true := rfl
example : check32 .RV32 ⟨.MULHSU .x10 .x11 .x12⟩ 0x02c5a533#32 = true := rfl
example : check32 .RV32 ⟨.MULHU  .x10 .x11 .x12⟩ 0x02c5b533#32 = true := rfl
example : check32 .RV32 ⟨.DIV    .x10 .x11 .x12⟩ 0x02c5c533#32 = true := rfl
example : check32 .RV32 ⟨.DIVU   .x10 .x11 .x12⟩ 0x02c5d533#32 = true := rfl
example : check32 .RV32 ⟨.REM    .x10 .x11 .x12⟩ 0x02c5e533#32 = true := rfl
example : check32 .RV32 ⟨.REMU   .x10 .x11 .x12⟩ 0x02c5f533#32 = true := rfl

example : check32 .RV64 ⟨.MULW   .x10 .x11 .x12⟩ 0x02c5853b#32 = true := rfl
example : check32 .RV64 ⟨.DIVW   .x10 .x11 .x12⟩ 0x02c5c53b#32 = true := rfl
example : check32 .RV64 ⟨.DIVUW  .x10 .x11 .x12⟩ 0x02c5d53b#32 = true := rfl
example : check32 .RV64 ⟨.REMW   .x10 .x11 .x12⟩ 0x02c5e53b#32 = true := rfl
example : check32 .RV64 ⟨.REMUW  .x10 .x11 .x12⟩ 0x02c5f53b#32 = true := rfl

-- Memory ordering and environment
example : check32 .RV32 ⟨.FENCE 0xF#4 0xF#4⟩ 0x0ff0000f#32 = true := rfl
example : check32 .RV32 ⟨.FENCE 0x3#4 0x3#4⟩ 0x0330000f#32 = true := rfl
example : decode32 .RV32 0x8330000f#32 = some ⟨.FENCE 0x3#4 0x3#4⟩ := rfl -- FENCE.TSO (fm=0b1000)
example : decode32 .RV32 0x0330800f#32 = some ⟨.FENCE 0x3#4 0x3#4⟩ := rfl -- FENCE with rs1!=0 (§2.7)
example : decode32 .RV32 0x0330008f#32 = some ⟨.FENCE 0x3#4 0x3#4⟩ := rfl -- FENCE with rd!=0 (§2.7)
example : check32 .RV32 ⟨.FENCE_I⟩           0x0000100f#32 = true := rfl
example : decode32 .RV32 0x0010100f#32 = some ⟨.FENCE_I⟩ := rfl          -- FENCE.I with imm!=0 (Zifencei §3.1)
example : check32 .RV32 ⟨.ECALL⟩             0x00000073#32 = true := rfl
example : check32 .RV32 ⟨.EBREAK⟩            0x00100073#32 = true := rfl
example : check32 .RV64 ⟨.FENCE_I⟩           0x0000100f#32 = true := rfl
example : check32 .RV64 ⟨.ECALL⟩             0x00000073#32 = true := rfl
example : check32 .RV64 ⟨.EBREAK⟩            0x00100073#32 = true := rfl

/-! ## 2. RV32C Compressed Golden Vectors (All 27 Forms) -/

-- Quadrant 0
example : check16 0x0040#16 0x00410413#32 ⟨.ADDI .x8 .x2 4⟩ = true := rfl
example : check16 0x1fe4#16 0x3fc10493#32 ⟨.ADDI .x9 .x2 1020⟩ = true := rfl
example : check16 0x4444#16 0x00c42483#32 ⟨.LW .x9 { base := .x8, offset := 12 }⟩ = true := rfl
example : check16 0x45e8#16 0x04c5a503#32 ⟨.LW .x10 { base := .x11, offset := 76 }⟩ = true := rfl
example : check16 0xc444#16 0x00942623#32 ⟨.SW .x9 { base := .x8, offset := 12 }⟩ = true := rfl

-- Quadrant 1
example : check16 0x0001#16 0x00000013#32 ⟨.ADDI .x0 .x0 0⟩ = true := rfl
example : check16 0x157d#16 0xfff50513#32 ⟨.ADDI .x10 .x10 (.int64 (-1))⟩ = true := rfl
example : check16 0x0515#16 0x00550513#32 ⟨.ADDI .x10 .x10 5⟩ = true := rfl
example : check16 0x2021#16 0x008000ef#32 ⟨.JAL .x1 8⟩ = true := rfl
example : check16 0x3ffd#16 0xfffff0ef#32 ⟨.JAL .x1 (.int64 (-2))⟩ = true := rfl
example : check16 0x557d#16 0xfff00513#32 ⟨.ADDI .x10 .x0 (.int64 (-1))⟩ = true := rfl
example : check16 0x717d#16 0xff010113#32 ⟨.ADDI .x2 .x2 (.int64 (-16))⟩ = true := rfl
example : check16 0x6105#16 0x02010113#32 ⟨.ADDI .x2 .x2 32⟩ = true := rfl
example : check16 0x757d#16 0xfffff537#32 ⟨.LUI .x10 0xfffff⟩ = true := rfl
example : check16 0x6505#16 0x00001537#32 ⟨.LUI .x10 1⟩ = true := rfl
example : check16 0x6005#16 0x00001037#32 ⟨.LUI .x0 1⟩ = true := rfl -- C.LUI x0, 1 (legal RV32C HINT, §16.4/§16.8)
example : check16 0x800d#16 0x00345413#32 ⟨.SRLI .x8 .x8 3⟩ = true := rfl
example : check16 0x8491#16 0x4044d493#32 ⟨.SRAI .x9 .x9 4⟩ = true := rfl
example : check16 0x997d#16 0xfff57513#32 ⟨.ANDI .x10 .x10 (.int64 (-1))⟩ = true := rfl
example : check16 0x8c05#16 0x40940433#32 ⟨.SUB .x8 .x8 .x9⟩ = true := rfl
example : check16 0x8c25#16 0x00944433#32 ⟨.XOR .x8 .x8 .x9⟩ = true := rfl
example : check16 0x8c45#16 0x00946433#32 ⟨.OR  .x8 .x8 .x9⟩ = true := rfl
example : check16 0x8c65#16 0x00947433#32 ⟨.AND .x8 .x8 .x9⟩ = true := rfl
example : check16 0xa021#16 0x0080006f#32 ⟨.JAL .x0 8⟩ = true := rfl
example : check16 0xc011#16 0x00040263#32 ⟨.BEQ .x8 .x0 4⟩ = true := rfl
example : check16 0xfcfd#16 0xfe049fe3#32 ⟨.BNE .x9 .x0 (.int64 (-2))⟩ = true := rfl

-- Quadrant 2
example : check16 0x051e#16 0x00751513#32 ⟨.SLLI .x10 .x10 7⟩ = true := rfl
example : check16 0x40b2#16 0x00c12083#32 ⟨.LW .x1 { base := .x2, offset := 12 }⟩ = true := rfl
example : check16 0x8082#16 0x00008067#32 ⟨.JALR .x0 .x1 0⟩ = true := rfl
example : check16 0x852e#16 0x00b00533#32 ⟨.ADD .x10 .x0 .x11⟩ = true := rfl
example : check16 0x9002#16 0x00100073#32 ⟨.EBREAK⟩ = true := rfl
example : check16 0x9282#16 0x000280e7#32 ⟨.JALR .x1 .x5 0⟩ = true := rfl
example : check16 0x952e#16 0x00b50533#32 ⟨.ADD .x10 .x10 .x11⟩ = true := rfl
example : check16 0xc606#16 0x00112623#32 ⟨.SW .x1 { base := .x2, offset := 12 }⟩ = true := rfl

/-! ## 3. Illegal, Reserved, & Out-of-Range Encodings Return `none` -/

-- Illegal 32-bit words
example : decode32 .RV32 0x00000000#32 = none := rfl
example : decode32 .RV32 0xffffffff#32 = none := rfl
example : decode32 .RV32 0x02011093#32 = none := rfl -- SLLI with shamt[5]=1 on RV32
example : decode32 .RV32 0x02015093#32 = none := rfl -- SRLI with shamt[5]=1 on RV32
example : decode32 .RV32 0x42015093#32 = none := rfl -- SRAI with shamt[5]=1 on RV32
example : decode32 .RV64 0x0205951b#32 = none := rfl -- SLLIW with shamt[5]=1 on RV64
example : decode32 .RV64 0x0205d51b#32 = none := rfl -- SRLIW with shamt[5]=1 on RV64
example : decode32 .RV64 0x4205d51b#32 = none := rfl -- SRAIW with shamt[5]=1 on RV64
example : decode32 .RV32 0x01813503#32 = none := rfl -- LD on RV32
example : decode32 .RV32 0xffc26183#32 = none := rfl -- LWU on RV32
example : decode32 .RV32 0xfea13c23#32 = none := rfl -- SD on RV32
example : decode32 .RV32 0xffb5851b#32 = none := rfl -- ADDIW on RV32
example : decode32 .RV32 0x003100bb#32 = none := rfl -- ADDW on RV32
example : decode32 .RV32 0x02c5853b#32 = none := rfl -- MULW on RV32
example : decode32 .RV32 0x00009067#32 = none := rfl -- JALR with funct3=1
example : decode32 .RV32 0x0020a463#32 = none := rfl -- Branch with funct3=2
example : decode32 .RV32 0x0020b463#32 = none := rfl -- Branch with funct3=3
example : decode32 .RV64 0x00017083#32 = none := rfl -- Load with funct3=7
example : decode32 .RV64 0x00114023#32 = none := rfl -- Store with funct3=4
example : decode32 .RV32 0x0000200f#32 = none := rfl -- MISC-MEM with reserved funct3=2
example : decode32 .RV32 0x00200073#32 = none := rfl -- Unknown SYSTEM word

-- Illegal 16-bit RV32C halfwords & RV64C placeholder
example : expandRvc .RV32 0x0000#16 = none := rfl -- All-zeros permanently illegal
example : expandRvc .RV32 0x0004#16 = none := rfl -- C.ADDI4SPN with nzuimm=0
example : expandRvc .RV32 0x6101#16 = none := rfl -- C.ADDI16SP with nzimm=0
example : expandRvc .RV32 0x6501#16 = none := rfl -- C.LUI with nzimm=0
example : expandRvc .RV32 0x6001#16 = none := rfl -- C.LUI x0 with nzimm=0 (reserved)
example : expandRvc .RV32 0x900d#16 = none := rfl -- C.SRLI with shamt[5]=1
example : expandRvc .RV32 0x9491#16 = none := rfl -- C.SRAI with shamt[5]=1
example : expandRvc .RV32 0x9c05#16 = none := rfl -- C.SUB with bit12=1 (reserved on RV32C)
example : expandRvc .RV32 0x151e#16 = none := rfl -- C.SLLI with shamt[5]=1
example : expandRvc .RV32 0x4032#16 = none := rfl -- C.LWSP with rd=x0
example : expandRvc .RV32 0x8002#16 = none := rfl -- C.JR with rs1=x0 (reserved)
example : expandRvc .RV32 0x0003#16 = none := rfl -- Quadrant 3 (not compressed)
example : expandRvc .RV64 0x0001#16 = none := rfl -- RV64C not yet enabled
example : decode16  .RV64 0x0001#16 = none := rfl

-- Out-of-range / unresolved `encode32` inputs
example : encode32 .RV32 ⟨.ADDI .x1 .x2 (.label "foo")⟩ = none := rfl
example : encode32 .RV32 ⟨.ADDI .x1 .x2 2048⟩ = none := rfl
example : encode32 .RV32 ⟨.ADDI .x1 .x2 (.int64 (-2049))⟩ = none := rfl
example : encode32 .RV32 ⟨.BEQ .x1 .x2 3⟩ = none := rfl      -- Odd branch offset
example : encode32 .RV32 ⟨.BEQ .x1 .x2 4096⟩ = none := rfl   -- Out of signed 13-bit range
example : encode32 .RV32 ⟨.JAL .x1 1⟩ = none := rfl          -- Odd jump offset
example : encode32 .RV32 ⟨.LUI .x1 (.int64 (-1))⟩ = none := rfl -- Non-canonical negative U-imm
example : encode32 .RV32 ⟨.LUI .x1 0x100000⟩ = none := rfl   -- Out of 20-bit U-imm range
example : encode32 .RV32 ⟨.SLLI .x1 .x2 32⟩ = none := rfl    -- RV32 shift >= 32
example : encode32 .RV64 ⟨.SLLI .x1 .x2 64⟩ = none := rfl    -- RV64 shift >= 64
example : encode32 .RV64 ⟨.SLLIW .x1 .x2 32⟩ = none := rfl   -- RV64 *W shift >= 32
example : encode32 .RV32 ⟨.LD .x1 { base := .x2, offset := 0 }⟩ = none := rfl
example : encode32 .RV32 ⟨.MULW .x1 .x2 .x3⟩ = none := rfl

-- Exact min/max immediate boundaries for encode32 (round-tripping through decode32)
private def roundtrips32 (x : Xlen) (ins : Instr) : Bool :=
  match encode32 x ins with
  | some w => decode32 x w == some ins
  | none   => false

example : roundtrips32 .RV32 ⟨.BEQ .x1 .x2 (.int64 (-4096))⟩ = true := rfl    -- B-type min (-4096)
example : roundtrips32 .RV32 ⟨.BEQ .x1 .x2 4094⟩ = true := rfl                -- B-type max (+4094)
example : encode32 .RV32 ⟨.BEQ .x1 .x2 (.int64 (-4098))⟩ = none := rfl        -- B-type below min
example : roundtrips32 .RV32 ⟨.JAL .x1 (.int64 (-1048576))⟩ = true := rfl     -- J-type min (-2^20)
example : roundtrips32 .RV32 ⟨.JAL .x1 1048574⟩ = true := rfl                 -- J-type max (2^20 - 2)
example : encode32 .RV32 ⟨.JAL .x1 (.int64 (-1048578))⟩ = none := rfl         -- J-type below min
example : encode32 .RV32 ⟨.JAL .x1 1048576⟩ = none := rfl                     -- J-type above max
example : roundtrips32 .RV32 ⟨.LUI .x1 0⟩ = true := rfl                       -- U-type min (0)
example : roundtrips32 .RV32 ⟨.LUI .x1 0xfffff⟩ = true := rfl                 -- U-type max (2^20 - 1)
example : roundtrips32 .RV32 ⟨.ADDI .x1 .x2 (.int64 (-2048))⟩ = true := rfl   -- I-type min (-2048)
example : roundtrips32 .RV32 ⟨.ADDI .x1 .x2 2047⟩ = true := rfl               -- I-type max (+2047)
example : roundtrips32 .RV32 ⟨.SW .x1 { base := .x2, offset := .int64 (-2048) }⟩ = true := rfl
example : roundtrips32 .RV32 ⟨.SW .x1 { base := .x2, offset := 2047 }⟩ = true := rfl

-- All 10 RV32C HINT encodings (RISC-V Unprivileged Spec §16.8: legal, expand to x0-dest or nop)
example : (decode16 .RV32 0x0005#16).isSome = true := rfl -- C.NOP with nzimm != 0
example : (decode16 .RV32 0x0501#16).isSome = true := rfl -- C.ADDI rd != 0, nzimm = 0
example : (decode16 .RV32 0x4005#16).isSome = true := rfl -- C.LI x0, imm
example : (decode16 .RV32 0x6005#16).isSome = true := rfl -- C.LUI x0, nzimm
example : (decode16 .RV32 0x0006#16).isSome = true := rfl -- C.SLLI x0, shamt
example : (decode16 .RV32 0x0502#16).isSome = true := rfl -- C.SLLI rd != 0, shamt = 0
example : (decode16 .RV32 0x8001#16).isSome = true := rfl -- C.SRLI rd', shamt = 0
example : (decode16 .RV32 0x8401#16).isSome = true := rfl -- C.SRAI rd', shamt = 0
example : (decode16 .RV32 0x8006#16).isSome = true := rfl -- C.MV x0, rs2 != 0
example : (decode16 .RV32 0x9006#16).isSome = true := rfl -- C.ADD x0, rs2 != 0

/-! ## 4. Resolution (`resolveInstr`) & Byte-Fetching (`stepB`) Smoke Checks -/

-- `resolveInstr` resolves labels, PC-relative branch offsets, and `%hi`/`%lo` into encodable ops
example :
    letI : Kraken.Labels := ⟨fun l => if l == "target" then some 0x1010 else none⟩
    let p : Std.Rco Int64 := ⟨0x1000, 0x1004⟩
    let resolved := resolveInstr p ⟨.BEQ .x1 .x2 (.label "target")⟩
    resolved = ⟨.BEQ .x1 .x2 16⟩ ∧
      (encode32 .RV32 resolved).bind (decode32 .RV32) = some resolved := by
  decide

example :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    let p : Std.Rco Int64 := ⟨0x1000, 0x1004⟩
    let resolved := resolveInstr p ⟨.LUI .x10 (.hi20 0x80000000)⟩
    resolved = ⟨.LUI .x10 0x80000⟩ ∧
      encode32 .RV32 resolved = some 0x80000537#32 := by
  decide

-- `resolveInstr` + `encode32` consistently rejects negative `LUI` immediates
example :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    let p : Std.Rco Int64 := ⟨0x1000, 0x1004⟩
    encode32 .RV32 (resolveInstr p ⟨.LUI .x10 (.int64 (-1))⟩) = none := rfl

-- End-to-end `stepB` on mixed 32-bit + 16-bit RV32C instruction stream (`c.addi a0, 5` + `c.ret`)
private def rv32cSampleImg : ByteArray :=
  ByteArray.mk #[
    0x15, 0x05, -- 0x0515: c.addi a0, 5 (2 bytes)
    0x82, 0x80  -- 0x8082: c.jr ra      (2 bytes)
  ]

example :
    (let base : BitVec 32 := 0x1000#32
     let st0 : MachineState 32 :=
       { data := { regs := { X1 := 0x2000#32, X10 := 10#32 } }, pc := 0x1000 }
     match (stepB .rv32imc rv32cSampleImg base st0 .done).run 0 with
     | .error e => Except.error e
     | .ok st1 =>
       match (stepB .rv32imc rv32cSampleImg base st1 .done).run 0 with
       | .error e => Except.error e
       | .ok st2 => Except.ok (st2.data.regs.X10, st2.pc)) =
    Except.ok (0x0000000f#32, 0x2000) := rfl

-- Compressed instruction rejected when C extension is disabled
example :
    let base : BitVec 32 := 0x1000#32
    let st0 : MachineState 32 := { data := {}, pc := 0x1000 }
    stepB .rv32im rv32cSampleImg base st0 .done =
      .unimplemented "compressed instruction with C disabled" := rfl

-- Misaligned JALR target raises `.gp_unaligned` when C is disabled (`IALIGN = 4`)
private def rv32JalrImg : ByteArray :=
  ByteArray.mk #[0x67, 0x80, 0x00, 0x00] -- 0x00008067: jalr x0, 0(x1)

example :
    let base : BitVec 32 := 0x1000#32
    let st0 : MachineState 32 := { data := { regs := { X1 := 0x2002#32 } }, pc := 0x1000 }
    stepB .rv32im rv32JalrImg base st0 .done =
      .require_exec_access ⟨0x1000, 0x1004⟩ (fun _ => .gp_unaligned 0x2002#32 4) := rfl

-- RV32 JAL/Branch PC wrap-around modulo 2^32 (RISC-V Spec §2.5)
private def rv32JalWrapImg : ByteArray :=
  ByteArray.mk #[0x6f, 0xf0, 0xdf, 0xff] -- 0xffdff06f: jal x0, -4

example :
    let base : BitVec 32 := 0#32
    let st0 : MachineState 32 := { data := {}, pc := 0 }
    ((stepB .rv32im rv32JalWrapImg base st0 .done).run 0).map (·.pc) =
      Except.ok 0x00000000fffffffc := rfl

private def rv32BeqWrapImg : ByteArray :=
  ByteArray.mk #[0x63, 0x02, 0x00, 0x00] -- 0x00000263: beq x0, x0, +4

example :
    let base : BitVec 32 := 0xfffffffc#32
    let st0 : MachineState 32 := { data := {}, pc := 0x00000000fffffffc }
    ((stepB .rv32im rv32BeqWrapImg base st0 .done).run 0).map (·.pc) =
      Except.ok 0 := rfl

-- Symbolic 1-step fetch lemmas `byteStep1_of_fetch32` and `byteStep1_of_fetch16`
example (d : MachineData 32) :
    byteStep1 .rv32im rv32JalWrapImg 0#32 ⟨d, 0⟩
      (fun st' => st'.pc = 0x00000000fffffffc ∧ st'.data = d) := by
  refine byteStep1_of_fetch32 (ins := ⟨.JAL .x0 (.int64 (-4))⟩)
    (by dsimp; decide) (by dsimp; decide) (by dsimp; decide) (by dsimp; decide) ?_
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  simp [Kraken.Effects.All, ConstExpr.evalBranchTarget, RegFile.set]

example (d : MachineData 32) :
    byteStep1 .rv32imc rv32cSampleImg 0x1000#32 ⟨d, 0x1000⟩
      (fun st' => st'.pc = 0x1002 ∧ st'.data.regs.X10 = d.regs.X10 + 5#32) := by
  refine byteStep1_of_fetch16 (ins := ⟨.ADDI .x10 .x10 5⟩)
    rfl (by dsimp; decide) (by dsimp; decide) (by dsimp; decide) (by dsimp; decide) ?_
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  simp [Kraken.Effects.All, ConstExpr.interp!, RegFile.get, RegFile.set]

-- `stepB` edge cases:
-- (1) Not-taken branch with misaligned target (+2) does NOT fault when C is disabled (RISC-V Spec §2.5)
private def rv32BeqMisalignedImg : ByteArray :=
  ByteArray.mk #[0x63, 0x01, 0x20, 0x00] -- 0x00200163: beq x0, x2, +2

example :
    let base : BitVec 32 := 0x1000#32
    let st0 : MachineState 32 := { data := { regs := { X2 := 1#32 } }, pc := 0x1000 }
    ((stepB .rv32im rv32BeqMisalignedImg base st0 .done).run 0).map (·.pc) =
      Except.ok 0x1004 := rfl

-- (2) Misaligned fetch PC faults with `.gp_unaligned`
example :
    let base : BitVec 32 := 0x1000#32
    let st0 : MachineState 32 := { data := {}, pc := 0x1002 }
    stepB .rv32im rv32BeqMisalignedImg base st0 .done =
      .gp_unaligned 0x1002#32 4 := rfl

-- (3) Truncated 32-bit instruction at end of image returns `.unimplemented`
private def rv32TruncatedImg : ByteArray :=
  ByteArray.mk #[0x13, 0x00] -- low 2 bits = 0b11 (32-bit instr), but only 2 bytes in image

example :
    let base : BitVec 32 := 0x1000#32
    let st0 : MachineState 32 := { data := {}, pc := 0x1000 }
    (match stepB .rv32im rv32TruncatedImg base st0 .done with
     | .unimplemented _ => true
     | _ => false) = true := rfl

-- (4) Stuttering when PC lies outside the image
example :
    let base : BitVec 32 := 0x1000#32
    let st0 : MachineState 32 := { data := { regs := { X10 := 42#32 } }, pc := 0x2000 }
    stepB .rv32im rv32JalrImg base st0 .done = .done st0 := rfl

-- (5) RV64 higher-half address (bit 63 set) fetches and advances cleanly
private def rv64AddiImg : ByteArray :=
  ByteArray.mk #[0x13, 0x05, 0x15, 0x00] -- 0x00150513: addi x10, x10, 1

example :
    let base : BitVec 64 := 0xffff_ffff_8000_0000#64
    let pc0 : Int64 := Int64.ofBitVec base
    let st0 : MachineState 64 := { data := { regs := { X10 := 41#64 } }, pc := pc0 }
    ((stepB .rv64im rv64AddiImg base st0 .done).run 0).map (fun st => (st.data.regs.X10, st.pc)) =
      Except.ok (42#64, Int64.ofBitVec (base + 4#64)) := rfl

/-! ## `Zbb 1.0` Encode / Decode Round-Trip Tests (`encode32With` / `decode32With`) -/

private def checkZbb (cfg : Config) (ins : Instr) (w : BitVec 32) : Bool :=
  encode32With cfg ins == some w && decode32With cfg w == some ins

example : checkZbb .rv32imczbb ⟨.ANDN   .x10 .x11 .x12⟩ 0x40c5f533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.ORN    .x10 .x11 .x12⟩ 0x40c5e533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.XNOR   .x10 .x11 .x12⟩ 0x40c5c533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.MIN    .x10 .x11 .x12⟩ 0x0ac5c533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.MINU   .x10 .x11 .x12⟩ 0x0ac5d533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.MAX    .x10 .x11 .x12⟩ 0x0ac5e533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.MAXU   .x10 .x11 .x12⟩ 0x0ac5f533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.ROL    .x10 .x11 .x12⟩ 0x60c59533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.ROR    .x10 .x11 .x12⟩ 0x60c5d533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.CLZ    .x10 .x11⟩      0x60059513#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.CTZ    .x10 .x11⟩      0x60159513#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.CPOP   .x10 .x11⟩      0x60259513#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.SEXT_B .x10 .x11⟩      0x60459513#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.SEXT_H .x10 .x11⟩      0x60559513#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.ZEXT_H .x10 .x11⟩      0x0805c533#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.RORI   .x10 .x11 7⟩    0x6075d513#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.ORC_B  .x10 .x11⟩      0x2875d513#32 = true := rfl
example : checkZbb .rv32imczbb ⟨.REV8   .x10 .x11⟩      0x6985d513#32 = true := rfl
example : checkZbb .rv64imzbb  ⟨.ZEXT_H .x10 .x11⟩      0x0805c53b#32 = true := rfl
example : checkZbb .rv64imzbb  ⟨.REV8   .x10 .x11⟩      0x6b85d513#32 = true := rfl
example : decode32With .rv32imc 0x40c5f533#32 = none := rfl

/-! ## `Zba`, `Zbs`, `Zbkb`, `Zbkc`, `Zicond` Golden Binary Vectors -/

-- Zba (f7=0b0010000=0x10, f3=2/4/6, op=0x33)
example : checkZbb .rv32imcbkc ⟨.SH1ADD .x10 .x11 .x12⟩ 0x20c5a533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.SH2ADD .x10 .x11 .x12⟩ 0x20c5c533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.SH3ADD .x10 .x11 .x12⟩ 0x20c5e533#32 = true := rfl

-- Zbs (register and immediate forms)
example : checkZbb .rv32imcbkc ⟨.BSET  .x10 .x11 .x12⟩ 0x28c59533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.BCLR  .x10 .x11 .x12⟩ 0x48c59533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.BINV  .x10 .x11 .x12⟩ 0x68c59533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.BEXT  .x10 .x11 .x12⟩ 0x48c5d533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.BSETI .x10 .x11 7⟩    0x28759513#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.BCLRI .x10 .x11 7⟩    0x48759513#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.BINVI .x10 .x11 7⟩    0x68759513#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.BEXTI .x10 .x11 7⟩    0x4875d513#32 = true := rfl

-- Zbkb (BREV8, ZIP, UNZIP, PACK, PACKH; PACK with rs2=x0 aliases ZEXT_H on RV32)
example : checkZbb .rv32imcbkc ⟨.BREV8 .x10 .x11⟩      0x6875d513#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.ZIP   .x10 .x11⟩      0x08f59513#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.UNZIP .x10 .x11⟩      0x08f5d513#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.PACK  .x10 .x11 .x12⟩ 0x08c5c533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.PACKH .x10 .x11 .x12⟩ 0x08c5f533#32 = true := rfl
example : encode32With .rv32imcbkc ⟨.PACK .x10 .x11 .x0⟩ = none := rfl

-- Zbkc (CLMUL, CLMULH)
example : checkZbb .rv32imcbkc ⟨.CLMUL  .x10 .x11 .x12⟩ 0x0ac59533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.CLMULH .x10 .x11 .x12⟩ 0x0ac5b533#32 = true := rfl

-- Zicond (CZERO.EQZ, CZERO.NEZ)
example : checkZbb .rv32imcbkc ⟨.CZERO_EQZ .x10 .x11 .x12⟩ 0x0ec5d533#32 = true := rfl
example : checkZbb .rv32imcbkc ⟨.CZERO_NEZ .x10 .x11 .x12⟩ 0x0ec5f533#32 = true := rfl

-- Disabled extension guard checks
example : decode32With .rv32imczbb 0x20c5a533#32 = none := rfl
example : decode32With .rv32imczbb 0x28c59533#32 = none := rfl
example : decode32With .rv32imczbb 0x6875d513#32 = none := rfl
example : decode32With .rv32imczbb 0x0ac59533#32 = none := rfl
example : decode32With .rv32imczbb 0x0ec5d533#32 = none := rfl

end Kraken.RISCV.EncodeDecodeTests
