module

public import Kraken.RISCV.Syntax

@[expose] public section

namespace Kraken.RISCV

def ConstExpr.usedLabels : ConstExpr → List Label
  | .label l => [l]
  | .int64 _ | .before_current_instruction | .after_current_instruction => []
  | .add a b | .sub a b => a.usedLabels ++ b.usedLabels
  | .hi20 e | .lo12 e => e.usedLabels

def MemExpr.usedLabels (m : MemExpr) : List Label := m.offset.usedLabels

def Operation.usedLabels : Operation → List Label
  | .LUI _ imm | .AUIPC _ imm => imm.usedLabels
  | .JAL _ target => target.usedLabels
  | .JALR _ _ offset => offset.usedLabels
  | .BEQ _ _ target | .BNE _ _ target | .BLT _ _ target | .BGE _ _ target
  | .BLTU _ _ target | .BGEU _ _ target => target.usedLabels
  | .LB _ src | .LH _ src | .LW _ src | .LD _ src
  | .LBU _ src | .LHU _ src | .LWU _ src => src.usedLabels
  | .SB _ dst | .SH _ dst | .SW _ dst | .SD _ dst => dst.usedLabels
  | .ADDI _ _ imm | .SLTI _ _ imm | .SLTIU _ _ imm | .XORI _ _ imm
  | .ORI _ _ imm | .ANDI _ _ imm | .ADDIW _ _ imm => imm.usedLabels
  | .SLLI _ _ _ | .SRLI _ _ _ | .SRAI _ _ _
  | .SLLIW _ _ _ | .SRLIW _ _ _ | .SRAIW _ _ _
  | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _ | .SLT _ _ _ | .SLTU _ _ _
  | .XOR _ _ _ | .SRL _ _ _ | .SRA _ _ _ | .OR _ _ _ | .AND _ _ _
  | .ADDW _ _ _ | .SUBW _ _ _ | .SLLW _ _ _ | .SRLW _ _ _ | .SRAW _ _ _
  | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _
  | .DIV _ _ _ | .DIVU _ _ _ | .REM _ _ _ | .REMU _ _ _
  | .MULW _ _ _ | .DIVW _ _ _ | .DIVUW _ _ _ | .REMW _ _ _ | .REMUW _ _ _
  | .ANDN _ _ _ | .ORN _ _ _ | .XNOR _ _ _
  | .CLZ _ _ | .CTZ _ _ | .CPOP _ _
  | .MAX _ _ _ | .MAXU _ _ _ | .MIN _ _ _ | .MINU _ _ _
  | .SEXT_B _ _ | .SEXT_H _ _ | .ZEXT_H _ _
  | .ROL _ _ _ | .ROR _ _ _ | .RORI _ _ _
  | .ORC_B _ _ | .REV8 _ _
  | .SH1ADD _ _ _ | .SH2ADD _ _ _ | .SH3ADD _ _ _
  | .BCLR _ _ _ | .BEXT _ _ _ | .BINV _ _ _ | .BSET _ _ _
  | .BCLRI _ _ _ | .BEXTI _ _ _ | .BINVI _ _ _ | .BSETI _ _ _
  | .BREV8 _ _ | .ZIP _ _ | .UNZIP _ _ | .PACK _ _ _ | .PACKH _ _ _
  | .CLMUL _ _ _ | .CLMULH _ _ _
  | .CZERO_EQZ _ _ _ | .CZERO_NEZ _ _ _
  | .FENCE _ _ | .FENCE_I | .ECALL | .EBREAK
  | .LR_W _ _ | .SC_W _ _ _ | .AMO_W _ _ _ _
  | .CSRRW _ _ _ | .CSRRS _ _ _ | .CSRRC _ _ _
  | .CSRRWI _ _ _ | .CSRRSI _ _ _ | .CSRRCI _ _ _
  | .MRET | .WFI | .CFLUSH_D_L1 => []

def Instr.usedLabels (i : Instr) : List Label := i.op.usedLabels

def Directive.usedLabels : Directive → List Label
  | .instr i => i.usedLabels
  | .word _ e => e.usedLabels
  | .label _ | .byteArray _ | .align _ _ | .nop _ | .nops _ => []

def Program.usedLabels (p : Program) : List Label := p.flatMap Directive.usedLabels

end Kraken.RISCV
