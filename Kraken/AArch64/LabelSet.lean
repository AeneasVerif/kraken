module

public import Kraken.AArch64.Syntax

@[expose] public section

namespace Kraken.AArch64

def ConstExpr.usedLabels : ConstExpr → List Label
  | .label l => [l]
  | .int64 _ | .after_current_instruction => []
  | .add a b | .sub a b => a.usedLabels ++ b.usedLabels
  | .pg_hi21 e | .lo12 e => e.usedLabels

def ImmExpr.usedLabels (i : ImmExpr) : List Label := i.imm.usedLabels

def ExtOrImmReg.usedLabels : ExtOrImmReg → List Label
  | .ext _ => []
  | .imm i => i.usedLabels

def ImmAddrExpr.usedLabels (i : ImmAddrExpr) : List Label := i.imm.usedLabels

def AddrOff.usedLabels : AddrOff → List Label
  | .imm i => i.usedLabels
  | .reg _ => []

def AddrExpr.usedLabels (a : AddrExpr) : List Label := a.off.usedLabels

def UnscaledAddrExpr.usedLabels (a : UnscaledAddrExpr) : List Label := a.imm.usedLabels

def Literal.usedLabels : Literal → List Label
  | .addr a => [a.label]
  | .pool p => p.expr.usedLabels

def AddrOrLit.usedLabels : AddrOrLit → List Label
  | .addr a => a.usedLabels
  | .lit l => l.usedLabels

def Operation.usedLabels {w} : Operation w → List Label
  | .LDR _ src | .LDRSW _ src => src.usedLabels
  | .STR _ a | .LDP _ _ a | .STP _ _ a | .LDRB _ a | .STRB _ a
  | .LDRSB _ a | .LDRH _ a | .STRH _ a | .LDRSH _ a | .LDPSW _ _ a | .PRFM _ a => a.usedLabels
  | .LDUR _ a | .STUR _ a | .LDURB _ a | .STURB _ a | .LDURSB _ a
  | .LDURH _ a | .STURH _ a | .LDURSH _ a | .LDURSW _ a => a.usedLabels
  | .ADD_e _ _ s | .ADDS_e _ _ s | .SUB_e _ _ s | .SUBS_e _ _ s => s.usedLabels
  | .AND_i _ _ imm | .ANDS_i _ _ imm | .ORR_i _ _ imm | .EOR_i _ _ imm => imm.usedLabels
  | .MOVZ _ imm _ | .MOVK _ imm _ | .MOVN _ imm _ => imm.usedLabels
  | .ADR _ t | .ADRP _ t | .B t | .B_cond _ t | .BL t
  | .CBZ _ t | .CBNZ _ t | .TBZ _ _ t | .TBNZ _ _ t => t.usedLabels
  | .ADD_s _ _ _ | .ADDS_s _ _ _ | .SUB_s _ _ _ | .SUBS_s _ _ _
  | .ADC _ _ _ | .ADCS _ _ _ | .SBC _ _ _ | .SBCS _ _ _
  | .SDIV _ _ _ | .UDIV _ _ _
  | .MADD _ _ _ _ | .MSUB _ _ _ _ | .SMULH _ _ _ | .UMULH _ _ _
  | .SMADDL _ _ _ _ | .UMADDL _ _ _ _ | .SMSUBL _ _ _ _ | .UMSUBL _ _ _ _
  | .AND_s _ _ _ | .ANDS_s _ _ _ | .ORR_s _ _ _ | .ORN_s _ _ _
  | .EOR_s _ _ _ | .EON_s _ _ _ | .BIC_s _ _ _ | .BICS_s _ _ _
  | .BFM _ _ _ _ | .SBFM _ _ _ _ | .UBFM _ _ _ _
  | .CLZ _ _ | .CLS _ _ | .RBIT _ _ | .REV _ _ | .REV16 _ _ | .REV32 _ _ | .EXTR _ _ _ _
  | .LSLV _ _ _ | .LSRV _ _ _ | .ASRV _ _ _ | .RORV _ _ _
  | .CSEL _ _ _ _ | .CSINC _ _ _ _ | .CSINV _ _ _ _ | .CSNEG _ _ _ _
  | .CCMP_reg _ _ _ _ | .CCMP_imm _ _ _ _ | .CCMN_reg _ _ _ _ | .CCMN_imm _ _ _ _
  | .BLR _ | .BR _ | .RET _ | .NOP | .DMB _ | .DSB _ | .ISB
  | .MOVI _ _ | .DUP _ _ _ | .BIT _ _ _ _ | .LD1 _ _ _ _ _ | .ST1 _ _ _ _ _ => []

def Instr.usedLabels (i : Instr) : List Label := i.operation.usedLabels

def Directive.usedLabels : Directive → List Label
  | .instr i => i.usedLabels
  | .word _ e => e.usedLabels
  | .label _ | .byteArray _ | .align _ _ | .nop _ | .nops _ => []

def Program.usedLabels (p : Program) : List Label := p.flatMap Directive.usedLabels

abbrev Program.LabelClosed (p : Program) : Prop := p.usedLabels ⊆ Kraken.Program.labels p

end Kraken.AArch64
