module

public import Kraken.AArch64.Syntax

@[expose] public section

namespace Kraken.AArch64

/-- The labels whose value comes from the program layout (`Labels`). The symbols of the GOT and TLS
operators are not among them: their values come from the `SymbolResolver`. -/
def ConstExpr.usedLabels : ConstExpr → List Label
  | .label l => [l]
  | .int64 _ | .after_current_instruction => []
  | .got_entry _ _ | .got_entry_lo12 _ _ | .tprel_hi12 _ _ | .tprel_lo12_nc _ _ => []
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
  | .got_entry _ _ => []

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
  | .BLR _ | .BR _ | .RET _ | .RETA _ | .NOP | .DMB _ | .DSB _ | .ISB | .BTI _ | .PACISP _ | .AUTISP _
  | .MRS _ _ | .BRK _ | .UDF _ => []

def Instr.usedLabels (i : Instr) : List Label := i.operation.usedLabels

def Directive.usedLabels : Directive → List Label
  | .instr i => i.usedLabels
  | .word _ e => e.usedLabels
  | .label _ | .byteArray _ | .align _ _ | .nop _ | .nops _ => []

def Program.usedLabels (p : Program) : List Label := p.flatMap Directive.usedLabels

abbrev Program.LabelClosed (p : Program) : Prop := p.usedLabels ⊆ Kraken.Program.labels p

/-- The symbol values that a program refers to, which the `SymbolResolver` supplies. -/
def ConstExpr.usedSymbols : ConstExpr → List (SymModifier × Label)
  | .got_entry e l | .got_entry_lo12 e l => [(.gotEntry e, l)]
  | .tprel_hi12 l _ | .tprel_lo12_nc l _ => [(.tprel, l)]
  | .label _ | .int64 _ | .after_current_instruction => []
  | .add a b | .sub a b => a.usedSymbols ++ b.usedSymbols
  | .pg_hi21 e | .lo12 e => e.usedSymbols

def ExtOrImmReg.usedSymbols : ExtOrImmReg → List (SymModifier × Label)
  | .ext _ => []
  | .imm i => i.imm.usedSymbols

def AddrExpr.usedSymbols (a : AddrExpr) : List (SymModifier × Label) :=
  match a.off with
  | .imm i => i.imm.usedSymbols
  | .reg _ => []

def UnscaledAddrExpr.usedSymbols (a : UnscaledAddrExpr) : List (SymModifier × Label) :=
  a.imm.usedSymbols

def Literal.usedSymbols : Literal → List (SymModifier × Label)
  | .addr _ => []
  | .pool p => p.expr.usedSymbols
  | .got_entry e l => [(.gotEntry e, l)]

def AddrOrLit.usedSymbols : AddrOrLit → List (SymModifier × Label)
  | .addr a => a.usedSymbols
  | .lit l => l.usedSymbols

def Operation.usedSymbols {w} : Operation w → List (SymModifier × Label)
  | .LDR _ src | .LDRSW _ src => src.usedSymbols
  | .STR _ a | .LDP _ _ a | .STP _ _ a | .LDRB _ a | .STRB _ a
  | .LDRSB _ a | .LDRH _ a | .STRH _ a | .LDRSH _ a | .LDPSW _ _ a | .PRFM _ a => a.usedSymbols
  | .LDUR _ a | .STUR _ a | .LDURB _ a | .STURB _ a | .LDURSB _ a
  | .LDURH _ a | .STURH _ a | .LDURSH _ a | .LDURSW _ a => a.usedSymbols
  | .ADD_e _ _ s | .ADDS_e _ _ s | .SUB_e _ _ s | .SUBS_e _ _ s => s.usedSymbols
  | .AND_i _ _ imm | .ANDS_i _ _ imm | .ORR_i _ _ imm | .EOR_i _ _ imm => imm.usedSymbols
  | .MOVZ _ imm _ | .MOVK _ imm _ | .MOVN _ imm _ => imm.usedSymbols
  | .ADR _ t | .ADRP _ t | .B t | .B_cond _ t | .BL t
  | .CBZ _ t | .CBNZ _ t | .TBZ _ _ t | .TBNZ _ _ t => t.usedSymbols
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
  | .BLR _ | .BR _ | .RET _ | .RETA _ | .NOP | .DMB _ | .DSB _ | .ISB | .BTI _ | .PACISP _ | .AUTISP _
  | .MRS _ _ | .BRK _ | .UDF _ => []

def Directive.usedSymbols : Directive → List (SymModifier × Label)
  | .instr i => i.operation.usedSymbols
  | .word _ e => e.usedSymbols
  | .label _ | .byteArray _ | .align _ _ | .nop _ | .nops _ => []

def Program.usedSymbols (p : Program) : List (SymModifier × Label) := p.flatMap Directive.usedSymbols

end Kraken.AArch64
