module

public import Kraken.X64.Syntax
public import Lean.ToExpr
meta import Lean.Elab.Deriving.ToExpr

namespace Kraken.X64.Parser

deriving instance Lean.ToExpr for Width
deriving instance Lean.ToExpr for AvxWidth
deriving instance Lean.ToExpr for RegMm
deriving instance Lean.ToExpr for Reg64
deriving instance Lean.ToExpr for Reg
deriving instance Lean.ToExpr for AvxReg
deriving instance Lean.ToExpr for ConstExpr
deriving instance Lean.ToExpr for RegOrRip
deriving instance Lean.ToExpr for AddrIndex
deriving instance Lean.ToExpr for AddrExpr
deriving instance Lean.ToExpr for RegOrMem
deriving instance Lean.ToExpr for AvxRegOrMem
deriving instance Lean.ToExpr for Operand
deriving instance Lean.ToExpr for ZfCond
deriving instance Lean.ToExpr for CondCode
deriving instance Lean.ToExpr for ShiftCountExpr
deriving instance Lean.ToExpr for AvxShiftCount
deriving instance Lean.ToExpr for RelRegOrMem
deriving instance Lean.ToExpr for PrefetchLevel
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for AvxOperation
deriving instance Lean.ToExpr for Instr

end Kraken.X64.Parser
