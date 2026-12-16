module

public import Kraken.RISCV.Syntax
public import Lean.ToExpr
meta import Lean.Elab.Deriving.ToExpr

namespace Kraken.RISCV.Parser

deriving instance Lean.ToExpr for Reg
deriving instance Lean.ToExpr for ConstExpr
deriving instance Lean.ToExpr for MemExpr
deriving instance Lean.ToExpr for AmoOp
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for Instr

end Kraken.RISCV.Parser
