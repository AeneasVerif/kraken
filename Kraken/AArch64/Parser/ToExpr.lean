module

public import Kraken.AArch64.Syntax
public import Lean.ToExpr
meta import Lean.Elab.Deriving.ToExpr

namespace Kraken.AArch64.Parser

deriving instance Lean.ToExpr for MemWidth
deriving instance Lean.ToExpr for RegWidth
deriving instance Lean.ToExpr for XReg
deriving instance Lean.ToExpr for XRegOrSp
deriving instance Lean.ToExpr for XRegOrXzr
deriving instance Lean.ToExpr for RegOrSp
deriving instance Lean.ToExpr for RegOrZr
deriving instance Lean.ToExpr for ConstExpr
deriving instance Lean.ToExpr for RegOrSpW
deriving instance Lean.ToExpr for RegOrZrW
deriving instance Lean.ToExpr for ExtendType
deriving instance Lean.ToExpr for MemExtendType
deriving instance Lean.ToExpr for ExtendAmount
deriving instance Lean.ToExpr for MemExtendAmount
deriving instance Lean.ToExpr for ShiftType
deriving instance Lean.ToExpr for ImmShift
deriving instance Lean.ToExpr for MovShift
deriving instance Lean.ToExpr for Index
deriving instance Lean.ToExpr for Extend
deriving instance Lean.ToExpr for MemExtend
deriving instance Lean.ToExpr for ExtRegExpr
deriving instance Lean.ToExpr for MemExtRegExpr
deriving instance Lean.ToExpr for ImmExpr
deriving instance Lean.ToExpr for ShiftRegExpr
deriving instance Lean.ToExpr for ImmAddrExpr
deriving instance Lean.ToExpr for LitAddrExpr
deriving instance Lean.ToExpr for LitPoolExpr
deriving instance Lean.ToExpr for CondCode
deriving instance Lean.ToExpr for AddrOff
deriving instance Lean.ToExpr for Literal
deriving instance Lean.ToExpr for AddrExpr
deriving instance Lean.ToExpr for UnscaledAddrExpr
deriving instance Lean.ToExpr for AddrOrLit
deriving instance Lean.ToExpr for ExtOrImmReg
deriving instance Lean.ToExpr for PrefetchOp
deriving instance Lean.ToExpr for BarrierOp
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for Instr

end Kraken.AArch64.Parser
