module

public section

namespace Kraken.RISCV

inductive Width | W8 | W16 | W32 | W64 deriving Repr, BEq, DecidableEq, Hashable

namespace Width
@[simp, reducible] def bits : Width → Nat | W8 => 8 | W16 => 16 | W32 => 32 | W64 => 64
@[simp, reducible] def bytes : Width → Nat | W8 => 1 | W16 => 2 | W32 => 4 | W64 => 8
abbrev bytesv (w : Width) {n} : BitVec n := BitVec.ofNat n w.bytes
abbrev type (w : Width) : Type := BitVec w.bits
instance {w : Width} : Coe Bool w.type where coe := fun b : Bool => BitVec.ofNat _ b.toNat
end Width

inductive XReg
  |  X0 |  X1 |  X2 |  X3 |  X4 |  X5 |  X6 |  X7
  |  X8 |  X9 | X10 | X11 | X12 | X13 | X14 | X15
  | X16 | X17 | X18 | X19 | X20 | X21 | X22 | X23
  | X24 | X25 | X26 | X27 | X28 | X29 | X30 | X31

#check BitVec.signExtend
inductive Operation
  -- Arithmetic
  | ADD (dst : XReg) (src1 : XReg) (src2 : XReg) : Operation
  | ADDI (dst : XReg) (src : XReg) (imm : Nat) : Operation
    -- TODO: same

  -- Branching
  | BEQ (rs1 : XReg) (rs2 :XReg) (off : Nat) : Operation
    -- TODO: Nat is not the right type -- what does the documentation say about
    -- the type of offsets? are these UInt8? UInt32?
  | BNE (rs1 : XReg) (rs2 :XReg) (off : Nat) : Operation
    -- TODO: same
  -- Memory
  /- Offset is a `BitVec 12` and not `Int` to move width enforcement into the type. Parsing
  -- an immediate into a `BitVec 12` truncates modulo 2^12, however, so parsing will still need to
  validate the immediate before converting -/
  | LW (dst : XReg) (offset : BitVec 12) (base : XReg) : Operation
    -- TODO: same

-- NEXT TASK: rename LW to L, then add a Width argument to LW so that one case of Operation can cover
-- lb, lh, lw, and ld all in one go

end Kraken.RISCV

#check Kraken.RISCV.Operation.ADD
#check Kraken.RISCV.Operation.ADDI
#check Kraken.RISCV.Operation.BEQ
#check Kraken.RISCV.Operation.BNE


-- add x3, x1, x2
#check Kraken.RISCV.Operation.ADD Kraken.RISCV.XReg.X3 Kraken.RISCV.XReg.X1 Kraken.RISCV.XReg.X2
