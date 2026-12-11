module


public section

namespace RISCV

inductive XReg
  |  X0 |  X1 |  X2 |  X3 |  X4 |  X5 |  X6 |  X7
  |  X8 |  X9 | X10 | X11 | X12 | X13 | X14 | X15
  | X16 | X17 | X18 | X19 | X20 | X21 | X22 | X23
  | X24 | X25 | X26 | X27 | X28 | X29 | X30 | X31

inductive Operation
  -- Arithmetic
  | ADD (dst : XReg) (src1 : XReg) (src2 : XReg) : Operation
  | ADDI (dst : XReg) (src : XReg) (imm : Nat) : Operation

  -- Branching
  | BEQ (rs1 : XReg) (rs2 :XReg) (off : Nat) : Operation
  | BNE (rs1 : XReg) (rs2 :XReg) (off : Nat) : Operation

  -- Memory
  | LW (dst : XReg) (offset : Int) (base : XReg) : Operation

end RISCV

#check RISCV.Operation.ADD
#check RISCV.Operation.ADDI
#check RISCV.Operation.BEQ
#check RISCV.Operation.BNE


-- add x3, x1, x2
#check RISCV.Operation.ADD RISCV.XReg.X3 RISCV.XReg.X1 RISCV.XReg.X2
